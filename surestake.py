"""
SureStake - surebet alert bot (MVP)
- Polls The Odds API, finds 2-way / 3-way arbs, sends Telegram alerts
- Basic: delayed alerts, h2h only, daily cap. Premium: instant, h2h + totals.
- Payments: manual M-Pesa. User pays, sends the code with /paid, admin approves.
"""
import os
import json
import hashlib
import html
import re
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, HTTPServer
import time
import sqlite3
import asyncio
import logging
from datetime import datetime, timedelta, timezone
from urllib.parse import urlencode

import requests
from dotenv import load_dotenv
from telegram import BotCommand, InlineKeyboardButton, InlineKeyboardMarkup, Update
from telegram.constants import ParseMode
from telegram.error import BadRequest
from telegram.ext import (Application, CallbackQueryHandler, CommandHandler, ContextTypes,
                          MessageHandler, filters)

load_dotenv()
logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("surestake")

# ---------- config ----------
BOT_TOKEN = os.environ["BOT_TOKEN"]
ODDS_API_KEY = os.environ["ODDS_API_KEY"]
ADMIN_ID = int(os.environ["ADMIN_ID"])
PAY_NUMBER = os.environ["PAY_NUMBER"]            # M-Pesa number shown to subscribers
PAY_NAME = os.getenv("PAY_NAME", "SureStake")
REGIONS = os.getenv("REGIONS", "eu,uk")
SPORTS = os.getenv(
    "SPORTS",
    "soccer_epl,soccer_spain_la_liga,soccer_italy_serie_a,soccer_germany_bundesliga,basketball_nba",
).split(",")
POLL_SECONDS = int(os.getenv("POLL_SECONDS", "120"))
MIN_PROFIT = float(os.getenv("MIN_PROFIT", "0.8"))    # % - ignore thinner arbs
MAX_PROFIT = float(os.getenv("MAX_PROFIT", "6.0"))    # % - above this is usually a bad/stale line
MAX_ODDS_AGE = int(os.getenv("MAX_ODDS_AGE", "300"))  # seconds since bookmaker last_update
BOOK_WHITELIST = {b.strip().lower() for b in os.getenv("BOOK_WHITELIST", "").split(",") if b.strip()}

# Kenyan betting taxes. Rates change, so confirm current figures with KRA before launch.
STAKE_TAX_PCT = float(os.getenv("STAKE_TAX_PCT", "0"))  # excise on the amount wagered, %
WIN_TAX_PCT = float(os.getenv("WIN_TAX_PCT", "0"))      # withholding tax on winnings, %
# Bookmaker keys (Odds API keys) that deduct those taxes, e.g. Kenya-licensed books.
TAXED_BOOKS = {b.strip().lower() for b in os.getenv("TAXED_BOOKS", "").split(",") if b.strip()}

# NOWPayments (crypto). Use the sandbox base URL + sandbox key while testing.
NP_KEY = os.getenv("NOWPAYMENTS_API_KEY", "")
NP_BASE = os.getenv("NOWPAYMENTS_BASE", "https://api.nowpayments.io/v1")
USD_PRICES = {"basic": float(os.getenv("PRICE_USD_BASIC", "10")),
              "premium": float(os.getenv("PRICE_USD_PREMIUM", "30"))}
COINS = {"usdt": "usdttrc20", "btc": "btc", "eth": "eth", "ltc": "ltc", "trx": "trx"}
NP_FINAL = ("finished", "failed", "expired", "refunded")

API = "https://api.the-odds-api.com/v4"
PLAN_DAYS = 30
REFERRAL_BONUS_DAYS = int(os.getenv("REFERRAL_BONUS_DAYS", "7"))
BOT_USERNAME = os.getenv("BOT_USERNAME", "MysurestakeBot")
PLANS = {
    "basic":   {"price": 1330, "delay": 120, "daily_cap": 10,    "markets": {"h2h"}},
    "premium": {"price": 3899, "delay": 0,   "daily_cap": 10**6, "markets": {"h2h", "totals"}},
}

# ---------- database ----------
DB_PATH = os.getenv("DB_PATH", "surestake.db")
db = sqlite3.connect(DB_PATH, check_same_thread=False)
SCHEMA = """
create table if not exists users(
  chat_id integer primary key, plan text, expires real default 0,
  pending_plan text, bankroll real default 10000);
create table if not exists payments(
  id integer primary key autoincrement, chat_id integer, plan text,
  code text unique, status text default 'pending', created real);
create table if not exists arbs(
  key text primary key, first_seen real, last_seen real, payload text);
create table if not exists crypto(
  payment_id text primary key, chat_id integer, plan text, status text,
  pay_address text, pay_amount text, pay_currency text, created real);
create table if not exists sent(
  chat_id integer, key text, sent_at real, primary key(chat_id, key));
"""


def init_db():
    db.executescript(SCHEMA)
    for col, decl in (("reminded_for", "real default 0"), ("expired_for", "real default 0"),
                      ("referred_by", "integer"), ("ref_rewarded", "integer default 0"),
                      ("min_profit", "real default 0"), ("alerts_on", "integer default 1")):
        try:
            db.execute(f"alter table users add column {col} {decl}")
        except sqlite3.OperationalError:
            pass
    db.commit()


init_db()


def get_user(cid):
    db.execute("insert or ignore into users(chat_id) values(?)", (cid,))
    db.commit()
    return db.execute(
        "select chat_id, plan, expires, pending_plan, bankroll from users where chat_id=?", (cid,)
    ).fetchone()


def activate(cid, plan, days=PLAN_DAYS):
    exp = max(get_user(cid)[2], time.time()) + days * 86400
    db.execute("update users set plan=?, expires=?, pending_plan=null where chat_id=?", (plan, exp, cid))
    db.commit()
    return exp


def np_request(method, path, **kw):
    r = requests.request(method, f"{NP_BASE}{path}", headers={"x-api-key": NP_KEY}, timeout=20, **kw)
    r.raise_for_status()
    return r.json()


def is_active(u):
    return u[1] in PLANS and u[2] > time.time()


# ---------- odds + arb engine ----------
def parse_ts(s):
    return datetime.fromisoformat(s.replace("Z", "+00:00"))


def fetch_events():
    events = []
    markets = ",".join(sorted(set().union(*(p["markets"] for p in PLANS.values()))))
    for sport in SPORTS:
        try:
            r = requests.get(
                f"{API}/sports/{sport}/odds",
                params={"apiKey": ODDS_API_KEY, "regions": REGIONS, "markets": markets, "oddsFormat": "decimal"},
                timeout=20,
            )
        except requests.RequestException as e:
            log.warning("fetch failed %s: %s", sport, e)
            continue
        log.info("%s -> %s | credits remaining: %s", sport, r.status_code, r.headers.get("x-requests-remaining"))
        if r.status_code == 200:
            events.extend(r.json())
    return events


def effective_odds(price, book_key):
    """Odds after tax for books that deduct it: wager taxed first, then winnings (payout minus wager)."""
    if book_key.lower() not in TAXED_BOOKS:
        return price
    t, w = STAKE_TAX_PCT / 100, WIN_TAX_PCT / 100
    return (1 - t) * (price - w * (price - 1))


def load_links():
    """Affiliate links per bookmaker key, read fresh each time so you can edit links.json without a restart."""
    try:
        raw = os.getenv("BOOKMAKER_LINKS")  # JSON string, handy on hosts where you can't keep a file
        if raw:
            data = json.loads(raw)
        else:
            with open(os.getenv("BOOKMAKER_LINKS_FILE", "links.json")) as f:
                data = json.load(f)
        return {k.lower(): v for k, v in data.items()}
    except FileNotFoundError:
        return {}
    except (OSError, ValueError):
        log.warning("links file unreadable")
        return {}


def book_link(book_key, plan, cid):
    """Link template with {sub} replaced by a plan + anonymised user tag, so you can track conversions."""
    tpl = load_links().get(book_key.lower())
    if not tpl:
        return None
    tag = hashlib.sha1(str(cid).encode()).hexdigest()[:8]
    return tpl.replace("{sub}", f"{plan}-{tag}")


def find_arbs(ev):
    now = datetime.now(timezone.utc)
    if parse_ts(ev["commence_time"]) <= now:
        return []  # skip live / started matches
    groups = {}  # (market, point) -> {outcome: (price, book)}
    for bk in ev.get("bookmakers", []):
        if BOOK_WHITELIST and bk["key"].lower() not in BOOK_WHITELIST:
            continue
        if (now - parse_ts(bk["last_update"])).total_seconds() > MAX_ODDS_AGE:
            continue
        for m in bk["markets"]:
            for o in m["outcomes"]:
                best = groups.setdefault((m["key"], o.get("point")), {})
                eff = effective_odds(o["price"], bk["key"])
                cur = best.get(o["name"])
                if cur is None or eff > cur[0]:
                    best[o["name"]] = (eff, bk["title"], o["price"], bk["key"])
    out = []
    for (mk, pt), best in groups.items():
        expected = 3 if (mk == "h2h" and "Draw" in best) else 2
        if len(best) != expected:
            continue
        inv = sum(1 / v[0] for v in best.values())
        profit = (1 / inv - 1) * 100
        if MIN_PROFIT <= profit <= MAX_PROFIT:
            out.append({
                "key": f"{ev['id']}|{mk}|{pt}",
                "sport": ev["sport_title"], "home": ev["home_team"], "away": ev["away_team"],
                "start": ev["commence_time"], "market": mk, "point": pt,
                "profit": round(profit, 2), "legs": {k: list(v) for k, v in best.items()},
            })
    return out


def format_alert(a, bankroll, plan="", cid=0):
    tot = sum(1 / v[0] for v in a["legs"].values())
    start = parse_ts(a["start"]).strftime("%a %d %b, %H:%M UTC")
    market = a["market"] + (f" {a['point']}" if a["point"] is not None else "")
    lines = [
        f"🎯 SureStake | +{a['profit']:.2f}% | {a['sport']}",
        f"{a['home']} vs {a['away']}",
        f"🕒 Kickoff: {start}",
        f"📌 Market: {market}",
        "",
    ]
    any_link = False
    for name, (eff, book, raw, bkey) in a["legs"].items():
        stake = bankroll * (1 / eff) / tot
        lines.append(f"▪️ {name} @ {raw} on {book}: KSh {stake:,.0f}")
        if book_link(bkey, plan, cid):
            any_link = True
    note = " (after tax)" if TAXED_BOOKS and (STAKE_TAX_PCT or WIN_TAX_PCT) else ""
    lines += ["", f"💰 Bankroll KSh {bankroll:,.0f} → return about KSh {bankroll / tot:,.0f}{note}",
              "⚠️ Odds move fast. Check each price before you place any leg."]
    if any_link:
        lines.append("Some links are affiliate links: we may earn a commission at no cost to you.")
    return "\n".join(lines)


def alert_buttons(a, plan, cid):
    rows = []
    for name, (eff, book, raw, bkey) in a["legs"].items():
        link = book_link(bkey, plan, cid)
        if link:
            rows.append([InlineKeyboardButton(f"🔗 Open {book} ({name})", url=link)])
    return InlineKeyboardMarkup(rows) if rows else None


async def safe_send(bot, cid, text, markup=None):
    """Send with buttons; if Telegram rejects the buttons (e.g. a bad link), resend without them."""
    try:
        return await bot.send_message(cid, text, reply_markup=markup)
    except BadRequest:
        if markup is None:
            raise
        log.warning("buttons rejected, resending plain")
        return await bot.send_message(cid, text)


async def tick(context: ContextTypes.DEFAULT_TYPE):
    try:
        events = await asyncio.to_thread(fetch_events)
        ts = time.time()
        for ev in events:
            for a in find_arbs(ev):
                row = db.execute("select first_seen from arbs where key=?", (a["key"],)).fetchone()
                if row:
                    db.execute("update arbs set last_seen=?, payload=? where key=?",
                               (ts, json.dumps(a), a["key"]))
                else:
                    db.execute("insert into arbs values(?,?,?,?)", (a["key"], ts, ts, json.dumps(a)))
        db.commit()

        live = db.execute("select key, first_seen, payload from arbs where last_seen=?", (ts,)).fetchall()
        users = [u for u in db.execute(
            "select chat_id, plan, expires, pending_plan, bankroll, coalesce(min_profit,0), coalesce(alerts_on,1) from users"
        ).fetchall() if is_active(u)]
        day_start = ts - ts % 86400
        for cid, plan, _, _, bankroll, minp, alerts_on in users:
            if not alerts_on:
                continue
            cfg = PLANS[plan]
            sent_today = db.execute(
                "select count(*) from sent where chat_id=? and sent_at>=?", (cid, day_start)).fetchone()[0]
            for key, first_seen, payload in sorted(live, key=lambda r: -json.loads(r[2])["profit"]):
                a = json.loads(payload)
                if a["market"] not in cfg["markets"] or ts - first_seen < cfg["delay"] or a["profit"] < minp:
                    continue
                if sent_today >= cfg["daily_cap"]:
                    break
                if db.execute("select 1 from sent where chat_id=? and key=?", (cid, key)).fetchone():
                    continue
                try:
                    await safe_send(context.bot, cid, format_alert(a, bankroll, plan, cid),
                                    alert_buttons(a, plan, cid))
                    db.execute("insert into sent values(?,?,?)", (cid, key, ts))
                    db.commit()
                    sent_today += 1
                except Exception as e:
                    log.warning("send failed %s: %s", cid, e)
    except Exception:
        log.exception("tick failed")


# ---------- bot commands ----------
async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.pop("await", None)
    cid = update.effective_chat.id
    existed = db.execute("select 1 from users where chat_id=?", (cid,)).fetchone()
    u = get_user(cid)
    if not existed and ctx.args and ctx.args[0].startswith("ref_"):
        try:
            ref = int(ctx.args[0][4:])
        except ValueError:
            ref = 0
        if ref and ref != cid and db.execute("select 1 from users where chat_id=?", (ref,)).fetchone():
            db.execute("update users set referred_by=? where chat_id=?", (ref, cid))
            db.commit()
    name = update.effective_user.first_name if update.effective_user else None
    text, markup = home_screen(cid, name) if is_active(u) else welcome_screen(name)
    await update.message.reply_text(text, reply_markup=markup, parse_mode=HTML)


async def menu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    ctx.user_data.pop("await", None)
    text, markup = home_screen(update.effective_chat.id)
    await update.message.reply_text(text, reply_markup=markup, parse_mode=HTML)


async def pay(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    plan = (ctx.args[0].lower() if ctx.args else "")
    if plan not in PLANS:
        await update.message.reply_text("Use /pay basic or /pay premium")
        return
    cid = update.effective_chat.id
    get_user(cid)
    db.execute("update users set pending_plan=? where chat_id=?", (plan, cid))
    db.commit()
    await update.message.reply_text(
        f"Send KSh {PLANS[plan]['price']:,} via M-Pesa to {PAY_NUMBER} ({PAY_NAME}).\n"
        "Then send the M-Pesa confirmation code like this:\n/paid QWE1R2T3Y4\n\nPrefer crypto? Use /crypto " + plan + " usdt"
    )


async def create_crypto_payment(cid, plan, coin):
    """Create a NOWPayments payment. Returns (html_text, markup)."""
    try:
        d = await asyncio.to_thread(np_request, "POST", "/payment", json={
            "price_amount": USD_PRICES[plan], "price_currency": "usd", "pay_currency": COINS[coin],
            "order_id": f"{cid}-{plan}-{int(time.time())}", "order_description": f"SureStake {plan} 30 days"})
    except Exception:
        log.exception("nowpayments create failed")
        return ("Couldn't create the crypto payment right now. Please try again, or choose M-Pesa.",
                kb([btn("‹ Back", f"sub:{plan}")]))
    db.execute("insert into crypto values(?,?,?,?,?,?,?,?)",
               (str(d["payment_id"]), cid, plan, d.get("payment_status", "waiting"),
                d["pay_address"], str(d["pay_amount"]), d["pay_currency"], time.time()))
    db.commit()
    net = "\nNetwork: <b>TRON (TRC20)</b>" if d["pay_currency"] == "usdttrc20" else ""
    text = (f"<b>Pay with crypto: {plan.title()}</b>\n{SEP}\n"
            f"Send exactly:\n<code>{esc(d['pay_amount'])} {esc(d['pay_currency'].upper())}</code>{net}\n\n"
            f"To this address (tap to copy):\n<code>{esc(d['pay_address'])}</code>\n{SEP}\n"
            "⚠️ Use the exact amount and the right network. A wrong amount or network can mean lost funds or no activation.\n"
            "✅ Your plan activates automatically once the payment confirms. We check every minute.")
    return text, kb([home_btn()])


async def crypto(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not NP_KEY:
        await update.message.reply_text("Crypto payments aren't enabled yet. Use /menu to pay with M-Pesa.")
        return
    plan = ctx.args[0].lower() if ctx.args else ""
    coin = ctx.args[1].lower() if len(ctx.args) > 1 else "usdt"
    if plan not in PLANS or coin not in COINS:
        await update.message.reply_text("Usage: /crypto basic usdt\nPlans: basic, premium\nCoins: " + ", ".join(COINS))
        return
    cid = update.effective_chat.id
    get_user(cid)
    text, markup = await create_crypto_payment(cid, plan, coin)
    await update.message.reply_text(text, reply_markup=markup, parse_mode=HTML)


async def check_crypto(context: ContextTypes.DEFAULT_TYPE):
    if not NP_KEY:
        return
    ph = ",".join("?" * len(NP_FINAL))
    rows = db.execute(
        f"select payment_id, chat_id, plan, status from crypto where status not in ({ph}) and created>?",
        (*NP_FINAL, time.time() - 7 * 86400)).fetchall()
    for pid, cid, plan, old in rows:
        try:
            d = await asyncio.to_thread(np_request, "GET", f"/payment/{pid}")
        except Exception as e:
            log.warning("nowpayments status %s failed: %s", pid, e)
            continue
        st = d.get("payment_status")
        if not st or st == old:
            continue
        db.execute("update crypto set status=? where payment_id=?", (st, pid))
        db.commit()
        try:
            if st == "finished":
                exp = activate(cid, plan)
                await reward_referrer(context.bot, cid)
                await context.bot.send_message(
                    cid, f"Crypto payment confirmed. {plan.title()} is active until {datetime.fromtimestamp(exp, timezone.utc):%d %b %Y}.")
            elif st in ("confirming", "confirmed", "sending"):
                await context.bot.send_message(cid, "Payment received. Waiting for network confirmation.")
            elif st in ("failed", "expired"):
                await context.bot.send_message(cid, "That crypto payment expired or failed. Start again with /crypto.")
            elif st == "partially_paid":
                await context.bot.send_message(cid, "We received less than the required amount. Our team will contact you.")
                await context.bot.send_message(ADMIN_ID, f"Partial crypto payment: id {pid}, chat {cid}, plan {plan}. Check NOWPayments.")
        except Exception as e:
            log.warning("notify failed %s: %s", cid, e)


async def submit_payment_code(bot, cid, code):
    """Record an M-Pesa code against the user's chosen plan and ask the admin to verify. Returns (ok, message)."""
    u = get_user(cid)
    if not u[3]:
        return False, "Choose a plan first: open /menu, then Plans & Subscribe."
    code = code.strip().upper()
    if not re.fullmatch(r"[A-Z0-9]{8,12}", code):
        return False, "That doesn't look like an M-Pesa code (about 10 letters and numbers). Check the SMS and send it again."
    try:
        cur = db.execute("insert into payments(chat_id, plan, code, created) values(?,?,?,?)",
                         (cid, u[3], code, time.time()))
        db.commit()
    except sqlite3.IntegrityError:
        return False, "That code has already been submitted."
    try:
        await bot.send_message(
            ADMIN_ID,
            f"💳 New M-Pesa payment #{cur.lastrowid}\nPlan: {u[3]} (KSh {PLANS[u[3]]['price']:,})\n"
            f"Code: {code}\nChat: {cid}\n\nVerify it in your M-Pesa statement before approving.",
            reply_markup=kb([btn("✅ Approve", f"ap:{cur.lastrowid}"), btn("❌ Reject", f"rj:{cur.lastrowid}")]))
    except Exception as e:
        log.warning("admin notify failed: %s", e)
    return True, "✅ Got it! You'll be activated as soon as your payment is confirmed."


async def paid(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not ctx.args:
        await update.message.reply_text("Usage: /paid CODE. Or use /menu and tap Plans & Subscribe.")
        return
    _, msg = await submit_payment_code(ctx.bot, update.effective_chat.id, ctx.args[0])
    await update.message.reply_text(msg)


async def approve_payment(bot, pid, approve=True):
    row = db.execute("select chat_id, plan from payments where id=? and status='pending'", (pid,)).fetchone()
    if not row:
        return "No pending payment with that id (maybe already handled)."
    cid, plan = row
    if approve:
        exp = activate(cid, plan)
        db.execute("update payments set status='approved' where id=?", (pid,))
        db.commit()
        await reward_referrer(bot, cid)
        msg, markup = (f"✅ Payment confirmed. {plan.title()} is active until {fmt_date(exp)}.",
                       kb([btn("📊 My Plan", "myplan"), btn("🏠 Menu", "home")]))
        result = f"Approved #{pid}."
    else:
        db.execute("update payments set status='rejected' where id=?", (pid,))
        db.commit()
        msg, markup = ("We couldn't verify that payment. Please check the code and try again.",
                       kb([btn("💳 Try again", "sub:" + plan)]))
        result = f"Rejected #{pid}."
    try:
        await bot.send_message(cid, msg, reply_markup=markup)
    except Exception as e:
        log.warning("notify failed %s: %s", cid, e)
    return result


async def approve(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id != ADMIN_ID or not ctx.args:
        return
    await update.message.reply_text(await approve_payment(ctx.bot, ctx.args[0], True))


async def reject(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id != ADMIN_ID or not ctx.args:
        return
    await update.message.reply_text(await approve_payment(ctx.bot, ctx.args[0], False))


async def books(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    text, markup = books_screen(update.effective_chat.id)
    await update.message.reply_text(text, reply_markup=markup, parse_mode=HTML, disable_web_page_preview=True)


async def reminders(context: ContextTypes.DEFAULT_TYPE):
    now = time.time()
    rows = db.execute(
        "select chat_id, plan, expires, reminded_for, expired_for from users where plan is not null and expires>0"
    ).fetchall()
    for cid, plan, exp, rem, expd in rows:
        msg = None
        if now < exp <= now + 3 * 86400 and rem != exp:
            db.execute("update users set reminded_for=? where chat_id=?", (exp, cid))
            msg = (f"Your {plan.title()} plan expires on {datetime.fromtimestamp(exp, timezone.utc):%d %b %Y}. "
                   f"Renew with /pay {plan} or /crypto {plan} usdt. Renewing adds 30 days on top of what's left.")
        elif exp <= now and expd != exp:
            db.execute("update users set expired_for=? where chat_id=?", (exp, cid))
            msg = "Your SureStake plan has expired and alerts have stopped. Renew with /pay or /crypto."
        db.commit()
        if msg:
            try:
                await context.bot.send_message(cid, msg, reply_markup=kb([btn("🔁 Renew now", "plans")]))
            except Exception as e:
                log.warning("reminder failed %s: %s", cid, e)


async def grant(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Admin only: /grant <chat_id> <basic|premium> [days]. For testers, compensation and promos."""
    if update.effective_chat.id != ADMIN_ID:
        return
    try:
        cid, plan = int(ctx.args[0]), ctx.args[1].lower()
        days = int(ctx.args[2]) if len(ctx.args) > 2 else PLAN_DAYS
        assert plan in PLANS and 1 <= days <= 365
    except (IndexError, ValueError, AssertionError):
        await update.message.reply_text("Usage: /grant <chat_id> <basic|premium> [days 1-365]")
        return
    exp = activate(cid, plan, days)
    db.execute("insert into payments(chat_id, plan, code, status, created) values(?,?,?,?,?)",
               (cid, plan, f"GRANT-{cid}-{int(time.time())}", "granted", time.time()))
    db.commit()
    await update.message.reply_text(f"Granted {plan} for {days} days to {cid}.")
    try:
        await ctx.bot.send_message(
            cid, f"You've been given {days} days of SureStake {plan.title()}. "
                 f"Active until {datetime.fromtimestamp(exp, timezone.utc):%d %b %Y}.")
    except Exception as e:
        await update.message.reply_text(f"Access set, but I couldn't message them (they may not have started the bot): {e}")


def make_backup():
    path = os.path.join(tempfile.gettempdir(), "surestake-backup.db")
    dst = sqlite3.connect(path)
    db.backup(dst)
    dst.close()
    return path


async def send_backup(bot, note="Scheduled backup"):
    path = make_backup()
    with open(path, "rb") as f:
        await bot.send_document(ADMIN_ID, document=f, filename=f"surestake-{datetime.now(timezone.utc):%Y%m%d-%H%M}.db",
                                caption=f"{note}. To restore, send this file back with the caption /restore")


async def backup_job(context: ContextTypes.DEFAULT_TYPE):
    try:
        await send_backup(context.bot)
    except Exception:
        log.exception("backup failed")


async def backup_cmd(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id == ADMIN_ID:
        await send_backup(ctx.bot, "Manual backup")


async def restore(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Admin sends a backup .db file with the caption /restore to load it into the live database."""
    if update.effective_chat.id != ADMIN_ID:
        return
    tmp = os.path.join(tempfile.gettempdir(), "surestake-restore.db")
    try:
        f = await update.message.document.get_file()
        await f.download_to_drive(tmp)
        src = sqlite3.connect(tmp)
        tables = {r[0] for r in src.execute("select name from sqlite_master where type='table'")}
        if not {"users", "payments"} <= tables:
            src.close()
            await update.message.reply_text("That file doesn't look like a SureStake backup.")
            return
        src.backup(db)
        src.close()
        init_db()
        n = db.execute("select count(*) from users").fetchone()[0]
        await update.message.reply_text(f"Restored. {n} users loaded.")
    except Exception as e:
        log.exception("restore failed")
        await update.message.reply_text(f"Restore failed: {e}")


def start_health_server():
    """Render web services must listen on $PORT; UptimeRobot pings this to keep the free service awake."""
    port = int(os.getenv("PORT", "0"))
    if not port:
        return

    class Health(BaseHTTPRequestHandler):
        def do_GET(self):
            self.send_response(200)
            self.end_headers()
            self.wfile.write(b"SureStake OK")

        def do_HEAD(self):
            self.send_response(200)
            self.end_headers()

        def log_message(self, *args):
            pass

    threading.Thread(target=HTTPServer(("0.0.0.0", port), Health).serve_forever, daemon=True).start()
    log.info("health server on port %s", port)


def subscribers_text():
    now = time.time()
    rows = db.execute(
        "select chat_id, plan, expires from users where plan is not null and expires>? order by expires",
        (now,)).fetchall()
    counts = {p: sum(1 for r in rows if r[1] == p) for p in PLANS}
    run_rate = sum(PLANS[p]["price"] * n for p, n in counts.items())
    soon = sum(1 for r in rows if r[2] < now + 7 * 86400)
    total = db.execute("select count(*) from users").fetchone()[0]
    pending = db.execute("select count(*) from payments where status='pending'").fetchone()[0]
    lines = [
        f"Users: {total} (active: {len(rows)})",
        f"Basic: {counts['basic']} | Premium: {counts['premium']}",
        f"Monthly run-rate: KSh {run_rate:,.0f}",
        f"Expiring within 7 days: {soon}",
        f"Pending M-Pesa approvals: {pending}",
    ]
    if rows:
        lines.append("")
        lines += [f"{cid} | {plan} | until {datetime.fromtimestamp(exp, timezone.utc):%d %b}"
                  for cid, plan, exp in rows[:25]]
        if len(rows) > 25:
            lines.append(f"...and {len(rows) - 25} more")
    return "\n".join(lines)


async def subscribers(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id == ADMIN_ID:
        await update.message.reply_text(subscribers_text())


def stats_text():
    now = time.time()
    n, avg, mx = db.execute(
        "select count(*), avg(last_seen-first_seen), max(last_seen-first_seen) from arbs where first_seen>?",
        (now - 86400,)).fetchone()
    sent_today = db.execute("select count(*) from sent where sent_at>=?", (now - now % 86400,)).fetchone()[0]
    if not n:
        return f"No arbs found in the last 24h. Alerts sent today: {sent_today}."
    return (f"Last 24h: {n} arbs found.\n"
            f"Average lifetime: {avg:.0f}s, longest: {mx:.0f}s (lower bounds: an arb seen in a single "
            f"poll counts as 0s, and polling runs every {POLL_SECONDS}s).\n"
            f"Alerts sent today: {sent_today}.")


async def stats(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id == ADMIN_ID:
        await update.message.reply_text(stats_text())


async def status(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    text, markup = myplan_screen(update.effective_chat.id)
    await update.message.reply_text(text, reply_markup=markup, parse_mode=HTML)


async def bankroll(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    try:
        amount = float(ctx.args[0])
        assert amount > 0
    except (IndexError, ValueError, AssertionError):
        await update.message.reply_text("Usage: /bankroll 20000")
        return
    get_user(update.effective_chat.id)
    db.execute("update users set bankroll=? where chat_id=?", (amount, update.effective_chat.id))
    db.commit()
    await update.message.reply_text(f"Bankroll set to KSh {amount:,.0f}. Stake splits will use this.")


# ---------- inline menus ----------
SEP = "━━━━━━━━━━━━━━━"
HTML = ParseMode.HTML
BOOK_NAMES = {"onexbet": "1xBet", "betway": "Betway", "pinnacle": "Pinnacle", "marathonbet": "Marathonbet"}
COIN_LABELS = {"usdt": "💵 USDT (TRC20)", "btc": "₿ Bitcoin", "eth": "◆ Ethereum", "ltc": "Ł Litecoin", "trx": "⚡ Tron"}
BANKROLL_PRESETS = (5000, 10000, 20000, 50000)


def esc(x):
    return html.escape(str(x))


def fmt_date(ts):
    return datetime.fromtimestamp(ts, timezone.utc).strftime("%d %b %Y")


def btn(text, data):
    return InlineKeyboardButton(text, callback_data=data)


def kb(*rows):
    return InlineKeyboardMarkup([list(r) for r in rows])


def home_btn():
    return btn("🏠 Menu", "home")


def home_screen(cid, name=None):
    u = get_user(cid)
    if is_active(u):
        status_line = f"✅ <b>{u[1].title()}</b> plan active until <b>{fmt_date(u[2])}</b>"
    else:
        status_line = "⚪ No active plan yet"
    greet = f"Welcome back, {esc(name)}!\n" if name else ""
    text = (f"<b>🎯 SureStake</b>\n<i>Surebet alerts with ready-made stake splits</i>\n{SEP}\n"
            f"{greet}{status_line}\n{pulse_line()}\n{SEP}\nWhat would you like to do?")
    rows = [[btn("💎 Plans & Subscribe", "plans")],
            [btn("📊 My Plan", "myplan"), btn("💰 Bankroll", "bankroll")],
            [btn("🧮 Calculator", "calc"), btn("📩 Sample Alert", "sample")],
            [btn("⚙️ Alert Settings", "settings"), btn("🎁 Refer & Earn", "ref")],
            [btn("🏦 Bookmakers", "books"), btn("❓ How it works", "how")]]
    if cid == ADMIN_ID:
        rows.append([btn("🛠 Admin Panel", "admin")])
    return text, InlineKeyboardMarkup(rows)


def plans_screen():
    b, p = PLANS["basic"], PLANS["premium"]
    text = (f"<b>💎 Plans &amp; Pricing</b>\n{SEP}\n"
            f"🥈 <b>Basic: KSh {b['price']:,} / month</b>\n"
            f"• 1X2 and moneyline arbs\n• Alerts delayed by {b['delay'] // 60} min\n"
            f"• Up to {b['daily_cap']} alerts a day\n• Stake calculator\n\n"
            f"🥇 <b>Premium: KSh {p['price']:,} / month</b>\n"
            f"• Instant alerts\n• Totals (over/under) markets too\n• No daily limit\n• Stake calculator\n{SEP}\n"
            "Pay with M-Pesa or crypto. Each plan lasts 30 days, and renewing adds time on top of what's left.")
    return text, kb([btn(f"🥈 Basic · KSh {b['price']:,}", "sub:basic")],
                    [btn(f"🥇 Premium · KSh {p['price']:,}", "sub:premium")],
                    [btn("‹ Back", "home")])


def method_screen(plan):
    price = PLANS[plan]["price"]
    text = (f"<b>Subscribe: {plan.title()}</b>\n{SEP}\n"
            f"KSh {price:,} for 30 days (about ${USD_PRICES[plan]:g} in crypto)\n{SEP}\nHow would you like to pay?")
    row = [btn("📱 M-Pesa", f"mp:{plan}")]
    if NP_KEY:
        row.append(btn("₿ Crypto", f"cr:{plan}"))
    return text, kb(row, [btn("‹ Back", "plans")])


def mpesa_screen(cid, plan):
    get_user(cid)
    db.execute("update users set pending_plan=? where chat_id=?", (plan, cid))
    db.commit()
    text = (f"<b>Pay with M-Pesa: {plan.title()}</b>\n{SEP}\n"
            f"1️⃣ Send <b>KSh {PLANS[plan]['price']:,}</b> to:\n<code>{esc(PAY_NUMBER)}</code> ({esc(PAY_NAME)})\n\n"
            "2️⃣ When you get the M-Pesa confirmation SMS, tap the button below and send me the code.\n"
            f"{SEP}\nYou'll be activated once the payment is verified.")
    return text, kb([btn("✅ I've paid", f"paid:{plan}")], [btn("‹ Back", f"sub:{plan}")])


def crypto_screen(plan):
    text = (f"<b>Pay with crypto: {plan.title()}</b>\n{SEP}\nPrice: about <b>${USD_PRICES[plan]:g}</b>\n"
            "Choose a coin. USDT on the Tron network usually has the lowest fees.")

    def c(k):
        return btn(COIN_LABELS[k], f"cc:{plan}:{k}")
    return text, kb([c("usdt"), c("btc")], [c("eth"), c("ltc")], [c("trx")], [btn("‹ Back", f"sub:{plan}")])


def myplan_screen(cid):
    u = get_user(cid)
    if is_active(u):
        cfg = PLANS[u[1]]
        left = max(0, int((u[2] - time.time()) // 86400))
        delay = "instant" if cfg["delay"] == 0 else f"{cfg['delay'] // 60} min delay"
        cap = "no daily limit" if cfg["daily_cap"] > 1000 else f"up to {cfg['daily_cap']} a day"
        text = (f"<b>📊 My Plan</b>\n{SEP}\n🏷 Plan: <b>{u[1].title()}</b>\n"
                f"📅 Active until: <b>{fmt_date(u[2])}</b> ({left} days left)\n"
                f"⚡ Alerts: {delay}, {cap}\n💰 Bankroll: <b>KSh {u[4]:,.0f}</b>")
        rows = [[btn("🔁 Renew / Upgrade", "plans")], [btn("💰 Change bankroll", "bankroll")], [home_btn()]]
    else:
        text = (f"<b>📊 My Plan</b>\n{SEP}\nYou don't have an active plan yet.\n"
                f"💰 Bankroll: <b>KSh {u[4]:,.0f}</b>")
        rows = [[btn("💎 See plans", "plans")], [home_btn()]]
    return text, InlineKeyboardMarkup(rows)


def bankroll_screen(cid, saved=False):
    u = get_user(cid)
    note = "\n✅ <b>Saved.</b>" if saved else ""
    text = (f"<b>💰 Bankroll</b>\n{SEP}\nCurrent: <b>KSh {u[4]:,.0f}</b>{note}\n\n"
            "This is the total amount you split across the legs of an alert. Pick a preset or enter your own.")
    presets = [btn(f"{v:,}", f"br:{v}") for v in BANKROLL_PRESETS]
    return text, kb(presets[:2], presets[2:], [btn("✏️ Custom amount", "br:custom")], [btn("‹ Back", "home")])


def books_screen(cid):
    u = get_user(cid)
    plan = u[1] if is_active(u) else "none"
    rows = []
    for k in sorted(load_links()):
        url = book_link(k, plan, cid)
        if url:
            rows.append([InlineKeyboardButton(f"🔗 Open {BOOK_NAMES.get(k, k.title())}", url=url)])
    if rows:
        text = (f"<b>🏦 Bookmakers</b>\n{SEP}\nOpen an account to place the legs of an alert.\n\n"
                "<i>These are affiliate links: we may earn a commission at no cost to you.</i>")
    else:
        text = f"<b>🏦 Bookmakers</b>\n{SEP}\nNo bookmaker links are available yet."
    rows.append([btn("‹ Back", "home")])
    return text, InlineKeyboardMarkup(rows)


def how_screen():
    text = (f"<b>❓ How it works</b>\n{SEP}\n"
            "1️⃣ We scan odds across bookmakers every couple of minutes.\n"
            "2️⃣ When prices at different bookmakers lock in a profit whatever the result, you get an alert.\n"
            "3️⃣ The alert shows which bookmaker to use for each outcome and how much to stake from your bankroll.\n"
            "4️⃣ Place every leg quickly, before the odds move.\n"
            f"{SEP}\n⚠️ Surebets are low-risk, not risk-free. Odds can change, bets can be limited or rejected, "
            "and taxes and fees apply. Alerts are information, not a guarantee of profit. 18+ only, and only use "
            "money you can afford to tie up.")
    return text, kb([btn("💎 Plans & Subscribe", "plans")], [btn("‹ Back", "home")])


def pulse_line():
    rows = db.execute("select payload from arbs where first_seen>?", (time.time() - 86400,)).fetchall()
    if not rows:
        return "📡 Scanning markets around the clock"
    best = max(json.loads(r[0]).get("profit", 0) for r in rows)
    return f"📡 Last 24h: <b>{len(rows)}</b> surebets spotted · best <b>{best:.2f}%</b>"


def welcome_screen(name=None):
    hi = f", {esc(name)}" if name else ""
    text = (f"<b>🎯 Welcome to SureStake{hi}!</b>\n<i>Spot surebets before they vanish.</i>\n{SEP}\n"
            "Price gaps between bookmakers can lock in a profit whatever the result. We scan the odds around the "
            "clock and message you the moment one appears, with the exact stake for every bet.\n\n"
            "<b>✨ What you get</b>\n"
            "⚡ Live surebet alerts\n"
            "🧮 A ready-made stake split for your bankroll\n"
            "🔗 One-tap buttons to open each bookmaker\n"
            "🎚 Alerts filtered to the profit level you want\n"
            "🎁 Free days when friends join\n"
            f"{SEP}\n{pulse_line()}\n{SEP}\n"
            "👇 <b>New here?</b> See a sample alert or try the free calculator.")
    return text, kb([btn("💎 See Plans & Pricing", "plans")],
                    [btn("📩 Sample Alert", "sample"), btn("🧮 Free Calculator", "calc")],
                    [btn("🎁 Refer & Earn", "ref"), btn("❓ How it works", "how")],
                    [btn("🏠 Main menu", "home")])


def calc_screen():
    text = (f"<b>🧮 Surebet Calculator</b>\n{SEP}\n"
            "Send me the best odds for each outcome, separated by spaces.\n\n"
            "• Two outcomes: <code>2.10 2.05</code>\n"
            "• Three outcomes: <code>3.40 3.60 2.30</code>\n"
            "• With your own bankroll: <code>2.10 2.05 / 10000</code>\n\n"
            "I'll tell you if it's a surebet and how to split your stake. Send as many as you like.\n"
            "<i>Taxes and bookmaker fees aren't included.</i>")
    return text, kb([btn("‹ Back", "home")])


def calc_text(raw, default_bankroll):
    """Returns an HTML result, or None if the input can't be read."""
    left, _, right = raw.partition("/")
    try:
        odds = [float(x) for x in re.split(r"[\s,;]+", left.strip()) if x]
        bankroll = float(re.sub(r"[,\s]|ksh", "", right, flags=re.I)) if right.strip() else default_bankroll
    except ValueError:
        return None
    if not 2 <= len(odds) <= 4 or any(o <= 1 for o in odds) or bankroll <= 0:
        return None
    tot = sum(1 / o for o in odds)
    if tot < 1:
        lines = [f"✅ <b>Surebet!</b> Profit locked in: <b>{(1 / tot - 1) * 100:.2f}%</b>", ""]
        for i, o in enumerate(odds, 1):
            lines.append(f"Bet {i} @ {o:g}: <b>KSh {bankroll * (1 / o) / tot:,.0f}</b>")
        lines += ["", f"Bankroll KSh {bankroll:,.0f} → return about <b>KSh {bankroll / tot:,.0f}</b> "
                      f"(profit about KSh {bankroll / tot - bankroll:,.0f})"]
    else:
        lines = [f"❌ <b>Not a surebet.</b> The combined margin is <b>{(tot - 1) * 100:.2f}%</b> against you.", "",
                 "Look for higher odds on at least one outcome."]
    return "\n".join(lines)


def sample_screen():
    start = (datetime.now(timezone.utc) + timedelta(hours=3)).strftime("%Y-%m-%dT%H:%M:%SZ")
    legs = {"Example FC": [2.06, "Bookmaker A", 2.06, "x"], "Sample United": [2.02, "Bookmaker B", 2.02, "y"]}
    tot = sum(1 / v[0] for v in legs.values())
    a = {"sport": "Example League", "home": "Example FC", "away": "Sample United", "start": start,
         "market": "h2h", "point": None, "profit": round((1 / tot - 1) * 100, 2), "legs": legs}
    text = (f"<b>📩 Sample alert</b>\n{SEP}\n<i>Example numbers only, to show you the format.</i>\n\n"
            f"{esc(format_alert(a, 10000))}\n{SEP}\n"
            "Real alerts look like this, with buttons to open each bookmaker. Your stakes follow your own bankroll.")
    return text, kb([btn("💎 Get alerts like this", "plans")], [btn("🧮 Try the calculator", "calc")],
                    [btn("‹ Back", "home")])


def settings_screen(cid):
    get_user(cid)
    minp, on = db.execute("select coalesce(min_profit,0), coalesce(alerts_on,1) from users where chat_id=?",
                          (cid,)).fetchone()
    shown = "any" if not minp else f"{minp:g}%+"
    text = (f"<b>⚙️ Alert Settings</b>\n{SEP}\n🔔 Alerts: <b>{'ON' if on else 'PAUSED'}</b>\n"
            f"🎚 Minimum profit: <b>{shown}</b>\n\nA higher minimum means fewer, bigger alerts.")

    def chip(v, label):
        return btn(("✅ " if minp == v else "") + label, f"minp:{v}")
    return text, kb([btn("⏸ Pause alerts" if on else "▶️ Resume alerts", "alerts:toggle")],
                    [chip(0, "Any"), chip(1, "1%+"), chip(2, "2%+"), chip(3, "3%+")],
                    [btn("‹ Back", "home")])


def referral_screen(cid):
    get_user(cid)
    link = f"https://t.me/{BOT_USERNAME}?start=ref_{cid}"
    joined = db.execute("select count(*) from users where referred_by=?", (cid,)).fetchone()[0]
    paid_n = db.execute("select count(*) from users where referred_by=? and ref_rewarded=1", (cid,)).fetchone()[0]
    text = (f"<b>🎁 Refer &amp; Earn</b>\n{SEP}\n"
            f"Invite friends. When someone you refer subscribes, you get <b>{REFERRAL_BONUS_DAYS} free days</b>.\n\n"
            f"Your link (tap to copy):\n<code>{esc(link)}</code>\n{SEP}\n"
            f"👥 Joined: <b>{joined}</b>\n💎 Subscribed: <b>{paid_n}</b>\n"
            f"🎁 Free days earned: <b>{paid_n * REFERRAL_BONUS_DAYS}</b>")
    share = "https://t.me/share/url?" + urlencode(
        {"url": link, "text": "Surebet alerts with ready-made stake splits. Check out SureStake 🎯"})
    return text, InlineKeyboardMarkup([[InlineKeyboardButton("📤 Share your link", url=share)],
                                       [btn("‹ Back", "home")]])


async def reward_referrer(bot, cid):
    """Give the referrer free days the first time someone they referred pays for a plan."""
    row = db.execute("select referred_by, coalesce(ref_rewarded,0) from users where chat_id=?", (cid,)).fetchone()
    if not row or not row[0] or row[1]:
        return
    ref = row[0]
    db.execute("update users set ref_rewarded=1 where chat_id=?", (cid,))
    db.commit()
    ru = get_user(ref)
    plan = ru[1] if is_active(ru) else "basic"
    exp = activate(ref, plan, REFERRAL_BONUS_DAYS)
    try:
        await bot.send_message(
            ref, f"🎉 Someone you referred just subscribed! You earned {REFERRAL_BONUS_DAYS} free days. "
                 f"Your {plan.title()} plan now runs until {fmt_date(exp)}.",
            reply_markup=kb([btn("📊 My Plan", "myplan")]))
    except Exception as e:
        log.warning("referral notify failed %s: %s", ref, e)


def admin_screen(note=""):
    now = time.time()
    active = db.execute("select count(*) from users where plan is not null and expires>?", (now,)).fetchone()[0]
    pending = db.execute("select count(*) from payments where status='pending'").fetchone()[0]
    text = (f"<b>🛠 Admin Panel</b>\n{SEP}\nActive subscribers: <b>{active}</b>\nPending M-Pesa payments: <b>{pending}</b>"
            + (f"\n\n{note}" if note else ""))
    return text, kb([btn("👥 Subscribers", "adm:subs"), btn("📈 Stats", "adm:stats")],
                    [btn(f"🧾 Pending ({pending})", "adm:pending"), btn("💾 Backup", "adm:backup")],
                    [btn("‹ Back", "home")])


def pending_screen():
    rows = db.execute("select id, chat_id, plan, code from payments where status='pending' order by id limit 8").fetchall()
    if not rows:
        return f"<b>🧾 Pending payments</b>\n{SEP}\nNothing waiting. All caught up.", kb([btn("‹ Back", "admin")])
    lines = [f"<b>🧾 Pending payments</b>\n{SEP}",
             "Check each code in your M-Pesa statement first.", ""]
    lines += [f"#{i} · {esc(plan)} · <code>{esc(code)}</code> · chat {cid}" for i, cid, plan, code in rows]
    buttons = [[btn(f"✅ #{i} {plan}", f"ap:{i}"), btn(f"❌ #{i}", f"rj:{i}")] for i, _, plan, _ in rows]
    return "\n".join(lines), InlineKeyboardMarkup(buttons + [[btn("‹ Back", "admin")]])


async def show(q, text, markup):
    try:
        await q.edit_message_text(text, reply_markup=markup, parse_mode=HTML, disable_web_page_preview=True)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise


async def on_button(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    data = q.data or ""
    cid = update.effective_chat.id

    if data.startswith(("ap:", "rj:")):  # approve / reject buttons, admin only
        if cid != ADMIN_ID:
            await q.answer()
            return
        result = await approve_payment(ctx.bot, data[3:], data.startswith("ap:"))
        await q.answer(result)
        text, markup = pending_screen()
        await show(q, text, markup)
        return

    await q.answer()
    ctx.user_data.pop("await", None)
    text = markup = None
    parts = data.split(":")
    plan = parts[1] if len(parts) > 1 and parts[1] in PLANS else None

    if data == "home":
        text, markup = home_screen(cid)
    elif data == "plans":
        text, markup = plans_screen()
    elif parts[0] == "sub" and plan:
        text, markup = method_screen(plan)
    elif parts[0] == "mp" and plan:
        text, markup = mpesa_screen(cid, plan)
    elif parts[0] == "paid" and plan:
        ctx.user_data["await"] = ("code", plan)
        text = (f"<b>Send your M-Pesa code</b>\n{SEP}\nType the confirmation code from the SMS as a message now "
                "(for example <code>QWE1R2T3Y4</code>).")
        markup = kb([btn("✖ Cancel", "home")])
    elif parts[0] == "cr" and plan and NP_KEY:
        text, markup = crypto_screen(plan)
    elif parts[0] == "cc" and plan and len(parts) == 3 and parts[2] in COINS and NP_KEY:
        get_user(cid)
        text, markup = await create_crypto_payment(cid, plan, parts[2])
    elif data == "myplan":
        text, markup = myplan_screen(cid)
    elif data == "bankroll":
        text, markup = bankroll_screen(cid)
    elif data == "br:custom":
        ctx.user_data["await"] = ("bankroll", None)
        text = f"<b>Custom bankroll</b>\n{SEP}\nType your amount in KSh as a message, for example <code>35000</code>."
        markup = kb([btn("✖ Cancel", "bankroll")])
    elif parts[0] == "br":
        try:
            amount = float(parts[1])
        except (IndexError, ValueError):
            return
        get_user(cid)
        db.execute("update users set bankroll=? where chat_id=?", (amount, cid))
        db.commit()
        text, markup = bankroll_screen(cid, saved=True)
    elif data == "calc":
        ctx.user_data["await"] = ("calc", None)
        text, markup = calc_screen()
    elif data == "sample":
        text, markup = sample_screen()
    elif data == "ref":
        text, markup = referral_screen(cid)
    elif data == "settings":
        text, markup = settings_screen(cid)
    elif data == "alerts:toggle":
        get_user(cid)
        db.execute("update users set alerts_on = 1 - coalesce(alerts_on, 1) where chat_id=?", (cid,))
        db.commit()
        text, markup = settings_screen(cid)
    elif parts[0] == "minp" and len(parts) == 2:
        try:
            value = float(parts[1])
        except ValueError:
            return
        get_user(cid)
        db.execute("update users set min_profit=? where chat_id=?", (value, cid))
        db.commit()
        text, markup = settings_screen(cid)
    elif data == "books":
        text, markup = books_screen(cid)
    elif data == "how":
        text, markup = how_screen()
    elif data == "admin" or parts[0] == "adm":
        if cid != ADMIN_ID:
            return
        if data == "admin":
            text, markup = admin_screen()
        elif data == "adm:subs":
            text, markup = f"<pre>{esc(subscribers_text())}</pre>", kb([btn("‹ Back", "admin")])
        elif data == "adm:stats":
            text, markup = f"<pre>{esc(stats_text())}</pre>", kb([btn("‹ Back", "admin")])
        elif data == "adm:pending":
            text, markup = pending_screen()
        elif data == "adm:backup":
            await send_backup(ctx.bot, "Manual backup")
            text, markup = admin_screen("💾 Backup sent to this chat.")
    if text:
        await show(q, text, markup)


async def on_text(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Handles replies expected after a button: an M-Pesa code or a custom bankroll amount."""
    state = ctx.user_data.get("await")
    if not state or not update.message or not update.message.text:
        return
    kind, _ = state
    cid = update.effective_chat.id
    text = update.message.text.strip()
    if kind == "code":
        ok, msg = await submit_payment_code(ctx.bot, cid, text)
        if ok:
            ctx.user_data.pop("await", None)
        await update.message.reply_text(msg, reply_markup=kb([home_btn()]))
    elif kind == "calc":
        result = calc_text(text, get_user(cid)[4])
        if result is None:
            await update.message.reply_text("I couldn't read that. Send odds like 2.10 2.05 (or 2.10 2.05 / 10000).")
        else:
            await update.message.reply_text(result, parse_mode=HTML, reply_markup=kb([home_btn()]))
    elif kind == "bankroll":
        try:
            amount = float(re.sub(r"[,\s]|ksh", "", text, flags=re.I))
            assert 1000 <= amount <= 10_000_000
        except (ValueError, AssertionError):
            await update.message.reply_text("Please send a number between 1,000 and 10,000,000, for example 35000.")
            return
        get_user(cid)
        db.execute("update users set bankroll=? where chat_id=?", (amount, cid))
        db.commit()
        ctx.user_data.pop("await", None)
        await update.message.reply_text(f"✅ Bankroll set to KSh {amount:,.0f}.",
                                        reply_markup=kb([btn("📊 My Plan", "myplan"), home_btn()]))


async def post_init(app):
    global BOT_USERNAME
    BOT_USERNAME = app.bot.username or BOT_USERNAME
    await app.bot.set_my_commands([
        BotCommand("menu", "Open the main menu"), BotCommand("status", "My plan"),
        BotCommand("books", "Bookmaker links"), BotCommand("bankroll", "Set your bankroll, e.g. /bankroll 20000")])


def main():
    start_health_server()
    app = Application.builder().token(BOT_TOKEN).post_init(post_init).build()
    for name, fn in [("start", start), ("menu", menu), ("pay", pay), ("crypto", crypto), ("paid", paid), ("approve", approve),
                     ("reject", reject), ("status", status), ("books", books), ("subscribers", subscribers), ("grant", grant), ("backup", backup_cmd), ("stats", stats), ("bankroll", bankroll)]:
        app.add_handler(CommandHandler(name, fn))
    app.add_handler(MessageHandler(filters.Document.ALL & filters.CaptionRegex(r"^/restore"), restore))
    app.add_handler(CallbackQueryHandler(on_button))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, on_text))
    app.job_queue.run_repeating(tick, interval=POLL_SECONDS, first=5)
    app.job_queue.run_repeating(backup_job, interval=6 * 3600, first=300)
    app.job_queue.run_repeating(check_crypto, interval=60, first=30)
    app.job_queue.run_repeating(reminders, interval=6 * 3600, first=60)
    app.run_polling()


if __name__ == "__main__":
    main()
