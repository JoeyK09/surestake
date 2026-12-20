"""
SureStake - surebet alert bot (MVP)
- Polls The Odds API, finds 2-way / 3-way arbs, sends Telegram alerts
- Basic: delayed alerts, h2h only, daily cap. Premium: instant, h2h + totals.
- Payments: manual M-Pesa. User pays, sends the code with /paid, admin approves.
"""
import os
import json
import hashlib
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, HTTPServer
import time
import sqlite3
import asyncio
import logging
from datetime import datetime, timezone

import requests
from dotenv import load_dotenv
from telegram import Update
from telegram.ext import Application, CommandHandler, ContextTypes, MessageHandler, filters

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
    for col in ("reminded_for", "expired_for"):  # which expiry date a reminder was already sent for
        try:
            db.execute(f"alter table users add column {col} real default 0")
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
    start = parse_ts(a["start"]).strftime("%a %d %b %H:%M UTC")
    market = a["market"] + (f" {a['point']}" if a["point"] is not None else "")
    lines = [
        f"SureStake | {a['profit']:.2f}% | {a['sport']}",
        f"{a['home']} vs {a['away']}",
        f"Kickoff: {start}",
        f"Market: {market}",
        "",
    ]
    any_link = False
    for name, (eff, book, raw, bkey) in a["legs"].items():
        stake = bankroll * (1 / eff) / tot
        lines.append(f"{name} @ {raw} on {book}: KSh {stake:,.0f}")
        link = book_link(bkey, plan, cid)
        if link:
            lines.append(f"   Open {book}: {link}")
            any_link = True
    note = " (after tax)" if TAXED_BOOKS and (STAKE_TAX_PCT or WIN_TAX_PCT) else ""
    lines += ["", f"Bankroll KSh {bankroll:,.0f} -> return about KSh {bankroll / tot:,.0f}{note}",
              "Odds move fast. Check each price before you place any leg."]
    if any_link:
        lines.append("Some links are affiliate links: we may earn a commission at no cost to you.")
    return "\n".join(lines)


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
            "select chat_id, plan, expires, pending_plan, bankroll from users").fetchall() if is_active(u)]
        day_start = ts - ts % 86400
        for cid, plan, _, _, bankroll in users:
            cfg = PLANS[plan]
            sent_today = db.execute(
                "select count(*) from sent where chat_id=? and sent_at>=?", (cid, day_start)).fetchone()[0]
            for key, first_seen, payload in sorted(live, key=lambda r: -json.loads(r[2])["profit"]):
                a = json.loads(payload)
                if a["market"] not in cfg["markets"] or ts - first_seen < cfg["delay"]:
                    continue
                if sent_today >= cfg["daily_cap"]:
                    break
                if db.execute("select 1 from sent where chat_id=? and key=?", (cid, key)).fetchone():
                    continue
                try:
                    await context.bot.send_message(cid, format_alert(a, bankroll, plan, cid))
                    db.execute("insert into sent values(?,?,?)", (cid, key, ts))
                    db.commit()
                    sent_today += 1
                except Exception as e:
                    log.warning("send failed %s: %s", cid, e)
    except Exception:
        log.exception("tick failed")


# ---------- bot commands ----------
async def start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    get_user(update.effective_chat.id)
    await update.message.reply_text(
        "Welcome to SureStake: live surebet alerts with stake splits.\n\n"
        f"Basic - KSh {PLANS['basic']['price']:,}/month: 1X2 and moneyline arbs, delayed alerts, up to 10 a day.\n"
        f"Premium - KSh {PLANS['premium']['price']:,}/month: instant alerts, totals markets, no daily cap.\n\n"
        "/pay basic or /pay premium to subscribe with M-Pesa\n/crypto basic usdt to pay with crypto\n/books for bookmaker sign-up links\n/status to see your plan\n/bankroll 20000 to set your stake budget"
    )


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


async def crypto(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not NP_KEY:
        await update.message.reply_text("Crypto payments aren't enabled yet. Use /pay for M-Pesa.")
        return
    plan = ctx.args[0].lower() if ctx.args else ""
    coin = ctx.args[1].lower() if len(ctx.args) > 1 else "usdt"
    if plan not in PLANS or coin not in COINS:
        await update.message.reply_text(
            "Usage: /crypto basic usdt\nPlans: basic, premium\nCoins: " + ", ".join(COINS))
        return
    cid = update.effective_chat.id
    get_user(cid)
    try:
        d = await asyncio.to_thread(np_request, "POST", "/payment", json={
            "price_amount": USD_PRICES[plan], "price_currency": "usd", "pay_currency": COINS[coin],
            "order_id": f"{cid}-{plan}-{int(time.time())}", "order_description": f"SureStake {plan} 30 days"})
    except Exception:
        log.exception("nowpayments create failed")
        await update.message.reply_text("Couldn't create the crypto payment right now. Try again or use /pay for M-Pesa.")
        return
    db.execute("insert into crypto values(?,?,?,?,?,?,?,?)",
               (str(d["payment_id"]), cid, plan, d.get("payment_status", "waiting"),
                d["pay_address"], str(d["pay_amount"]), d["pay_currency"], time.time()))
    db.commit()
    net = " (TRON / TRC20 network)" if d["pay_currency"] == "usdttrc20" else ""
    await update.message.reply_text(
        f"{plan.title()} plan: send exactly {d['pay_amount']} {d['pay_currency'].upper()}{net} to:\n\n"
        f"{d['pay_address']}\n\n"
        "Use the exact amount and the right network. Sending the wrong amount or network can mean lost funds "
        "or no activation. Your plan activates automatically once the payment is confirmed. "
        "Pay soon, because the payment window is limited.")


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


async def paid(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    cid = update.effective_chat.id
    u = get_user(cid)
    if not ctx.args or not u[3]:
        await update.message.reply_text("Choose a plan first with /pay basic or /pay premium, then send /paid CODE")
        return
    code = ctx.args[0].upper()
    try:
        cur = db.execute("insert into payments(chat_id, plan, code, created) values(?,?,?,?)",
                         (cid, u[3], code, time.time()))
        db.commit()
    except sqlite3.IntegrityError:
        await update.message.reply_text("That code has already been submitted.")
        return
    await update.message.reply_text("Got it. You'll be activated once your payment is confirmed.")
    await ctx.bot.send_message(
        ADMIN_ID, f"Payment #{cur.lastrowid}: {u[3]} (KSh {PLANS[u[3]]['price']:,}), code {code}, chat {cid}\n"
                  f"Check it in your M-Pesa statement, then /approve {cur.lastrowid} or /reject {cur.lastrowid}")


async def approve(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id != ADMIN_ID or not ctx.args:
        return
    row = db.execute("select chat_id, plan from payments where id=? and status='pending'",
                     (ctx.args[0],)).fetchone()
    if not row:
        await update.message.reply_text("No pending payment with that id.")
        return
    cid, plan = row
    exp = activate(cid, plan)
    db.execute("update payments set status='approved' where id=?", (ctx.args[0],))
    db.commit()
    await update.message.reply_text(f"Approved #{ctx.args[0]}.")
    await ctx.bot.send_message(cid, f"Payment confirmed. {plan.title()} is active until "
                                    f"{datetime.fromtimestamp(exp, timezone.utc):%d %b %Y}.")


async def reject(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id != ADMIN_ID or not ctx.args:
        return
    row = db.execute("select chat_id from payments where id=? and status='pending'", (ctx.args[0],)).fetchone()
    if not row:
        await update.message.reply_text("No pending payment with that id.")
        return
    db.execute("update payments set status='rejected' where id=?", (ctx.args[0],))
    db.commit()
    await update.message.reply_text(f"Rejected #{ctx.args[0]}.")
    await ctx.bot.send_message(row[0], "We couldn't verify that payment. Please check the code and try again.")


async def books(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    cid = update.effective_chat.id
    u = get_user(cid)
    plan = u[1] if is_active(u) else "none"
    rows = [f"{k}: {book_link(k, plan, cid)}" for k in sorted(load_links())]
    if not rows:
        await update.message.reply_text("No bookmaker links configured yet.")
        return
    await update.message.reply_text(
        "Bookmakers:\n" + "\n".join(rows) + "\n\nThese are affiliate links: we may earn a commission at no cost to you.")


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
                await context.bot.send_message(cid, msg)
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


async def subscribers(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id != ADMIN_ID:
        return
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
    await update.message.reply_text("\n".join(lines))


async def stats(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_chat.id != ADMIN_ID:
        return
    now = time.time()
    n, avg, mx = db.execute(
        "select count(*), avg(last_seen-first_seen), max(last_seen-first_seen) from arbs where first_seen>?",
        (now - 86400,)).fetchone()
    sent_today = db.execute("select count(*) from sent where sent_at>=?", (now - now % 86400,)).fetchone()[0]
    if not n:
        await update.message.reply_text(f"No arbs found in the last 24h. Alerts sent today: {sent_today}.")
        return
    await update.message.reply_text(
        f"Last 24h: {n} arbs found.\n"
        f"Average lifetime: {avg:.0f}s, longest: {mx:.0f}s (these are lower bounds: an arb seen in a single "
        f"poll counts as 0s, and polling runs every {POLL_SECONDS}s).\n"
        f"Alerts sent today: {sent_today}.")


async def status(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    u = get_user(update.effective_chat.id)
    if is_active(u):
        exp = datetime.fromtimestamp(u[2], timezone.utc)
        await update.message.reply_text(f"Plan: {u[1].title()} until {exp:%d %b %Y}\nBankroll: KSh {u[4]:,.0f}")
    else:
        await update.message.reply_text("No active plan. Use /pay basic or /pay premium.")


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


def main():
    start_health_server()
    app = Application.builder().token(BOT_TOKEN).build()
    for name, fn in [("start", start), ("pay", pay), ("crypto", crypto), ("paid", paid), ("approve", approve),
                     ("reject", reject), ("status", status), ("books", books), ("subscribers", subscribers), ("grant", grant), ("backup", backup_cmd), ("stats", stats), ("bankroll", bankroll)]:
        app.add_handler(CommandHandler(name, fn))
    app.add_handler(MessageHandler(filters.Document.ALL & filters.CaptionRegex(r"^/restore"), restore))
    app.job_queue.run_repeating(tick, interval=POLL_SECONDS, first=5)
    app.job_queue.run_repeating(backup_job, interval=6 * 3600, first=300)
    app.job_queue.run_repeating(check_crypto, interval=60, first=30)
    app.job_queue.run_repeating(reminders, interval=6 * 3600, first=60)
    app.run_polling()


if __name__ == "__main__":
    main()
