"""
Milliy sertifikatga tayyorgarlik boti (Matematika, Fizika, Ona tili)

O'rnatish:  pip install aiogram
Ishga tushirish:
    Linux/Mac:  export BOT_TOKEN="token"  &&  python bot.py
    Windows:    set BOT_TOKEN=token       &&  python bot.py

O'z savollaringiz: bot.py yoniga savollar.csv qo'ying (UTF-8):
    fan,savol,togri,xato1,xato2,xato3
    matematika,"2+2=?",4,3,5,6
fan qiymati: matematika | fizika | onatili

Admin (ixtiyoriy): ADMIN_ID o'zgaruvchisiga Telegram ID raqamingizni yozing.
Admin botga CSV fayl yuborsa savollar qo'shiladi, /stat statistikani ko'rsatadi.
"""
import asyncio
import contextlib
import csv
import io
import html
import json
import logging
import os
import random
import sqlite3
import time
from itertools import product
from pathlib import Path

from aiogram import Bot, Dispatcher, F
from aiohttp import web
from aiogram.client.default import DefaultBotProperties
from aiogram.exceptions import TelegramBadRequest
from aiogram.filters import Command, CommandStart
from aiogram.types import (CallbackQuery, InlineKeyboardButton,
                           InlineKeyboardMarkup, Message)

BASE = Path(__file__).parent
DB_PATH = BASE / "test_bot.db"
CSV_PATH = BASE / "savollar.csv"
BANK_SIZE, TEST_SIZE = 1000, 30
SUBJECTS = {"matematika": "📐 Matematika", "fizika": "⚛️ Fizika", "onatili": "📚 Ona tili"}
rng = random.SystemRandom()
TIME_LIMIT = 45 * 60          # bitta test uchun soniya
ADMIN_ID = int(os.getenv("ADMIN_ID", "0"))


# ───────────────────────── SAVOLLAR GENERATORI ─────────────────────────
def num(x):
    x = round(float(x), 2)
    return str(int(x)) if x.is_integer() else str(x)


def q_num(text, answer, unit="", r=random):
    """Sonli savol: 1 to'g'ri va 3 ta har xil noto'g'ri javob."""
    step = max(1, round(abs(answer) * 0.1))
    pool = [answer + step, answer - step, answer + 2 * step, answer * 2,
            answer / 2, answer + 3 * step, answer - 2 * step, answer * 10]
    r.shuffle(pool)
    wrong = []
    for v in pool:
        if num(v) != num(answer) and num(v) not in wrong and (v > 0 or answer <= 0):
            wrong.append(num(v))
        if len(wrong) == 3:
            break
    k = 4
    while len(wrong) < 3:
        wrong.append(num(answer + k * step))
        k += 1
    suffix = f" {unit}" if unit else ""
    return {"q": text, "a": num(answer) + suffix, "w": [w + suffix for w in wrong]}


def math_templates(r):
    a, b, x = r.randint(2, 15), r.randint(1, 60), r.randint(-20, 30)
    yield q_num(f"Tenglamani yeching: {a}x + {b} = {a * x + b}", x, r=r)
    p, q = r.randint(1, 15), r.randint(1, 15)
    yield q_num(f"x² − {p + q}x + {p * q} = 0 tenglama ildizlari yig'indisini toping.", p + q, r=r)
    pct, base = r.choice([5, 10, 15, 20, 25, 30, 40, 50, 60, 75]), r.randint(2, 90) * 20
    yield q_num(f"{base} sonining {pct}% ini toping.", base * pct / 100, r=r)
    a1, d, n = r.randint(1, 20), r.randint(2, 9), r.randint(8, 30)
    yield q_num(f"Arifmetik progressiyada a₁ = {a1}, d = {d}. a({n}) ni toping.", a1 + (n - 1) * d, r=r)
    b1, g, m = r.randint(1, 9), r.randint(2, 4), r.randint(3, 6)
    yield q_num(f"Geometrik progressiyada b₁ = {b1}, q = {g}. b({m}) ni toping.", b1 * g ** (m - 1), r=r)
    w, h = r.randint(3, 40), r.randint(3, 40)
    yield q_num(f"Tomonlari {w} cm va {h} cm bo'lgan to'g'ri to'rtburchak yuzini toping.", w * h, "cm²", r)
    k, c, t = r.randint(2, 9), r.randint(1, 20), r.randint(1, 10)
    yield q_num(f"f(x) = {k}x² + {c}x. f′({t}) ni hisoblang.", 2 * k * t + c, r=r)
    base2, e1, e2 = r.choice([2, 3, 5]), r.randint(1, 5), r.randint(1, 5)
    yield q_num(f"log_{base2}({base2 ** e1}) + log_{base2}({base2 ** e2}) ni hisoblang.", e1 + e2, r=r)


def physics_templates(r):
    v, t = r.randint(3, 40), r.randint(2, 60)
    yield q_num(f"Jism {t} s da {v * t} m yo'l bosdi. Tekis harakat tezligini toping.", v, "m/s", r)
    m, a = r.randint(2, 100), r.randint(2, 15)
    yield q_num(f"Massasi {m} kg jism {a} m/s² tezlanish olmoqda. Teng ta'sir etuvchi kuchni toping.", m * a, "N", r)
    m2, v2 = r.randint(2, 40), r.randint(2, 30)
    yield q_num(f"Massasi {m2} kg, tezligi {v2} m/s jismning kinetik energiyasini toping.", m2 * v2 ** 2 / 2, "J", r)
    cur, res = r.randint(1, 20), r.randint(2, 100)
    yield q_num(f"Qarshiligi {res} Ω o'tkazgichdagi kuchlanish {cur * res} V. Tok kuchini toping.", cur, "A", r)
    u, i = r.randint(5, 240), r.randint(2, 15)
    yield q_num(f"Kuchlanish {u} V, tok kuchi {i} A. Elektr quvvatini toping.", u * i, "W", r)
    rho, vol = r.randint(5, 120) * 100, r.randint(2, 20)
    yield q_num(f"Hajmi {vol} m³ jismning massasi {rho * vol} kg. Zichligini toping.", rho, "kg/m³", r)
    pr, s = r.randint(2, 90) * 100, r.randint(2, 15)
    yield q_num(f"{pr * s} N kuch {s} m² yuzaga tik ta'sir qilmoqda. Bosimni toping.", pr, "Pa", r)
    m3, h = r.randint(2, 80), r.randint(2, 50)
    yield q_num(f"{m3} kg jism {h} m balandlikda. Potensial energiyasini toping (g = 10 m/s²).", m3 * 10 * h, "J", r)
    mw, dt = r.randint(1, 20), r.randint(5, 80)
    yield q_num(f"{mw} kg suvni {dt} °C ga isitish uchun issiqlik miqdorini toping "
                f"(c = 4200 J/(kg·°C)).", 4200 * mw * dt / 1000, "kJ", r)
    mp, vp = r.randint(2, 90), r.randint(2, 40)
    yield q_num(f"Massasi {mp} kg, tezligi {vp} m/s bo'lgan jism impulsini toping.", mp * vp, "kg·m/s", r)
    f, d = r.randint(5, 200), r.randint(2, 50)
    yield q_num(f"{f} N kuch ta'sirida jism kuch yo'nalishida {d} m ko'chdi. Bajarilgan ishni toping.", f * d, "J", r)
    s1, s2 = r.randint(3, 30), r.randint(3, 30)
    yield q_num(f"Katetlari {3 * s1} va {4 * s1} bo'lgan to'g'ri burchakli uchburchak gipotenuzasini toping.", 5 * s1, r=r)
    cnt, avg = r.randint(3, 9), r.randint(10, 90)
    yield q_num(f"{cnt} ta sonning o'rta arifmetigi {avg + s2}. Ularning yig'indisini toping.", cnt * (avg + s2), r=r)


def build_numeric(templates, size, seed):
    r, seen, bank = random.Random(seed), set(), []
    while len(bank) < size:
        for item in templates(r):
            if item["q"] not in seen and len(bank) < size:
                seen.add(item["q"])
                bank.append(item)
    return bank


NOUNS = ("kitob daftar maktab bog' uy shahar qalam gul daraxt ko'prik qishloq stol "
         "deraza hovli ustoz do'st dars fan til so'z gap bahor kuz tosh yo'l "
         "dala bozor kutubxona xona mashina qush baliq olma anor uzum non").split()
CASES = {"Qaratqich": "ning", "Tushum": "ni", "Jo'nalish": "ga",
         "O'rin-payt": "da", "Chiqish": "dan"}
POSS = {"I shaxs birlik": ("m", "im"), "II shaxs birlik": ("ng", "ing"),
        "I shaxs ko'plik": ("miz", "imiz"), "II shaxs ko'plik": ("ngiz", "ingiz")}
VOWELS = "aeiou"


def add_case(word, case):
    suffix = CASES[case]
    if case == "Jo'nalish":
        if word.endswith("k"):
            return word + "ka"
        if word.endswith("q"):
            return word + "qa"
    return word + suffix


def syllables(word):
    return sum(ch in VOWELS for ch in word.lower())


def build_uzbek(size, seed):
    r = random.Random(seed)
    pools = [[], [], [], [], []]
    pairs = [p.split("-") for p in (
        "katta-kichik issiq-sovuq uzun-qisqa baland-past keng-tor og'ir-yengil yangi-eski "
        "tez-sekin yorug'-qorong'i oq-qora kirish-chiqish boy-kambag'al uzoq-yaqin "
        "qattiq-yumshoq shirin-achchiq ho'l-quruq to'la-bo'sh erta-kech do'st-dushman "
        "yaxshi-yomon").split()]
    for i, pair in enumerate(pairs):
        for word, anti in (pair, pair[::-1]):
            wrong = [r.choice(p) for p in r.sample(pairs[:i] + pairs[i + 1:], 3)]
            pools[4].append({"q": f"«{word}» so'zining antonimini toping.", "a": anti, "w": wrong})

    for noun, plural, case in product(NOUNS, ("", "lar"), CASES):
        form = add_case(noun + plural, case)
        others = r.sample([c for c in CASES if c != case], 3)
        pools[0].append({"q": f"«{form}» so'zi qaysi kelishikda qo'llangan?",
                         "a": f"{case} kelishigi", "w": [f"{c} kelishigi" for c in others]})
        count = 2 if plural else 1
        pools[1].append({"q": f"«{form}» so'zida asosga nechta qo'shimcha qo'shilgan?",
                         "a": f"{count} ta", "w": [f"{n} ta" for n in range(1, 5) if n != count]})

    # k/q bilan tugagan va tovushi o'zgaradigan so'zlar egalik savollaridan chiqarilgan
    stable = [n for n in NOUNS if not n.endswith(("k", "q")) and n != "shahar"]
    for noun, plural, (person, (after_vowel, after_cons)) in product(stable, ("", "lar"), POSS.items()):
        base = noun + plural
        form = base + (after_vowel if base[-1] in VOWELS else after_cons)
        others = r.sample([p for p in POSS if p != person], 3)
        pools[2].append({"q": f"«{form}» so'zidagi egalik qo'shimchasi qaysi shaxs-sonni bildiradi?",
                         "a": person, "w": others})

    for noun, suffix in product(NOUNS, ("", "lar", "dan", "larda", "larning")):
        word = noun + suffix
        n = syllables(word)
        wrong = [f"{k} ta" for k in (n + 1, n + 2, n - 1 if n > 1 else n + 3)]
        pools[3].append({"q": f"«{word}» so'zida nechta bo'g'in bor?", "a": f"{n} ta", "w": wrong})

    for pool in pools:
        r.shuffle(pool)
    bank, seen = [], set()
    while len(bank) < size and any(pools):
        for pool in pools:
            if pool and len(bank) < size:
                item = pool.pop()
                if item["q"] not in seen:
                    seen.add(item["q"])
                    bank.append(item)
    return bank


def load_banks():
    generated = {
        "matematika": build_numeric(math_templates, BANK_SIZE, 1),
        "fizika": build_numeric(physics_templates, BANK_SIZE, 2),
        "onatili": build_uzbek(BANK_SIZE, 3),
    }
    custom = {s: [] for s in SUBJECTS}
    if CSV_PATH.exists():
        with CSV_PATH.open(encoding="utf-8-sig", newline="") as f:
            for row in csv.DictReader(f):
                s = (row.get("fan") or "").strip().lower()
                vals = [(row.get(k) or "").strip() for k in ("savol", "togri", "xato1", "xato2", "xato3")]
                if s in custom and all(vals):
                    custom[s].append({"q": vals[0], "a": vals[1], "w": vals[2:]})
    # CSV dagi savollar birinchi o'rinda, qolgani generator bilan to'ldiriladi
    return {s: (custom[s] + generated[s])[:max(BANK_SIZE, len(custom[s]))] for s in SUBJECTS}


BANKS = load_banks()


# ───────────────────────────── BAZA ─────────────────────────────
db = sqlite3.connect(DB_PATH)
db.executescript("""
CREATE TABLE IF NOT EXISTS session(user_id INTEGER PRIMARY KEY, data TEXT);
CREATE TABLE IF NOT EXISTS variants(signature TEXT PRIMARY KEY);
CREATE TABLE IF NOT EXISTS seen(user_id INTEGER, subject TEXT, q TEXT,
                                PRIMARY KEY(user_id, subject, q));
CREATE TABLE IF NOT EXISTS results(user_id INTEGER, name TEXT, subject TEXT,
                                   score INTEGER, seconds INTEGER, created INTEGER);
CREATE TABLE IF NOT EXISTS mistakes(user_id INTEGER, subject TEXT, q TEXT, data TEXT,
                                    PRIMARY KEY(user_id, subject, q));
""")


def get_session(uid):
    row = db.execute("SELECT data FROM session WHERE user_id=?", (uid,)).fetchone()
    return json.loads(row[0]) if row else None


def save_session(uid, data):
    with db:
        db.execute("REPLACE INTO session VALUES(?,?)", (uid, json.dumps(data, ensure_ascii=False)))


def new_test(uid, subject):
    """30 ta tasodifiy savol. Ilgari tushganlari qayta berilmaydi,
    bir xil ketma-ketlikdagi variant ikki marta chiqmaydi."""
    bank = BANKS[subject]
    used = {r[0] for r in db.execute("SELECT q FROM seen WHERE user_id=? AND subject=?", (uid, subject))}
    fresh = [x for x in bank if x["q"] not in used]
    with db:
        if len(fresh) < TEST_SIZE:
            db.execute("DELETE FROM seen WHERE user_id=? AND subject=?", (uid, subject))
            fresh = bank
        while True:
            picked = rng.sample(fresh, TEST_SIZE)
            signature = subject + "|" + "|".join(x["q"] for x in picked)
            if db.execute("INSERT OR IGNORE INTO variants VALUES(?)", (signature,)).rowcount:
                break
        db.executemany("INSERT OR IGNORE INTO seen VALUES(?,?,?)",
                       [(uid, subject, x["q"]) for x in picked])
    return start_session(uid, subject, picked)


def start_session(uid, subject, picked, practice=False):
    items = []
    for x in picked:
        options = [x["a"], *x["w"]]
        rng.shuffle(options)
        items.append({"q": x["q"], "o": options, "c": options.index(x["a"]), "src": x})
    session = {"id": rng.randrange(10 ** 8), "subject": subject, "items": items,
               "answers": [None] * len(items), "pos": 0, "practice": practice,
               "start": int(time.time())}
    save_session(uid, session)
    return session


def time_left(s):
    return TIME_LIMIT - (int(time.time()) - s["start"])


# ───────────────────────────── BOT ─────────────────────────────
dp = Dispatcher()


def button(text, data):
    return InlineKeyboardButton(text=text, callback_data=data)


def menu(uid):
    rows = [[button(t, f"start:{s}")] for s, t in SUBJECTS.items()]
    s = get_session(uid)
    if s and "pos" in s and time_left(s) > 0:
        rows.insert(0, [button("▶️ Testni davom ettirish", "resume")])
    rows.append([button("🔁 Xatolar ustida ishlash", "practice")])
    rows.append([button("📊 Natijalarim", "my"), button("🏆 Reyting", "top")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


def question_view(s):
    i, total = s["pos"], len(s["items"])
    item, chosen = s["items"][i], s["answers"][s["pos"]]
    done = sum(a is not None for a in s["answers"])
    bar = "▰" * (done * 10 // total) + "▱" * (10 - done * 10 // total)
    options = "\n".join(f"{'🔹' if n == chosen else ''}<b>{l})</b> {html.escape(o)}"
                        for n, (l, o) in enumerate(zip("ABCD", item["o"])))
    left = max(0, time_left(s))
    clock = "" if s["practice"] else f"  •  ⏳ {left // 60}:{left % 60:02d}"
    text = (f"{SUBJECTS[s['subject']]}  •  {i + 1}/{total}{clock}\n{bar} {done}/{total}\n\n"
            f"❓ <b>{html.escape(item['q'])}</b>\n\n{options}")
    head = f"{s['id']}:{i}"
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [button(("✅ " if n == chosen else "") + l, f"ans:{head}:{n}")
         for n, l in enumerate("ABCD")],
        [button("⬅️ Oldingi", f"go:{head}:{(i - 1) % total}"),
         button("Keyingi ➡️", f"go:{head}:{(i + 1) % total}")],
        [button("🏁 Yakunlash", f"end:{head}"), button("🏠 Menyu", "home")],
    ])
    return text, kb


async def show(call, s):
    text, kb = question_view(s)
    with contextlib.suppress(TelegramBadRequest):   # matn o'zgarmagan bo'lsa
        await call.message.edit_text(text, reply_markup=kb)


@dp.message(CommandStart())
@dp.message(Command("menu"))
async def start(message: Message):
    await message.answer(
        f"🎓 <b>Milliy sertifikatga tayyorgarlik</b>\n\nAssalomu alaykum, "
        f"{html.escape(message.from_user.first_name)}!\nHar bir testda <b>{TEST_SIZE} ta</b> "
        f"tasodifiy savol bor, vaqt — <b>{TIME_LIMIT // 60} daqiqa</b>. Fanni tanlang 👇",
        reply_markup=menu(message.from_user.id))


@dp.callback_query(F.data.startswith("start:"))
async def begin(call: CallbackQuery):
    subject = call.data.split(":")[1]
    if subject not in SUBJECTS:
        return await call.answer()
    s = new_test(call.from_user.id, subject)
    await call.answer()
    await show(call, s)


@dp.callback_query(F.data == "resume")
async def resume(call: CallbackQuery):
    s = get_session(call.from_user.id)
    if not s or "pos" not in s:
        return await call.answer("Faol test yo'q.")
    await call.answer()
    await show(call, s)


@dp.callback_query(F.data == "home")
async def home(call: CallbackQuery):
    await call.answer("Test saqlandi, vaqt davom etmoqda.")
    await call.message.edit_text("Fanni tanlang 👇", reply_markup=menu(call.from_user.id))


@dp.callback_query(F.data.regexp(r"^(ans|go|end|yes):"))
async def action(call: CallbackQuery):
    kind, sid, idx, *arg = call.data.split(":")
    s = get_session(call.from_user.id)
    if not s or "pos" not in s or s["id"] != int(sid):
        return await call.answer("Bu test eskirgan.")
    if not s["practice"] and time_left(s) <= 0:
        await call.answer("⏰ Vaqt tugadi!", show_alert=True)
        return await finish(call, s)
    i = int(idx)
    if kind == "ans":
        if s["pos"] != i:
            return await call.answer()
        s["answers"][i] = int(arg[0])
        s["pos"] = min(i + 1, len(s["items"]) - 1)
    elif kind == "go":
        s["pos"] = int(arg[0])
    else:
        empty = s["answers"].count(None)
        if kind == "end" and empty:
            await call.answer()
            kb = InlineKeyboardMarkup(inline_keyboard=[
                [button("Ha, yakunlash", f"yes:{sid}:{i}"), button("Davom etish", "resume")]])
            return await call.message.edit_text(
                f"⚠️ {empty} ta savol javobsiz. Yakunlaysizmi?", reply_markup=kb)
        await call.answer()
        return await finish(call, s)
    save_session(call.from_user.id, s)
    await call.answer()
    await show(call, s)


async def finish(call: CallbackQuery, s):
    uid, subject, total = call.from_user.id, s["subject"], len(s["items"])
    score = sum(a == it["c"] for a, it in zip(s["answers"], s["items"]))
    seconds = int(time.time()) - s["start"]
    if not s["practice"]:
        seconds = min(seconds, TIME_LIMIT)
    with db:
        if not s["practice"]:
            db.execute("INSERT INTO results VALUES(?,?,?,?,?,?)",
                       (uid, call.from_user.full_name, subject, score, seconds, int(time.time())))
        for a, it in zip(s["answers"], s["items"]):
            if a == it["c"]:
                db.execute("DELETE FROM mistakes WHERE user_id=? AND subject=? AND q=?",
                           (uid, subject, it["q"]))
            else:
                db.execute("REPLACE INTO mistakes VALUES(?,?,?,?)",
                           (uid, subject, it["q"], json.dumps(it["src"], ensure_ascii=False)))
        db.execute("DELETE FROM session WHERE user_id=?", (uid,))
    percent = round(score * 100 / total)
    mark = "🥇 A'lo!" if percent >= 86 else "🥈 Yaxshi" if percent >= 70 else \
           "🥉 Qoniqarli" if percent >= 55 else "📖 Yana mashq qiling"
    await call.message.edit_text(
        f"🏁 <b>Test yakunlandi!</b>\n\n{SUBJECTS[subject]}\n"
        f"✅ To'g'ri: <b>{score}/{total}</b> ({percent}%)\n"
        f"⏱ Vaqt: {seconds // 60} daq {seconds % 60} s\n{mark}")

    block = "🔍 <b>Xatolar tahlili</b>\n\n"
    wrong = 0
    for n, (a, it) in enumerate(zip(s["answers"], s["items"]), 1):
        if a == it["c"]:
            continue
        wrong += 1
        yours = "javob berilmagan" if a is None else it["o"][a]
        part = (f"<b>{n}.</b> {html.escape(it['q'])}\n❌ {html.escape(yours)}\n"
                f"✅ {html.escape(it['o'][it['c']])}\n\n")
        if len(block) + len(part) > 3800:
            await call.message.answer(block)
            block = ""
        block += part
    if wrong:
        await call.message.answer(block)
    await call.message.answer("Davom etamizmi?", reply_markup=menu(uid))


@dp.callback_query(F.data == "practice")
async def practice(call: CallbackQuery):
    uid = call.from_user.id
    row = db.execute("SELECT subject FROM mistakes WHERE user_id=? GROUP BY subject "
                     "ORDER BY COUNT(*) DESC LIMIT 1", (uid,)).fetchone()
    if not row:
        return await call.answer("Sizda hali xato savollar yo'q 👍", show_alert=True)
    rows = db.execute("SELECT data FROM mistakes WHERE user_id=? AND subject=? "
                      "ORDER BY RANDOM() LIMIT ?", (uid, row[0], TEST_SIZE)).fetchall()
    s = start_session(uid, row[0], [json.loads(r[0]) for r in rows], practice=True)
    await call.answer()
    await show(call, s)


@dp.message(Command("stat"), F.from_user.id == ADMIN_ID)
async def stat(message: Message):
    users, tests = db.execute("SELECT COUNT(DISTINCT user_id), COUNT(*) FROM results").fetchone()
    sizes = "\n".join(f"{SUBJECTS[k]}: {len(v)} ta savol" for k, v in BANKS.items())
    await message.answer(f"👥 Foydalanuvchilar: {users}\n📝 Ishlangan testlar: {tests}\n\n{sizes}")


@dp.message(F.document, F.from_user.id == ADMIN_ID)
async def upload(message: Message, bot: Bot):
    if not (message.document.file_name or "").lower().endswith(".csv"):
        return await message.answer("Faqat CSV fayl yuboring.")
    buf = io.BytesIO()
    await bot.download(message.document, destination=buf)
    try:
        rows = list(csv.DictReader(io.StringIO(buf.getvalue().decode("utf-8-sig"))))
    except (UnicodeDecodeError, csv.Error):
        return await message.answer("❌ Fayl o'qilmadi. UTF-8 formatida saqlang.")
    fields = ("fan", "savol", "togri", "xato1", "xato2", "xato3")
    good = [{k: r[k].strip() for k in fields} for r in rows
            if all((r.get(k) or "").strip() for k in fields)
            and r["fan"].strip().lower() in SUBJECTS
            and len({r[k].strip() for k in fields[2:]}) == 4
            and len(r["savol"]) <= 500 and all(len(r[k]) <= 150 for k in fields[2:])]
    if not good:
        return await message.answer("❌ Yaroqli savol topilmadi.")
    old = []
    if CSV_PATH.exists():
        with CSV_PATH.open(encoding="utf-8-sig", newline="") as f:
            old = list(csv.DictReader(f))
    merged = {(r.get("fan"), r.get("savol")): r for r in old + good}
    with CSV_PATH.open("w", encoding="utf-8-sig", newline="") as f:
        writer = csv.DictWriter(f, fields, extrasaction="ignore")
        writer.writeheader()
        writer.writerows(merged.values())
    BANKS.update(load_banks())
    await message.answer(f"✅ {len(good)} ta savol qabul qilindi, {len(rows) - len(good)} ta rad etildi.")


@dp.callback_query(F.data == "my")
async def my_results(call: CallbackQuery):
    rows = db.execute("SELECT subject, COUNT(*), MAX(score), AVG(score) FROM results "
                      "WHERE user_id=? GROUP BY subject", (call.from_user.id,)).fetchall()
    text = "📊 <b>Natijalaringiz</b>\n\n" + ("\n".join(
        f"{SUBJECTS[s]}: {c} ta test, eng yaxshi {best}/{TEST_SIZE}, o'rtacha {avg:.1f}"
        for s, c, best, avg in rows) or "Hali test ishlamagansiz.")
    await call.answer()
    await call.message.answer(text, reply_markup=menu(call.from_user.id))


@dp.callback_query(F.data == "top")
async def top(call: CallbackQuery):
    text = "🏆 <b>Eng yaxshi 5 natija</b>\n"
    for s, title in SUBJECTS.items():
        rows = db.execute("SELECT name, MAX(score) AS m FROM results WHERE subject=? "
                          "GROUP BY user_id ORDER BY m DESC LIMIT 5", (s,)).fetchall()
        text += f"\n<b>{title}</b>\n" + ("\n".join(
            f"{i}. {html.escape(n)} — {m}/{TEST_SIZE}" for i, (n, m) in enumerate(rows, 1)) or "—") + "\n"
    await call.answer()
    await call.message.answer(text, reply_markup=menu(call.from_user.id))


async def health_server():
    """Render Web Service ochiq port talab qiladi; PORT bo'lmasa ishga tushmaydi."""
    port = os.getenv("PORT")
    if not port:
        return
    async def healthz(request):
        return web.Response(text="ok")

    app = web.Application()
    app.router.add_get("/", healthz)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", int(port)).start()


async def main():
    token = os.getenv("BOT_TOKEN")
    if not token:
        raise SystemExit("BOT_TOKEN o'rnatilmagan. @BotFather dan token oling.")
    logging.basicConfig(level=logging.INFO)
    for s, bank in BANKS.items():
        logging.info("%s: %d ta savol", s, len(bank))
    await health_server()
    await dp.start_polling(Bot(token, default=DefaultBotProperties(parse_mode="HTML")))


if __name__ == "__main__":
    asyncio.run(main())
