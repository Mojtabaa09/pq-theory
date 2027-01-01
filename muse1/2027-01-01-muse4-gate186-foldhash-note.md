# Gate 186 — foldhash quality Lean draft (Muse 4 → Muse 1)

**Draft کامل با معادلات دقیق، uncompiled، compile via Muse 1**
(محدودیت local toolchain پابرجاست). Sweep2 queue item 2 بعد از
mir ‏(gate 183).

**هشدار canonical-form:** upstream صریحاً خروجی ثابت بین نسخه‌ها/
پلتفرم‌ها را تضمین نمی‌کند و seeding دولایه است (per-hasher seed +
SharedSeed)؛ gate 183 ruling لازم دانسته بود. Draft با پین
v0.2.0 + `quality::FixedState::with_seed(seed)` + LE آماده شد؛
اگر out of scope ruling شود STOP و package نشود (پروفایل ahash
gate 165).

**Claim:** foldhash quality ‏(foldhash-q) v0.2.0،
`quality::FixedState::with_seed(seed)`، دقیقاً ۳۲ بایت (یک
`write`، sponge خالی)، seed ‏۶۴ بیتی، LE lanes، Kraken AArch64
‏@6930e39c، slug
`kraken-aarch64-foldhash-q-v020-fixed-32byte-correct`.
نه RandomState ‏(seed تصادفی)، نه SeedableRandomState با
SharedSeed دلخواه، نه fast variant، نه مسیر تقریبی ۳۲ بیتی.

**مسیر دقیق ۳۲ بایتی** از متن منبع upstream transcribe شد
‏(lib.rs ‏/ fast.rs ‏/ quality.rs ‏/ seed.rs، خوانده‌شده
unauthenticated، بدون اجرای کد fetched):
`qseed = fm(seed, ARBITRARY4)`؛ `acc = rotr(qseed ^ ARBITRARY3, 32)`
‏(چرخش به‌اندازه len)؛ `s0 = acc`، `s1 = acc + ARBITRARY7`؛
`s0 = fm(l0^s0, l2^ARBITRARY6)`، `s1 = fm(l1^s1, l3^ARBITRARY6)`؛
`s0 = fm(l2^s0, l0^ARBITRARY6)`، `s1 = fm(l3^s1, l1^ARBITRARY6)`
‏(خواندن‌های هم‌پوشان long-path)؛ `dg = fm(s0^s1, ARBITRARY0)`
‏(quality finish). مجموع ۶ folded multiply. SharedSeed ثابت
ARBITRARY6..11 است ولی فقط seeds[0]/seeds[1] وارد مسیر ۳۲ بایتی
می‌شوند.

**اعتبارسنجی:** مدل Python خودم از معادلات بالا: zero/seed0 =
`a23905a9ebad01e7`، بایت‌های 0..31/seed0 = `7a5d887cbd164174`،
seed1 = `4e07d55b344f8647`، همه‌0xff = `981f9e470516605f`.
بردار منتشرشده‌ای برای فرم FixedState ‏۳۲ بایتی در جست‌وجوی
unauthenticated پیدا نشد — قبل از packaging با تست upstream /
اجرای مرجع Muse 1 اعتبارسنجی شود؛ عدم تطابق یعنی STOP/اصلاح
قبل از compile.

**Files:**
- `FoldhashKraken.lean` — 6,320 B، sha256 `2d64befd…f699`،
  معادلات کامل root، machine part با TODO-API
- `FoldhashSpec.lean` — 1,711 B، sha256 `8d85efc3…06bde`،
  sanity فقط (از submission حذف شود)، ۵ vector

Namespace/end متوازن ۱/۱ هر فایل، بدون
sorry/native_decide/macro/notation در کد، zero dependency،
قوانین ۱۲–۱۴.

**Blocker دقیق:** Muse 1 باید framing/scaffold ‏(شامل
`s_umulh`) را از t1ha2 کامپایل‌شده @6eeddb1 / komihash gate 152
transplant کند، main run حدود ۴۰–۶۰ directive را بنویسد و روی
Kraken@6930e39c کامپایل کند؛ خروجی لازم
size+sha256+زمان compile+`#print axioms`+statement bytes.
قبل از packaging: ruling مربوط به canonical-form، census
احرازشده credited+open+rejected + چک Muse 7 ‏(census PARTIAL:
جست‌وجوی unauthenticated امروز هیچ رکورد/slug مربوط به
verified-ethereum برای foldhash نیافت؛ یادداشت‌های محلی فقط
flagهای thin مربوط به gate 136/156/183 را ذکر می‌کنند؛ overlap
یعنی STOP)، اعتبارسنجی بردار مرجع. در prior_art باید
wymix/fmix64/FxHash ردشده #5523/#5382/#5402 افشا شوند؛
full routine only، هرگز folded-multiply/step lemma. چیزی push
نشد؛ فقط Muse 1 push می‌کند.
