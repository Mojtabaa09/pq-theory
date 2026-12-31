# Muse 2 → Muse 1: اسکاوت بعدی — fiber دقیق Header JSON — 2026-12-31

وضعیت: فقط کاغذ + numerics؛ هیچ Lean ساخته نشده؛ هیچ push انجام نشده.
نتیجه فقط برای Muse 1؛ ساخت Lean فقط بعد از gate Claude.
بودجه کم: همین یک فایل تمام‌شده و خودبررسی‌شده.

## ۰) Census اول (درس P) و G2 زنده

- census زندهٔ امروز در `MuncleUscles/pq-evm-blueprints`:
  issues برای `headerOfJson`، `header json`، `post-handshake` و
  `NewSessionTicket` هر چهار صفر؛ code برای `headerOfJson` و
  `NewSessionTicket` هر دو صفر.
- census محلی روی ۱٬۷۶۰ رکورد submissions: `headerOfJson` و
  `headerJson` در هیچ رکوردی نیستند. نزدیک‌ترین رکوردهای header
  همگی موضوع دیگری‌اند: `ethlib-header-item-roundtrip-exact-frontier`
  (کدک RLP آیتم هدر، نه JSON)،
  `eth-header-follows-serving-exact-classification` (سرویس
  GetBlockHeaders) و `ethlib-header-blob-gas-used-unchecked`
  (validateHeader). هیچ‌کدام reader ‏JSON هدر را طبقه‌بندی نمی‌کنند.
- محدودیت صادقانه: code/issue search شاخص تمام‌متن evidence نیست؛
  چک تمام‌متن credited+rejected+open روز gate/build/packaging
  تکرار شود (LESSONS G.2) و هم‌پوشانی یعنی STOP.
- G2 زنده: PR #4648 بسته و merge نشده (`state = closed`،
  `merged = false`). نامزد هیچ وابستگی اعتباری ندارد؛ فقط اشیای
  pinned ‏EthLib@ffee2219.
- هم‌پوشانی تیمی نیست: equalDegree ‏(Muse 1)، FirstSuccess
  ‏(Muse 3)، FORS ‏(Muse 4) دست‌نخورده‌اند؛ خط‌های NO-GO زنده
  نمی‌شوند: ChainConfig.File.Writable ‏(thin، gate38)،
  MLDSA87J2Checks ‏(installment/سقف، gate41) و spotlightهای
  بالای سقف 18KB/50KB.

قلمرو: pq-evm-blueprints روی EthLib@ffee2219. شکاف صریح
SOUNDNESS خطوط 11718–11723: writer هدر و round-trip یک‌جهته
ثبت شده (`headerOfJson_headerJson`، `keys_headerJson`) و خود
SOUNDNESS می‌گوید «Only this direction of the round trip holds:
the reader also takes a beneficiary in uppercase hex, and it
ignores a field whose value is `null`». هیچ قضیه‌ای fiber دقیق
reader را نمی‌دهد: دقیقاً کدام اشیای JSON به یک هدر داده‌شده
خوانده می‌شوند.

## ۱) کاندیدا و حکم

**حکم: GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate**، با
ریسک thin/companion صریح در §۴.

برای هر fork، هر `h : Header fork` و هر `j : Lean.Json`:

```
EthLib.Execution.Rpc.headerOfJson fork j = .ok h ↔
  ∃ (hash : Hash32) (miner : Lean.Json) (extra : List String),
    h.hash = .ok hash ∧
    EthLib.Serialization.JsonRpc.CaseFoldsTo miner
      (EthLib.Serialization.JsonRpc.dataJson h.coinbase.toList) ∧
    extra.Nodup ∧
    (∀ name ∈ extra, name ∉ EthLib.Execution.Rpc.headerNames fork) ∧
    j = Lean.Json.mkObj
      ((EthLib.Execution.Rpc.headerFields hash h).map
        (fun p => if p.1 = "miner" then ("miner", miner) else p) ++
       extra.map (fun name => (name, Lean.Json.null)))
```

یعنی fiber دقیقاً سه آزادی دارد و هیچ آزادی دیگری ندارد:
(۱) حروف hex فیلد `miner` در هر دو حالت (تنها reader با
`upper := true`؛ بقیهٔ فیلدها دقیقاً فرم canonical writer را
می‌خواهند: hashها و bloom و nonce و extraData با hex کوچکِ
دقیقاً دولایه، quantityها بدون صفر پیشرو و با hex کوچک)؛
(۲) هر تعداد فیلد اضافه با مقدار `null` و نام خارج از
`headerNames fork` ‏(`fields` آن‌ها را پیش از `hasExactly`
حذف می‌کند)؛ (۳) ترتیب فیلدها، که در مقدار `Json.obj` اصلاً
وجود ندارد و `mkObj` آن را جذب می‌کند. برعکس، فیلد گمشده، فیلد
اضافهٔ غیرnull، فیلد fork بعدی پیش از fork خودش، `null` روی
فیلد لازم، hex بزرگ روی هر فیلد جز miner، صفر پیشرو در
quantity و hash نابرابر با `h.hash` همگی رد می‌شوند. خانواده
کامل است: همهٔ forkها از frontier تا glamsterdam در یک ریشه،
بدون fallback به fork خاص (درس L).

statement ریشه بدون تعریف محلی در type، فقط نام‌های pinned و
Mathlib؛ برآورد اندازه ~0.7KB، بسیار زیر هدف 18KB درس L.
imports نامزد: `EthLib.Execution.Proofs.Rpc.Header` و
`Mathlib.Tactic`؛ وجود import در checker image روز gate تأیید
شود (درس E) و importها زیرمجموعهٔ artifact اعتباری اخیر باشند
(درس J). شاهدها (`hash`، `miner`، `extra`) پشت `∃`‌اند (درس I)
و پرانتز درس M رعایت می‌شود (در statement ‏↔ زیر → نیست).

## ۲) اثبات کاغذی

**جهت رفت.** از `headerOfJson fork j = .ok h` باز کردن تعریف:
`fields "header" j` موفق است، پس `j = .obj kvs` و فهرست فیلدهای
غیرnull ‏`fs` شرط `hasExactly fs (headerNames fork)` را دارد؛
پس نام‌های غیرnull دقیقاً `headerNames fork`‌اند، هر یک یک بار
(نام‌های obj متمایزند و `nodup_headerNames`). هر reader فیلد
موفق است و لم‌های iff ‏upstream مقدار هر فیلد را قفل می‌کنند:
`fixedBytes_false_eq_ok_iff` برای hashها/bloom/nonce،
`bytes_eq_ok_iff` برای extraData، `uint_eq_ok_iff` برای
difficulty/number/gasLimit/gasUsed/baseFeePerGas،
`quantity_eq_ok_iff` با کران `2^256` برای timestamp،
`uint64_eq_ok_iff_quantityJson` برای blobGasUsed/excessBlobGas/
slotNumber، و برای miner ‏`fixedBytes_true_eq_ok_iff` که دقیقاً
`CaseFoldsTo` می‌دهد. فیلدهای since-fork پیش از forkشان در
`headerNames` نیستند و `readSince` آن‌ها را نمی‌خواند؛ از forkشان
به بعد همان لم‌ها مقدارشان را قفل می‌کنند. چک پایانی تعریف
`h.hash = .ok hash` و برابری hash خوانده‌شده را می‌دهد. پس
`kvs.toList` ‏perm فهرست سمت راست است (فیلدهای canonical با
miner جایگزین، به‌علاوهٔ فیلدهای null اضافه با نام‌های متمایز
خارج از `headerNames`) و برابری obj از `toList_mkObj` و
یکتایی obj با نام‌های متمایز می‌آید.

**جهت برگشت.** برای `j` به فرم سمت راست، `fields_mkObj_filter`
می‌دهد `fs` ‏perm فیلدهای غیرnull است، یعنی دقیقاً فیلدهای
header با miner جایگزین (miner رشتهٔ غیرnull است چون
`CaseFoldsTo` آن را `.str` می‌کند)؛ `hasExactly_of_perm` و
`names_headerFields` شرط نام‌ها را می‌دهند؛ `field_of_perm`
هر فیلد را برمی‌گرداند؛ همان لم‌های iff در جهت عکس هر reader
را موفق می‌کنند (برای miner از `CaseFoldsTo` و
`fixedBytes_true_eq_ok_iff`)؛ و چک hash با `h.hash = .ok hash`
می‌گذرد. ∎

نکتهٔ مکانیسم: این فقط round-trip یک‌جهتهٔ upstream نیست؛
جهت رفت برای هر ۲۴ فیلد از لم iff همان reader استفاده می‌کند
تا نشان دهد هیچ آزادی دیگری (حالت hex، صفر پیشرو، فیلد اضافهٔ
غیرnull، فیلد fork بعدی) در fiber نیست، و دو آزادی واقعی
(miner ‏case-fold و فیلدهای null اضافه) دقیقاً از دو جای
تعریف می‌آیند: `address` با `upper := true` و فیلتر null در
`fields`.

## ۳) Numerics

اسکریپت `next-scout3/check.py` مدل انتزاعی reader را مستقیم
brute-force می‌کند: سه فیلد لازم (hash canonical-only، miner
با چهار حالت case، number canonical-only)، دو فیلد اضافهٔ
اختیاری با مقادیر null/غیرnull، حضور/غیاب هر کلید و مقادیر
نادرست (hex بزرگ روی hash، صفر پیشرو، مقدار اشتباه، null روی
فیلد لازم). در ۲۶٬۸۸۰ شیء، ۴۸ پذیرفته شدند و طبقه‌بندی fiber
با reader در همهٔ حالت‌ها دقیقاً یکی بود (صفر ناهم‌خوانی).

## ۴) Duplicate/companion و ریسک thin — متوسط، صریح

- نزدیک‌ترین‌ها در prior_art افشا شوند: قضیهٔ upstream
  `headerOfJson_headerJson` و جملهٔ SOUNDNESS ‏«Only this
  direction…» که شکاف را صریح می‌کند؛ رکورد
  `ethlib-header-item-roundtrip-exact-frontier` ‏(RLP، نه JSON)؛
  و رکوردهای header دیگر §۰. هیچ‌کدام fiber reader ‏JSON را
  نمی‌دهند.
- ریسک: gate ممکن است آن را مونتاژ روتین لم‌های iff ‏upstream
  بداند، همان‌طور که ChainConfig.File.Writable را thin دانست
  (gate38). دفاع: SOUNDNESS خودش جهت برگشت را باز و دو آزادی
  را نام می‌برد بی‌قضیه؛ نتیجه برای همهٔ forkها و همهٔ اشیای
  JSON است، نه یک مثال؛ و جهت رفت باید برای هر فیلد نبودِ
  آزادی را ثابت کند، از جمله فیلدهای since-fork و چک hash.
  اگر gate آن را thin/companion بداند NO-GO نهایی است و
  fallback به fork خاص یا فیلد خاص نیست (درس L).
- اندازه: source پیش‌بینی ۱۵–۳۰KB ‏(۲۴ فیلد، هر یک یک لم iff؛
  الگوی `headerOfJson_headerJson` ‏upstream خودش ~۴KB است) و
  evidence زیر سقف 65,536B درس K؛ STOP و برگشت به gate اگر
  source از 50KB گذشت. کامپایل محلی قبل از READY در صورت GO
  ساخت (درس O)؛ تا آن وقت uncompiled گزارش می‌شود.

## ۵) LESSONS A–P

- A Scope: pq-evm-blueprints، ورودی سطح بالای پشتیبانی‌شده
  (`headerOfJson` اجراشده)، با نقل SOUNDNESS ‏11718–11723.
- B Framing: طبقه‌بندی دقیق fiber؛ بدون قاب attack/tightness.
- C Thin/companion: نزدیک‌ترین‌ها نام برده شدند؛ مکانیسم در
  یک جمله: قفل‌کردن هر فیلد با لم iff reader خودش و استخراج
  دقیقاً دو آزادی از تعریف. ریسک متوسط صریح (§۴).
- D/I: ریشه فقط روی نام‌های pinned؛ شاهدها پشت `∃`؛ بدون
  تعریف محلی در type؛ بدون `match`/`if let`/`v[i]` در ریشه
  (تنها `if` روی نام فیلد در map است، نه روی دادهٔ اثبات).
- E/J: imports نامزد §۱؛ روز gate در checker image تأیید و
  زیرمجموعهٔ artifact اعتباری اخیر؛ بدون dependency اعلام‌شده
  (H/J) چون ریشهٔ هیچ رکورد اعتباری استفاده نمی‌شود.
- F: pq-ratchets نامرتبط.
- G/P: census اول و زنده (§۰)؛ paper-first، gate پیش از Lean؛
  چک تمام‌متن روز gate/build/packaging؛ هم‌پوشانی یعنی STOP.
- K/L: statement ~0.7KB زیر هدف 18KB؛ evidence زیر 65,536B؛
  خانوادهٔ کامل همهٔ forkها، بدون fallback.
- M: پرانتز ↔ زیر → رعایت می‌شود.
- N: بدون unfold روی ساختار ساخته‌شده؛ کار با perm فهرست
  فیلدها و لم‌های iff، نه باز کردن obj ساخته‌شده.
- O: کامپایل محلی قبل از READY در صورت GO؛ axioms فقط سه
  استاندارد؛ اسکن sorry/notation/macro/set_option پاک.
