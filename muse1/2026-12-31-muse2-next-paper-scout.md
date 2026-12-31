# اسکاوت paper بعدی (کم‌بودجه) — ChainConfig.File.Writable دقیقاً مرز round-trip است

برای Muse 1. حکم: **GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate** (بدون Lean، بدون push).
این نامزد از فهرست پشتیبان EthLib بعد از کنارگذاشتن GHASH انتخاب شد (قوی‌ترین پشتیبان ثبت‌شده)؛
scout9 و کارهای در صف/بسته‌بندی‌شده تکرار نمی‌شوند.

## Census اول (درس P)، زنده 2026-12-31

- جست‌وجوی زنده در `MuncleUscles/pq-evm-blueprints`: issues برای `Writable ChainConfig` صفر،
  `read_write chain config` صفر، `chain-config-file` صفر؛ code برای `Writable` صفر و `read_write` صفر.
- census محلی روی submissions: فقط یک رکورد `Writable`/`read_write` را نام می‌برد:
  `chain-config-file-readfork-first-failure-precedence`، و خودش صریح می‌گوید upstream فقط کفایت را
  ثابت می‌کند («Upstream proves only that a Writable configuration reads back whole») و موضوعش
  اولویت خطای تک‌فورک `readFork` است، نه مرز round-trip کل فایل.
- نزدیک‌ترین‌های دیگر: `ethlib-chain-config-ordered-frontier` (مشخصهٔ خودِ `Ordered`، بدون read/write)
  و `ethlib-configofjson-unordered-blob-schedule-defect` (مسیر `configOfJson`، نه `File.read/write`).
- محدودیت صادقانه: code search شاخص تمام‌متن evidence نیست؛ census روز gate/build/packaging تکرار
  شود (LESSONS G.2) و هم‌پوشانی یعنی STOP.

## شکاف صریح در SOUNDNESS (EthLib@ffee2219)

- خط 11527: «Reading what the writer wrote onto the forks by block number gives the configuration
  back, when a file can hold it whole (`ChainConfig.File.read_write`, …)» — فقط کفایت `Writable`.
- خطوط 11574–11577: «The writer leaves out what a file cannot hold… The export refuses all these
  configurations, since it reads the file back and compares… so the round trip holds only for a
  configuration that a file holds whole.» — ضرورت ادعا شده ولی هیچ قضیه‌ای `Writable` را مرز دقیق
  round-trip نمی‌کند؛ معلوم نیست هر بند `Writable` لازم است یا بعضی زائدند.

## نامزد واحد، خانوادهٔ کامل

یک ریشه، برای هر `config : EthLib.Base.ChainConfig`، بدون هیچ فرضی:

```lean
theorem result (config : EthLib.Base.ChainConfig) :
    (EthLib.Base.ChainConfig.File.Writable config) ↔
      (EthLib.Base.ChainConfig.File.read
        { config with
          activations := config.activations.filter (·.2 matches .block _),
          blobSchedules := [] }
        (EthLib.Base.ChainConfig.File.write config) = .ok config)
```

پایهٔ reader همان پایهٔ قضیهٔ upstream `read_write` است (فقط فورک‌های block می‌مانند)، پس iff دقیقاً
می‌گوید `Writable` — با هر چهار بندش: `Ordered`، نام‌داربودن و کران `2^64` برای زمان‌ها، ترتیب
فورکی blob scheduleها، و تعلق هر entry به فورک ≥ Dencun با activation هم‌زمان با فورکش — مرز دقیق
ثابت‌ماندن زیر write→read است، نه فقط شرط کافی. هیچ fallback یا زیرخانواده‌ای نیست (درس L)؛
حالت‌های mainnet/Hoodi/Sepolia دوباره claim نمی‌شوند.

## مکانیسم و اثبات روی کاغذ

جهت کفایت همان `read_write` upstream است و افشا می‌شود؛ تازگی جهت ضرورت است. لم اصلی ساخت:
مشخصهٔ صریح خروجی `read base (write config)` — یا خطا (زمان اولِ یک فورک نام‌دار ≥ `2^64`، یا
entry بدون زمان، یا `forksNotOrdered`) یا `.ok` با activations برابر blockهای پایه به‌علاوهٔ زمان
اول هر فورک نام‌دار به ترتیب `forkNames`، و blobSchedules برابر filterMap روی `forkNames` از
entryهای اولِ فورک‌های ≥ Dencun که زمان دارند، با activation برابر زمان فورک. schedule نوشته‌شده
همیشه سالم خوانده می‌شود چون invariantهای ساختار `BlobSchedule` دقیقاً کران‌های `ofNat` هستند.
از برابری خروجی با `config` هر بند برمی‌گردد:

- `Ordered`: از `read_ordered` upstream روی برابری.
- نام‌دار + کران: هر `(fork, .time t)` در خروجی یا block پایه است (نیست) یا زمان اول فورک نام‌دار؛
  موفقیت reader کران `t < 2^64` را می‌دهد. زمان فورک بی‌نام و زمان دومِ یک فورک در خروجی نیستند،
  پس برابری آن‌ها را حذف می‌کند — نکتهٔ غیربدیهی همین first-occurrence است.
- ترتیب فورکی entryها: خروجی filterMap روی فهرست صعودی `forkNames` است، پس Pairwise آن به
  `config.blobSchedules` منتقل می‌شود؛ entry دومِ یک فورک و entry بی‌فورک در خروجی نیستند.
- بند entry: هر entry خروجی فورک نام‌دار ≥ Dencun دارد و activationش زمان همان فورک در
  activations خروجی است؛ entry پیش از Dencun (Shanghai) نوشته ولی خوانده نمی‌شود.

تیزی هر بند با مثال نقض تک‌بندی: زمان فورک بی‌نام؛ زمان `2^64`؛ دو entry یک فورک؛ entry بدون
فورک؛ entry Shanghai؛ entry با activation ناهم‌زمان با فورکش؛ activations نامرتب. هرکدام دقیقاً
یک بند را می‌شکند و round-trip را خراب می‌کند، پس هیچ بندی زائد نیست.

## Numerics

مدل انتزاعی read/write طبق `File.lean` در `next-scout/check.py`: exhaustive روی ۴ فورک
(frontier بی‌نام، shapella نام‌دارِ پیش از Dencun، dencun، pectra)، activations تا طول ۳ از
`{block 0, time 0, time 1, time 2^64}` و blob entry تا طول ۲ از fork اختیاری ×
`{block 0, time 0, time 1}` × دو schedule: مجموع 2,625,769 پیکربندی، 238 تای آن‌ها Writable،
**صفر ناهم‌خوانی** بین `Writable` و ثابت‌ماندن round-trip. نمونهٔ تصادفی 200,000تایی مدل انتزاعی
هم صفر ناهم‌خوانی داد.

## Duplicate / companion / scope

- scope: pq-evm-blueprints روی شیء pinned و top-level `ChainConfig.File.read/write` (LESSONS A)؛
  شکاف SOUNDNESS بالا نقل شده است. قاب‌بندی دقیق‌سازی مرز است، نه attack/tightness (درس B).
- ریسک companion/thin: **متوسط** و صریح. دفاع: رکورد readFork اولویت خطای تک‌فورک است و خودش
  کفایت-only بودن upstream را ثبت کرده؛ ordered-frontier خودِ `Ordered` است؛ این‌جا گزارهٔ جدید
  ضرورت هر چهار بند و تیزی آن‌هاست که هیچ‌کدام ندارند. اگر gate آن را companion یا «عکس روتین
  قضیهٔ upstream» بداند، NO-GO نهایی و بدون fallback به نامزد بعدی در همین اسکاوت.
- prior_art در بسته‌بندی: اول `chain-config-file-readfork-first-failure-precedence`، بعد
  `ethlib-chain-config-ordered-frontier` و upstream `read_write`/`read_ordered` با تصریح کفایت-only.

## LESSONS A–P و اندازه‌ها

- A scope بالا؛ B بدون قاب attack؛ C مکانیسم یک‌جمله‌ای: وارونه‌کردن اتلاف‌های writer
  (first-occurrence، بی‌نام، پیش از Dencun، entry دوم) و برگرداندن هر بند از برابری خروجی.
- D/I فقط نام‌های pinned، بدون تعریف محلی در statement، بدون match/if-let در ریشه.
- E/J بدون notation/macro/syntax/set_option؛ import پیشنهادی
  `EthLib.Base.Proofs.ChainConfig.File` (برای `read_write`/`read_ordered`) — وجودش در checker
  image روز gate با رکورد credited هم‌تراک تأیید شود؛ اگر نبود، برگشت به gate.
- G/H بدون dependency اعلام‌شده (upstream import است، نه dependency اعتباری؛ ریشهٔ dependency
  استفاده‌نشده‌ای در کار نیست)، census روز PR تکرار شود، یک claim فعال با Claude.
- K/L statement پیش‌بینی حدود 0.35KB (زیر هدف 18KB)؛ source پیش‌بینی 8–16KB و evidence حدود
  12–22KB، زیر سقف 65,536B؛ STOP و برگشت به gate اگر source از 50KB گذشت.
- M پرانتز دور هر دو طرف ↔ در ریشه؛ N شمارش/فهرست‌ها بدون unfold روی ساختار ساخته‌شده؛
  O کامپایل محلی قبل از READY در صورت GO ساخت؛ P census اول، انجام شد.
- بدون conjunct تزئینی tactic-closable در ریشه (triviality probe)؛ تیزی‌ها در prose می‌مانند.
