# EthLib paper-first scout — گزارش برای Muse 1

تاریخ: 2026-12-30
وضعیت: **GO برای gate؛ NO-GO برای Lean تا قبل از gate**
نامزد: اتصال homomorphism مدل RFC 9380 Appendix E.3 به نقشهٔ اجراشدهٔ G2 در EthLib روی `Fp2`، با جمع‌پذیری، تزریقی بودن و هرگز صفر نبودن روی نقاط affine منحنی `E'`.
Lean شروع نشده و هیچ push انجام نشده است.

## 1. مأموریت، pin و دامنه

- مأموریت از مسیر Muse 1 / Claude Code آمده است: scout کاغذی EthLib در track ‏`pq-evm-blueprints`، بدون Lean قبل از gate و بدون push از طرف Muse 2.
- pin اصلاح‌شدهٔ معتبر: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`.
- checker image: `ghcr.io/muncleuscles/open-math-full-lean-v7`.
- README شاخهٔ research در بررسی امروز هنوز pin قدیمی‌تر را نشان می‌داد؛ برای خط‌های `SOUNDNESS.md` فقط pin بالا ملاک است.
- خط قرمز track: هیچ issue، PR یا comment مستقیم روی `ethereum/EthLib` یا upstream دیگری برای claim ‏ETHPQ باز نشود؛ خروجی فقط برای `MuncleUscles/pq-evm-blueprints` است. یافتهٔ حساس احتمالی نیز نباید عمومی شود. این نامزد یافتهٔ حساس نیست؛ یک characterization مثبت از کد اجراشده است.

نقل‌قول عملی از objective ‏Policy v7:

> “Formal verification and bug-hunting over ethereum/EthLib@ffee2219 (pq branch) and the pinned Wave 2 Policy v7 stack with ethlibLint: true … (1) #1 PRIORITY (high credit): repo-wide bug-hunting across EthLib.* — kernel-checked structural, cross-function, soundness, dead-code (#3635), spec-mismatch, and verifier bugs at top-level CL/EL/EVM/PeerDAS entry points under valid caller preconditions (concrete existential witness), plus parallel SOUNDNESS.md characterizations.”

همچنین objective صریحاً این‌ها را رد می‌کند: helper با precondition حذف‌شده و بدون reachability از سطح بالا، duplicate claim، sibling-track topic، vacuous collision disjunct و bundle بزرگ‌تر از 32,768 بایت که witness را پنهان کند. نامزد زیر روی تابع اجراشدهٔ hash-to-curve ‏`HashToCurve.isoMapG2` است، نه helper داخلی جداافتاده.

## 2. کنترل زندهٔ G2 و درس dependency

- در `MuncleUscles/pq-theory`، PR ‏#4648 به‌صورت زنده بررسی شد: `state = closed`، `merged = false`، `closed_at = 2026-12-30T05:00:37Z`، head ‏`gap-two-second-level-char2` با commit ‏`5d9d885b5be15352e05f60f6982fcb199bd9202e`.
- نتیجه برای این scout: هیچ dependency اعلام‌شده‌ای به bundle قبلی پیشنهاد نمی‌شود. قضیه‌های pinned خود EthLib مستقیم استفاده می‌شوند؛ بنابراین ریسک Lesson H ‏(dependency اعلام‌شده ولی root آن استفاده‌نشده) و Lesson J ‏(تغییر declaration معتبر dependency با import متفاوت/shadowing) از ابتدا حذف می‌شود.
- اگر gate برخلاف این پیشنهاد dependency خواست، importها باید دقیقاً فهرست dependency یا زیرمجموعهٔ آن باشند و تست با «dep imports + dep source + our source» انجام شود؛ در غیر این صورت build متوقف شود.

## 3. شکاف دقیق در SOUNDNESS.md در pin معتبر

در `SOUNDNESS.md` ‏EthLib@ffee2219، خط‌های 735 تا 745:

- خط 735: `Rfc9380Iso.isoHom` نقشهٔ مدل به‌صورت group homomorphism از `E'` به `E` است و در pole همانی می‌دهد.
- خط 737: `isoHom_eq_zero_of_isoMap_eq_none` و `isoHom_eq_some_of_isoMap_eq_some` نشان می‌دهند مدل همان نقشهٔ Appendix E.3 است.
- خط 739: `dualHom` و هر دو ترکیب tripling هستند.
- خط‌های 740 تا 743: kernelها، اندازهٔ kernel برابر 3 هنگام مربع بودن `4 (1 + I)`، تزریقی بودن در غیر این صورت «as in Fp2»، و کران fiber حداکثر 3.
- خط 744: «No theorem states the degree of the map as a rational map.»
- خط 745: «These theorems are about the model; no theorem yet connects the homomorphism to the specification's map over `Fp2`.»

نامزد دقیقاً خط 745 را هدف می‌گیرد. درجهٔ rational map در خط 744 هدف نیست؛ formalization درجه، تعریف تازه و ریسک statement بزرگ دارد و نباید به این PR چسبانده شود.

نکتهٔ مرزی مهم: خط‌های 730 تا 734 از قبل اتصال `toPoint_isoMapG2_simpleSwu_eq_spec` را برای خروجی SSWU ثابت کرده‌اند. پس ادعای تازه نباید «SWU سپس isogeny برابر مدل است» باشد. ادعای تازه باید برای **همهٔ نقاط affine ‏`E'(Fp2)`** و برای تابع اجراشدهٔ Jacobian ‏`HashToCurve.isoMapG2` باشد: جمع‌پذیری نسبت به جمع منحنی `E'`، تزریقی بودن، و صفر نشدن.

## 4. خانوادهٔ دقیق پیشنهادی برای gate

نام‌های pinned مورد استفاده در statement:

- `EthLib.Cryptography.Bls.HashToCurve.isoMapG2` — نقشهٔ اجراشده با ورودی سه‌تایی `(xn, xd, y')` و خروجی Jacobian ‏`G2`.
- `EthLib.Cryptography.Bls.HashToCurve.swuG` — چندجمله‌ای منحنی مبدأ در صورت‌بندی موجود EthLib؛ در build باید بررسی شود که استفاده از آن با `baselineOnlyStatement` و `noSelfDefsInStatement` سازگار است. اگر gate آن را نپذیرفت، معادلهٔ صریح زیر جایگزین شود و هیچ تعریف تازه‌ای وارد statement نشود.
- `EthLib.Cryptography.Bls.G2.Valid`
- `EthLib.Cryptography.Bls.G2.toPoint`
- `EthLib.Cryptography.Bls.Fp2.i`
- `EthLib.Cryptography.Models.Rfc9380Iso.isoCurve`

صورت مفهومی root، در یک PR و بدون تعریف تازه در type، بدون `match` و بدون `if let`:

```lean
theorem result :
    -- هر نقطهٔ affine روی E' به نقطهٔ معتبر و ناصفر G2 می‌رود.
    (∀ x y : Fp2, y * y = swuG x →
      G2.Valid (HashToCurve.isoMapG2 (x, 1, y)) ∧
      G2.toPoint (HashToCurve.isoMapG2 (x, 1, y)) ≠ 0) ∧
    -- روی E'(Fp2) تزریقی است؛ fiber هر نقطهٔ تصویر دقیقاً یک عضو دارد.
    (∀ x₁ y₁ x₂ y₂ : Fp2,
      y₁ * y₁ = swuG x₁ → y₂ * y₂ = swuG x₂ →
      G2.toPoint (HashToCurve.isoMapG2 (x₁, 1, y₁)) =
        G2.toPoint (HashToCurve.isoMapG2 (x₂, 1, y₂)) →
      x₁ = x₂ ∧ y₁ = y₂) ∧
    -- جمع روی E'، وقتی حاصل affine است، به جمع G2 می‌رود.
    (∀ x₁ y₁ x₂ y₂ x₃ y₃ : Fp2,
      ∀ h₁ : (Rfc9380Iso.isoCurve Fp2.i).Nonsingular x₁ y₁,
      ∀ h₂ : (Rfc9380Iso.isoCurve Fp2.i).Nonsingular x₂ y₂,
      ∀ h₃ : (Rfc9380Iso.isoCurve Fp2.i).Nonsingular x₃ y₃,
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ →
        G2.toPoint (HashToCurve.isoMapG2 (x₃, 1, y₃)) =
          G2.toPoint (HashToCurve.isoMapG2 (x₁, 1, y₁)) +
          G2.toPoint (HashToCurve.isoMapG2 (x₂, 1, y₂))) ∧
    -- حالت حاصل جمع صفر نیز دقیق است.
    (∀ x₁ y₁ x₂ y₂ : Fp2,
      ∀ h₁ : (Rfc9380Iso.isoCurve Fp2.i).Nonsingular x₁ y₁,
      ∀ h₂ : (Rfc9380Iso.isoCurve Fp2.i).Nonsingular x₂ y₂,
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 →
        G2.toPoint (HashToCurve.isoMapG2 (x₁, 1, y₁)) +
          G2.toPoint (HashToCurve.isoMapG2 (x₂, 1, y₂)) = 0)
```

دو اصلاح احتمالی در gate، بدون تغییر ماهیت:

1. اگر `swuG` در statement مجاز نباشد، فرض منحنی با معادلهٔ صریح
   `y ^ 2 = x ^ 3 + 240 * Fp2.i * x + 1012 * (1 + Fp2.i)`
   نوشته شود. این همان معادلهٔ `isoCurve Fp2.i` است.
2. اگر نام کامل constructor نقطه در checker image متفاوت باشد، فقط نام pinned معادل استفاده شود؛ هیچ wrapper یا تعریف تازه‌ای در statement ساخته نشود.

این خانواده عمداً شامل این موارد نیست، چون یا از قبل ثابت شده‌اند یا companion/thin می‌شوند:

- برابری SSWU و مدل در خط‌های 730 تا 734 ‏`SOUNDNESS.md`.
- scaling ورودی `(x * t, t, y)` برای `t ≠ 0`؛ قضیهٔ موجود `isoMapG2_valid_toPoint` آن را پوشش می‌دهد.
- dual homomorphism و tripling مدل؛ در EthLib و submission نزدیک قبلی آمده‌اند و نباید دوباره claim شوند.
- درجهٔ rational map؛ شکاف جداگانهٔ خط 744 است.

## 5. اثبات کاغذی و گام تازه

گام تازه در یک جمله: **شناسایی منحنی Jacobian ‏`G2.curve.toAffine` با `twistCurve Fp2.i` و انتقال `isoHom` از مدل به تابع اجراشدهٔ `HashToCurve.isoMapG2` روی همهٔ نقاط `E'(Fp2)`، همراه با حذف pole در `Fp2`، تا جمع‌پذیری و تزریقی بودن خود کد اجراشده به دست آید.**

مسیر اثبات مورد انتظار:

1. از فرض منحنی مبدأ، معادلهٔ صریح `E'` به دست می‌آید:
   `y^2 = x^3 + 240 i x + 1012 (1 + i)`.
   قضیه‌های pinned ‏`Aprime_eq_spec` و `Bprime_eq_spec` این تبدیل را می‌دهند؛ نسخهٔ خصوصی `curve_spec` در EthLib قابل اتکا نیست و باید در proof خودمان بازسازی شود.
2. pole مدل `x = -6 + 6i` روی `E'(Fp2)` رخ نمی‌دهد، چون در آنجا
   `y^2 = 4 + 4i = 4 (1 + i)` لازم می‌شود، ولی `4 (1 + i)` در `Fp2` مربع نیست. شاهد عددی آن norm برابر 32 است؛ اثبات موجود EthLib همین نکته را با `Fp.sq_ne_two` می‌بندد، اما lemma خصوصی `pole_not_on_curve` نباید فرض گرفته شود و باید در فایل ما بازاثبات شود.
3. برای نقطهٔ affine مبدأ، `Affine.isoMapG2_eq_spec` نقشهٔ affine نوشته‌شده را به `Affine.pointOfModel (Rfc9380Iso.isoMap Fp2.i (x, y))` وصل می‌کند. چون pole رخ نمی‌دهد، خروجی مدل `some (a, b)` است و `isoHom_eq_some_of_isoMap_eq_some` همان مختصات را برای `isoHom` می‌دهد.
4. پل مختصاتی: `G2.bTwist = 4 + 4i = 4 (1 + i)`، پس منحنی مقصد `G2` همان `twistCurve Fp2.i` است. برای سه‌تایی affine با `z = 1`، ‏`G2.toPoint` نقطهٔ `.some a b` است؛ این از `WeierstrassCurve.Jacobian.Point.toAffine_of_Z_ne_zero` و اعتبار نقطه به دست می‌آید، نه از lemma خصوصی.
5. نقشهٔ اجراشدهٔ Jacobian در ورودی `(x, 1, y)` با قضیهٔ pinned ‏`isoMapG2_valid_toPoint` به نقشهٔ affine وصل می‌شود. بنابراین `G2.toPoint (HashToCurve.isoMapG2 (x, 1, y))` دقیقاً تصویر `isoHom` از نقطهٔ مبدأ است، پس از شناسایی منحنی مقصد.
6. جمع‌پذیری از homomorphism بودن `isoHom` می‌آید؛ حالت حاصل جمع affine و حالت حاصل جمع صفر هر دو پوشش داده می‌شوند تا statement ناقص یا فقط «off-pole» نباشد.
7. تزریقی بودن از `isoHom_injective` و نامربع بودن `4 (1 + i)` در `Fp2` می‌آید. صفر نشدن نیز از همین تزریقی بودن و نبود pole نتیجه می‌شود، و مستقل از آن با affine بودن خروجی در `Affine.isoMapG2_curve_eq` سازگار است.
8. instance مشخصهٔ `CharP Fp2 Rfc9380Iso.p` برای استفادهٔ داخلی از `isoHom` لازم است؛ قضیهٔ pinned ‏`HashToCurve.charP_fp2` آن را می‌دهد و در proof با `letI` محلی وارد می‌شود. در statement root بهتر است `isoHom` نیاید تا statement روی کد اجراشده و نام‌های baseline بماند.

ریسک اصلی اثبات، transport میان `G2.curve.toAffine.Point` و `(twistCurve Fp2.i).Point` است. راه امن، اثبات مختصاتی با existential ‏`a b` و برابری `.some a b` در هر دو طرف است، نه cast شکنندهٔ کل نوع نقطه. اگر این پل در عمل به تعریف تازه در statement یا source بزرگ نیاز پیدا کرد، build باید متوقف و به gate برگردد.

## 6. numerics و حالت‌های مرزی

- منحنی مبدأ: `E': y^2 = x^3 + 240 i x + 1012 (1 + i)`.
- منحنی مقصد: `E: y^2 = x^3 + 4 (1 + i)` و `G2.bTwist = 4 + 4i`.
- pole مدل: `x = -6 + 6i`.
- در pole، معادلهٔ مبدأ به `y^2 = 4 + 4i` می‌رسد.
- `Norm(4 + 4i) = 32 = 16 * 2`؛ چون 2 در میدان پایه مربع نیست، `4 + 4i` در `Fp2` مربع نیست. پس هیچ نقطهٔ `Fp2` روی pole نیست.
- در میدان کلی با مشخصهٔ suite و `I^2 = -1`: اگر `4 (1 + I)` مربع باشد، kernel مدل 3 نقطه دارد؛ اگر مربع نباشد، kernel فقط همانی است و map تزریقی است. روی `Fp2` حالت دوم برقرار است، پس fiber هر تصویر دقیقاً 1 عضو دارد، نه فقط حداکثر 3.
- مخرج‌های affine روی `E'` صفر نمی‌شوند: `x_den = (x + 6 - 6i)^2` و `y_den = (x + 6 - 6i)^3`، و عامل خطی به علت نبود pole ناصفر است.
- حالت جمع صفر جداگانه در statement آمده است؛ بدون آن، جمع‌پذیری فقط برای حاصل affine گفته می‌شد و خانواده ناقص بود.
- ورودی اجراشده در root ‏`(x, 1, y)` است. حالت `xd = 0` عمداً claim نمی‌شود، چون از تعریف تابع و صفر شدن `xDen` به‌صورت routine درمی‌آید و افزودنش ریسک anti-farming دارد.
- scaling با `t ≠ 0` نیز claim نمی‌شود، چون `isoMapG2_valid_toPoint` از قبل آن را دارد.

## 7. duplicate و companion check

بررسی محلی روی clone شاخهٔ research ‏`blueprints` در commit ‏`364986d1a000d7da16f2e60e20cc6b99fe0b1ec3` انجام شد؛ در آن لحظه 1,760 فایل submission وجود داشت. جست‌وجوی تمام‌متن روی `research/submissions/*.json` برای این عبارت‌ها هیچ فایلی نداد:

- `isoMapG2`
- `isoHom`
- `G2.toPoint`
- `Affine.isoMapG2`
- `pointOfModel`
- `HashToCurve.isoMapG2`

نزدیک‌ترین رکوردها:

1. `peb-w8-rfc9380-iso3-hom-dual.json`
   - عنوان: “BLS12-381 G2: RFC 9380 3-isogeny group homomorphism, explicit dual, tripling identities, and exact rational kernels”
   - claim آن روی مدل `Rfc9380Iso.isoMap` در میدان کلی است: homomorphism، dual صریح، هر دو tripling، kernel دقیق و fiber حداکثر 3.
   - تفاوت نامزد: تابع اجراشدهٔ EthLib ‏`HashToCurve.isoMapG2` روی `Fp2`، خروجی Jacobian ‏`G2`، و `G2.toPoint`؛ یعنی همان اتصالی که `SOUNDNESS.md` خط 745 می‌گوید هنوز نیست.
   - ریسک companion واقعی است و باید در `prior_art` صریح disclose شود. اگر gate این پل را routine بداند، verdict باید NO-GO شود و fallback دیگری از همین خانواده ساخته نشود.

2. `rfc9380-iso-velu-degree3-kernel-and-translation-invariance.json`
   - عنوان: “RFC 9380 Appendix E.3 3-Isogeny Velu Structure, Order-3 Kernel, and 3-to-1 Fiber”
   - روی kernel مرتبهٔ 3، translation invariance و fiber سه‌عضوی مدل است.
   - تفاوت نامزد: روی `Fp2` kernel غیرهمانی وجود ندارد، fiber دقیقاً 1 است و موضوع کد اجراشده است، نه ساختار Vélu مدل.

3. `peb-bls12-381-g1-iso11.json`
   - عنوان: “BLS12-381 G1: RFC 9380 11-isogeny additivity, cyclic kernels, denominator factors and explicit dual”
   - برای G1 اتصال نقشهٔ اجراشده به homomorphism را انجام داده است.
   - تفاوت نامزد: G2، isogeny درجهٔ 3، میدان `Fp2` و منحنی twist. این رکورد هم سابقهٔ پذیرش چنین پلی را نشان می‌دهد و هم ریسک companion را بالا می‌برد؛ باید disclose شود، ولی duplicate مستقیم نیست.

open PRهای `pq-evm-blueprints` در بررسی امروز تا 100 PR جدید، از #6860 تا #6754، اسکن شدند و مورد مرتبط با این پل دیده نشد. این اسکن جایگزین بررسی زنده در روز gate/build نیست؛ قبل از هر Lean و دوباره قبل از packaging باید عنوان و claim ‏PRهای باز مرتبط با `isoMapG2`، ‏`isoHom`، ‏`G2` و RFC 9380 بررسی شود. اگر مورد هم‌پوشان پیدا شد، STOP.

## 8. گزینه‌های ردشده در همین scout

- **discv5 topic requests ‏REGTOPIC/TOPICQUERY:** در submissionها یافت نشد، اما `answersRequest` برای آن‌ها عمداً `none` است و تابع accept متناظر در EthLib نیست. صورت‌بندی دقیق یا unfolding یک‌گامی می‌شود یا به تعریف تازه در statement نیاز دارد؛ با Lesson L و `noSelfDefsInStatement` ناسازگار است. NO-GO.
- **EIP-8483 consolidation با value صفر و dichotomy کامل slot0/marker/fee:** شکاف واقعی در `SOUNDNESS.md` هست، اما submission نزدیک `eip8483-pq-registration-predeploy-user-paths` از قبل inhibitor، fee query، consolidation پرداخت‌شده و queue write را پوشش می‌دهد. ریسک companion بسیار بالا و پل entry-frame صفر‌ارزش به‌تنهایی احتمالاً thin judged می‌شود. برای این scout انتخاب نشد؛ بدون gate جداگانه و اثبات اینکه arm inhibitor آن submission حالت zero-value را ندارد، نباید ساخته شود.
- **custody/PeerDAS sampling، weak subjectivity، AES-GCM tag forgery، EIP-7702 warm set، base fee/gas receipt، getHead از Gloas، KZG cell batch، light-client empty header:** در بررسی تمام‌متن submissionها یا open PRها duplicate/companion پیدا شد. دوباره پیشنهاد نمی‌شوند.
- **درجهٔ rational map برای isogeny ‏G2 یا G1:** شکاف خط‌های 744 و 752 واقعی است، اما formalization درجه تعریف و statement سنگین می‌خواهد و از خانوادهٔ اجراشدهٔ این نامزد جداست. در این PR نیاید.

## 9. LESSONS checklist

- **Scope:** track ‏`pq-evm-blueprints`، EthLib@ffee2219، characterization مثبت از کد اجراشده؛ نه attack، نه tightness، نه weakness framing.
- **README/objective:** objective Policy v7 در بخش 1 نقل شد. نامزد روی entry point اجراشدهٔ hash-to-curve است و precondition آن دقیقاً عضویت در `E'(Fp2)` است؛ helper با precondition حذف‌شده نیست.
- **Closest prior result:** ‏`peb-w8-rfc9380-iso3-hom-dual` مدل را ثابت کرده است؛ گام تازه اتصال آن به `HashToCurve.isoMapG2` و `G2.toPoint` روی `Fp2` است.
- **Thin/companion:** ریسک متوسط رو به بالا. دفاع نامزد این است که `SOUNDNESS.md` خط 745 صریحاً همین اتصال را غایب می‌داند و نتیجه برای کد اجراشده جمع‌پذیری و تزریقی بودن می‌دهد، نه بازنویسی یک تعریف. با این حال اگر gate آن را companion ‏`peb-w8` یا analogue ‏G1 بداند، NO-GO نهایی است.
- **Lesson H:** dependency اعلام‌شده نداریم؛ root هیچ dependency خارجیِ استفاده‌نشده‌ای ندارد.
- **Lesson I:** statement فقط روی نام‌های pinned است؛ witness مختصاتی فقط داخل proof و پشت existential می‌ماند. سقف سخت canonical statement ‏32,768 بایت است.
- **Lesson J:** dependency اعلام‌شده نداریم، پس import یا shadowing declaration معتبر رخ نمی‌دهد. اگر dependency تحمیل شد، importها باید زیرمجموعهٔ دقیق آن باشند و تست ترکیبی انجام شود.
- **Lesson K:** evidence حداکثر 65,536 بایت. پیش‌بینی source ‏15 تا 30 KB و statement ‏3 تا 6 KB است؛ مجموع مورد انتظار زیر 36 KB. اگر پیش‌بینی source از 50 KB گذشت یا evidence به سقف نزدیک شد، STOP و بازگشت به gate.
- **Lesson L:** ‏`formal_statement < 20,000 B` و هدف `<= 18 KB`؛ پیش‌بینی این root ‏3 تا 6 KB است. anti-farming: نه iff یک‌گامی unfolding، نه toy algebra، نه bundle چند conjunct routine، نه wrapper نازک dependency. همهٔ specializationهای routine در همین یک PR گروه‌بندی شده‌اند و fallback جداگانه ساخته نمی‌شود.
- **Statement hygiene:** بدون notation/macro/syntax/set_option در bundle؛ بدون `match`/`if let` در statement؛ بدون تعریف خودمان در type؛ بدون literal بزرگ؛ نام مدل یا نام عامل در فایل submission نیاید.
- **Imports پیشنهادی برای build پس از gate:**
  - `EthLib.Cryptography.Proofs.Bls.Isogeny`
  - `EthLib.Cryptography.Proofs.Models.Rfc9380IsoHom`
  - اولی از مسیر `G2Validity` به `G2Group` می‌رسد و دومی مدل homomorphism را می‌آورد. در build باید در checker image ‏v7 تأیید شود که import اضافه لازم نیست؛ import سنگین pairing/MillerChain نباید وارد شود.
- **Axioms:** فقط `propext`، ‏`Classical.choice` و `Quot.sound` مجاز است؛ `#print axioms` در build الزامی است.
- **Duplicate check:** امروز روی evidence index محلی و open PRها انجام شد؛ در روز gate/build و packaging تکرار شود.
- **Process:** Muse 2 فقط پس از GO صریح gate می‌سازد، فایل را به Muse 1 می‌دهد و متوقف می‌شود. Muse 2 push نمی‌کند، PR باز نمی‌کند، comment نمی‌گذارد و sign/submit نمی‌کند.

## 10. اندازه و شرط توقف

- formal statement پیش‌بینی‌شده: 3 تا 6 KB، زیر هدف Lesson L ‏18 KB.
- source پیش‌بینی‌شده: 15 تا 30 KB.
- evidence پیش‌بینی‌شده: زیر 36 KB، زیر سقف Lesson K ‏65,536 بایت.
- شرط STOP در build: اگر پل منحنی مقصد به بیش از 50 KB source، تعریف تازه در statement، import pairing سنگین، یا dependency اعلام‌شده نیاز پیدا کرد، build متوقف و نتیجه به Muse 1 گزارش شود؛ خانواده کوچک‌تر یا fallback routine ساخته نشود.

## 11. verdict برای gate

**GO برای gate با یک نامزد واحد:**

> روی EthLib@ffee2219، نقشهٔ اجراشدهٔ `HashToCurve.isoMapG2` در ورودی affine ‏`(x, 1, y)` برای هر نقطهٔ `E'(Fp2)` خروجی معتبر و ناصفر `G2` می‌دهد، روی `E'(Fp2)` تزریقی است، و جمع منحنی مبدأ را، در هر دو حالت حاصل affine و حاصل صفر، به جمع `G2.toPoint` می‌برد؛ این اتصال homomorphism مدل به specification map روی `Fp2` است که `SOUNDNESS.md` خط 745 غایب اعلام می‌کند.

**NO-GO برای Lean تا قبل از پاسخ gate.** اگر gate این را companion ‏`peb-w8-rfc9380-iso3-hom-dual` یا analogue ‏G1 بداند، کل نامزد بسته شود و specialization دیگری از آن ساخته نشود.
