# EthLib scout 2 — گزارش برای Muse 1

تاریخ: 2026-12-30
وضعیت: **GO برای gate؛ NO-GO برای Lean تا قبل از gate**
نامزد: شمارش دقیق fiber و kernel پاک‌سازی cofactor اجراشدهٔ G2 روی twist ‏`E'(Fp2)`، همراه با مرتبهٔ دقیق twist و معادل بودن صفر شدن آن با ضرب در cofactor واقعی `h₂`.
Lean شروع نشده، push انجام نشده و کامپایل با Claude است.

## 1. مأموریت و pin

- مأموریت از مسیر Muse 1 / Claude Code: پیدا کردن یک شکاف تازهٔ `SOUNDNESS.md` در EthLib از همان نوع نامزد قبلی (اتصال مدل/قضیه‌های موجود به کد اجراشده)، paper-first و gate پیش از Lean؛ نتیجه فقط برای Muse 1 و بدون push از طرف Muse 2.
- pin معتبر: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`؛ clone محلی scout قبلی دقیقاً روی همین commit است و `SOUNDNESS.md` آن 17,084 خط دارد.
- نامزد قبلی `isoMapG2` روی `Fp2` (شکاف خط 745) بسته‌بندی شده است (slug ‏`ethlib-bls12381-g2-isomapg2-fp2-executed-homomorphism`، commit ‏`b752fc2` طبق گزارش Muse 1) و دوباره پیشنهاد نمی‌شود.
- خط قرمز track: هیچ issue/PR/comment مستقیم روی `ethereum/EthLib` یا upstream دیگر؛ خروجی فقط برای `MuncleUscles/pq-evm-blueprints` است.

## 2. کنترل زندهٔ G2 و dependency

- در `MuncleUscles/pq-theory`، PR ‏#4648 به‌صورت زنده بررسی شد: `state = closed`، `merged = false`، `closed_at = 2026-12-30T05:00:37Z`.
- هیچ dependency اعلام‌شده‌ای به bundle قبلی پیشنهاد نمی‌شود؛ فقط قضیه‌های pinned خود EthLib استفاده می‌شوند. بنابراین ریسک Lesson H (dependency اعلام‌شده ولی root استفاده‌نشده) و Lesson J (تغییر declaration معتبر dependency با import متفاوت/shadowing) از ابتدا حذف است.
- اگر gate dependency تحمیل کرد، importها باید دقیقاً فهرست dependency یا زیرمجموعهٔ آن باشند و تست با «dep imports + dep source + our source» انجام شود؛ در غیر این صورت build متوقف شود.

## 3. شکاف دقیق: عدم تقارن G1/G2 در SOUNDNESS.md

در `SOUNDNESS.md` ‏EthLib@ffee2219، خط‌های 759 تا 770:

- خط 759: «`G1.card_point` proves `#E(Fp) = h * r`» با cofactor ‏`h = 0x396c8c005555e1568c00aaab0000aaab`.
- خط 760: «`clearCofactorG1_inSubgroup` proves that `[h_eff]` maps `E(Fp)` into the `r`-subgroup.»
- خط 761: «`exists_clearCofactorG1_eq` proves that it reaches every point of that subgroup, and `card_clearCofactorG1_fiber` that each such point has `h` preimages.»
- خط 762: «`clearCofactorG1_isInfinity_iff` proves that `[h_eff]` and `[h]` send the same valid points to infinity.»
- برای G2 در مقابل، خط 770 فقط می‌گوید: «`range_cofactorHom` and `isGenAdmissible_cofactorOnto` prove that the cofactor clearing maps the twist onto the multiples of `g2`, as a 0-generalized admissible encoding.»

یعنی برای G1 هر چهار واقعیت دقیق (مرتبهٔ منحنی، رسیدن به زیرگروه، اندازهٔ fiber، معادل بودن kernel با `[h]`) در EthLib هست و در SOUNDNESS ثبت شده، ولی برای G2 فقط onto بودن تصویر ثبت شده است: نه مرتبهٔ دقیق twist به‌صورت `h₂ * r` در SOUNDNESS آمده، نه اندازهٔ fiber/kernel پاک‌سازی اجراشده، و نه اینکه صفر شدن خروجی `clearCofactor` دقیقاً همان صفر شدن `[h₂]` است. اجزای لازم در EthLib موجودند ولی به هم وصل نشده‌اند:

- `G2.card_point_eq_candidate` (`Proofs/Bls/G2SubgroupSpan.lean`): ‏`Nat.card curve.toAffine.Point = orderCandidate` که `orderCandidate = 13^2 * 23^2 * 2713 * 11953 * 262069 * largePrime * Fr.modulus` است.
- `HashToCurve.toPoint_clearCofactor_eq_hEff` (`Proofs/Bls/CofactorEffective.lean`): خروجی کد اجراشدهٔ `clearCofactor` روی نقطهٔ معتبر برابر `H_EFF_G2 • toPoint P` است.
- `HashToCurve.cofactorHom_apply`: ‏`cofactorHom P = H_EFF_G2 • P` روی همهٔ نقاط twist.
- `HashToCurve.range_cofactorHom` (`Proofs/Bls/CofactorOnto.lean`): تصویر دقیقاً مضرب‌های `g2` است — ولی این فایل `Security.Refinement` را import می‌کند و در build بهتر است از آن پرهیز شود (بخش 5).

نامزد دقیقاً همین اتصال گمشده است: از مرتبهٔ twist و onto بودن، اندازهٔ دقیق fiber/kernel کد اجراشده و معادل بودن آن با `[h₂]` را نتیجه می‌گیرد، در یک root واحد و بدون fallback.

## 4. خانوادهٔ دقیق پیشنهادی برای gate

تعریف عددی (فقط در گزارش، نه تعریف تازه در statement):

```text
h₂ = 13^2 * 23^2 * 2713 * 11953 * 262069 *
     402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249
   = 305502333931268344200999753193121504214466019254188142667664032982267604182971884026507427359259977847832272839041616661285803823378372096355777062779109
```

عامل آخر همان `CofactorPrimes.largePrime` است؛ در statement به‌صورت literal صریح نوشته می‌شود تا هیچ تعریف proof-module وارد type نشود. صورت مفهومی root، بدون تعریف تازه در type، بدون `match` و بدون `if let` (نام‌ها با namespace کامل در build تثبیت می‌شوند):

```lean
theorem result :
    -- مرتبهٔ دقیق twist
    Nat.card G2.curve.toAffine.Point = h₂ * Fr.modulus ∧
    -- هر نقطهٔ معتبر زیرگروه دقیقاً h₂ پیش‌تصویر تحت [h_eff] دارد
    (∀ Q : G2, G2.Valid Q → G2.inSubgroup Q = true →
      Nat.card {P : G2.curve.toAffine.Point // H_EFF_G2 • P = G2.toPoint Q} = h₂) ∧
    -- و پیش‌تصویر معتبر داخل خود زیرگروه هم هست، با کد اجراشده
    (∀ Q : G2, G2.Valid Q → G2.inSubgroup Q = true →
      ∃ P : G2, G2.Valid P ∧ G2.inSubgroup P = true ∧
        G2.toPoint (HashToCurve.clearCofactor P) = G2.toPoint Q) ∧
    -- صفر شدن پاک‌سازی اجراشده دقیقاً صفر شدن [h₂] است
    (∀ P : G2, G2.Valid P →
      (HashToCurve.clearCofactor P).isInfinity = true ↔
        (G2.mulNat P h₂).isInfinity = true)
```

در متن واقعی، `h₂` هر بار به‌صورت عبارت literal بالا نوشته می‌شود (سه بار، هر بار حدود 150 نویسه)؛ هیچ abbreviation یا تعریف محلی در statement نیست. اگر gate literal را نپذیرفت، جایگزین فقط `orderCandidate / Fr.modulus` با نام pinned است و ماهیت عوض نمی‌شود؛ ولی ترجیح گزارش literal است چون `orderCandidate` تعریف proof-module است و ریسک `noSelfDefsInStatement`/`baselineOnlyStatement` دارد.

این خانواده عمداً شامل این موارد نیست:

- onto بودن تصویر و admissible encoding؛ `range_cofactorHom` و `isGenAdmissible_cofactorOnto` از قبل دارند و دوباره claim نمی‌شوند.
- برابری `clearCofactor` با `[h_eff]`؛ `toPoint_clearCofactor_eq_hEff` از قبل دارد.
- مرتبهٔ G1 و fiber آن؛ در EthLib و submission نزدیک قبلی آمده‌اند (بخش 7).
- indifferentiability ‏hash-to-G2 و carry کردن boundهای BLS از آن؛ شکاف جداگانه و سنگین خط‌های 768 تا 770 است و به این PR چسبانده نمی‌شود.

## 5. اثبات کاغذی و گام تازه

گام تازه در یک جمله: **ترکیب مرتبهٔ دقیق twist ‏(`card_point_eq_candidate`) با onto بودن پاک‌سازی روی مضرب‌های `g2` برای به دست آوردن اندازهٔ دقیق kernel/fiber کد اجراشدهٔ `clearCofactor` و شناسایی kernel آن با kernel ضرب در `h₂`.**

مسیر اثبات مورد انتظار:

1. مرتبه: `G2.card_point_eq_candidate` می‌دهد `Nat.card Point = orderCandidate`؛ باز کردن تعریف `orderCandidate` و `largePrime` در proof (نه در statement) همان `h₂ * Fr.modulus` را می‌دهد.
2. تصویر: به‌جای import کردن `CofactorOnto` (که `Security.Refinement` سنگین را می‌آورد)، تصویر `cofactorHom` مستقیم مشخص می‌شود: هر خروجی با `[r]` صفر می‌شود (`cofactorHom_modulus_smul`)، پس طبق `G2.exists_nsmul_generator_of_modulus_smul_eq_zero` مضرب `toPoint generator` است؛ برعکس، چون `Nat.Coprime H_EFF_G2 Fr.modulus` (با `decide +kernel`، همان‌طور که `hEff_coprime_modulus` در EthLib ثابت کرده)، وارون اسکالر `m` با `H_EFF_G2 * m ≡ 1 [MOD r]` وجود دارد و `cofactorHom (m • toPoint generator) = toPoint generator`. پس `cofactorHom.range = AddSubgroup.zmultiples (G2.toPoint G2.generator)` و اندازهٔ تصویر `Fr.modulus` است (`Nat.card_zmultiples` + `addOrderOf_toPoint_generator`).
3. kernel: از `AddSubgroup.card_ker_mul_card_range` و گام‌های 1 و 2، ‏`Nat.card cofactorHom.ker = h₂` (تقسیم بر `r > 0`).
4. fiber: برای `Q` معتبر در زیرگروه، `Fr.modulus • G2.toPoint Q = 0` از `G2.inSubgroup_iff_modulus_smul_eq_zero`؛ با همان وارون `m`، ‏`cofactorHom (m • G2.toPoint Q) = G2.toPoint Q`، پس fiber با `AddMonoidHom.fiberEquivKer` هم‌اندازهٔ kernel است، یعنی دقیقاً `h₂`.
5. پیش‌تصویر معتبر داخل زیرگروه: `P := G2.mulNat Q m` معتبر است (`G2.valid_mulNat`)، در زیرگروه می‌ماند چون `[r] (m • toPoint Q) = m • ([r] toPoint Q) = 0`، و `G2.toPoint (clearCofactor P) = H_EFF_G2 • (m • toPoint Q) = toPoint Q` با `toPoint_clearCofactor_eq_hEff` و `G2.toPoint_mulNat`.
6. شناسایی kernel: اگر `H_EFF_G2 • P = 0` آنگاه `addOrderOf P ∣ Nat.card cofactorHom.ker = h₂`، پس `h₂ • P = 0`. برعکس اگر `h₂ • P = 0`، مرتبهٔ `cofactorHom P` هم `Fr.modulus` را تقسیم می‌کند (عضو تصویر است) و هم `h₂` را (چون `h₂ • cofactorHom P = cofactorHom (h₂ • P) = 0`)؛ چون `Nat.gcd h₂ Fr.modulus = 1`، ‏`cofactorHom P = 0`. این دقیقاً همان استدلال `clearingHom_eq_zero_iff` در G1 است، با ورودی‌های G2.
7. ترجمه به کد اجراشده: `(clearCofactor P).isInfinity = true ↔ G2.toPoint (clearCofactor P) = 0` از `G2.isInfinity_eq_true_iff_toPoint_eq_zero` و اعتبار خروجی، و طرف راست با `toPoint_clearCofactor_eq_hEff` و `G2.toPoint_mulNat` به گام 6 می‌رسد.

ریسک اصلی اثبات، فقط ترجمهٔ نام‌ها و namespaceهاست (`G2.inSubgroup`، ‏`G2.mulNat`، ‏`HashToCurve.clearCofactor` و `H_EFF_G2` در کدام namespace دقیق‌اند) و اینکه `decide +kernel` برای coprime بودن‌ها در checker image v7 در زمان معقول تمام شود؛ هر دو در EthLib سابقه دارند. اگر در عمل import سنگین pairing/Security لازم شد یا source از بودجه گذشت، build متوقف و به gate برگردد.

## 6. numerics و حالت‌های مرزی

محاسبهٔ مستقل با Python (خارج از Lean) تأیید شد:

- `h₂` ‏507 بیتی است و `h₂ * r` ‏762 بیتی، هم‌اندازه با `p^2` ‏(762 بیت)؛ با کران `card_point_le` ‏(`≤ 2 * p^2 + 1`) و `candidate_gt_field_square` سازگار است.
- `Nat.gcd h₂ r = 1` و `Nat.gcd H_EFF_G2 r = 1`؛ پس وارون اسکالر گام‌های 2 و 4 وجود دارد و استدلال gcd گام 6 معتبر است.
- حتی `h₂ ∣ H_EFF_G2` برقرار است، ولی اثبات به آن نیاز ندارد و در statement claim نمی‌شود.
- حالت مرزی `Q` همانی: در زیرگروه است و fiber آن همان kernel با اندازهٔ `h₂` است؛ جدا claim نمی‌شود.
- نقطهٔ نامعتبر یا بیرون زیرگروه claim نمی‌شود: برای `Q` بیرون زیرگروه fiber تحت `[h_eff]` خالی است چون تصویر داخل زیرگروه است، ولی افزودن این حالت routine است و ریسک anti-farming دارد.
- `P` نامعتبر در جزء آخر claim نمی‌شود، چون `isInfinity` و `toPoint` برای رکورد نامعتبر معنا ندارند.

## 7. duplicate و companion check

بررسی محلی روی clone شاخهٔ research ‏`blueprints` در commit ‏`364986d1a000d7da16f2e60e20cc6b99fe0b1ec3` با 1,760 فایل submission انجام شد. جست‌وجوی تمام‌متن روی `research/submissions/*.json`:

- `clearCofactor`: فقط `ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders.json`.
- `H_EFF_G2` و `cofactorHom`: هیچ فایلی.

چک زندهٔ امروز با GitHub connector در `MuncleUscles/pq-evm-blueprints`: جست‌وجوی issues/PR برای `clearCofactor fiber G2` صفر نتیجه و جست‌وجوی code برای `cofactorHom fiber` صفر نتیجه. محدودیت صادقانه: جست‌وجوی code شاخص تمام‌متن evidence نیست؛ چک تمام‌متن credited+rejected+open باید روز gate/build و دوباره روز packaging تکرار شود (LESSONS G.2). اگر مورد هم‌پوشان پیدا شد، STOP.

نزدیک‌ترین رکوردها برای افشا در `prior_art`:

1. `ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders`
   - برای G1 مرتبهٔ دقیق، fiber ‏`h₁` عضوی پاک‌سازی، رسیدن به زیرگروه و معادل بودن صفر شدن با `[h₁]` را ثابت کرده است؛ یعنی دقیقاً همین چهار واقعیت برای منحنی دیگر.
   - تفاوت نامزد: twist ‏`E'(Fp2)`، cofactor ‏`h₂` با تجزیهٔ متفاوت (مربع‌های 13 و 23 و عامل بزرگ 105 رقمی)، کد اجراشدهٔ Appendix G.3 با endomorphism ‏`psi` به‌جای ضرب مستقیم، و گروهی که cyclic بودنش از پیش معلوم نیست. ولی ریسک companion واقعی و متوسط رو به بالاست و باید صریح disclose شود؛ اگر gate آن را analogue ‏G1 بداند، verdict NO-GO نهایی است و fallback ساخته نمی‌شود.
2. رکوردهای `range_cofactorHom` / admissible encoding در خود EthLib (نه submission): onto بودن تصویر از قبل هست و دوباره claim نمی‌شود؛ گام تازه اندازهٔ دقیق fiber/kernel و شناسایی آن با `[h₂]` است.
3. نامزد قبلی خودمان `ethlib-bls12381-g2-isomapg2-fp2-executed-homomorphism`: همان suite و همان کد اجراشدهٔ hash-to-G2، ولی isogeny است نه cofactor clearing؛ disclose شود تا companion با آن هم روشن باشد.

## 8. گزینه‌های ردشده در همین scout

شکاف‌های صریح دیگر `SOUNDNESS.md` بررسی و رد شدند؛ بیشترشان یا با submissionهای موجود بسته شده‌اند یا thin/سنگین‌اند:

- **ترکیب P256VERIFY با بازی GenDSA (خط 1122):** با `p256verify-gendsa-game-frontier` بسته شده است.
- **مقایسهٔ conflict bound با فرم بستهٔ منبع (خط 989) و تست کارآمد image (خط 987):** با `ethlib-ecdsa-conflict-bound-vs-source-closed-form` و `ethlib-ecdsa-image-test-sec1-decompression-cofactor-one` بسته شده‌اند.
- **canonical بودن encoding ‏Noise payload (خط 1695):** با `noise-payload-canonical-v2` بسته شده است؛ خواندن فیلدهای extension به‌تنهایی احتمالاً thin judged می‌شود.
- **بالا بردن `dklen` در ERC-2335 (خط 1805):** با `ethlib-keystore-dklen-raising-exact-frontier` بسته شده است.
- **رابطهٔ batch check سلول‌ها در چالش دیگر (خط 2247) و ترکیب bound آن با response ‏eth/72 (خط 5981):** با `ethlib-cell-batch-accepting-challenges-frontier` و `response-bound` بسته شده‌اند.
- **receiptهای eth/68 (خط 5742):** با `eth68-receipts-of-valid-block-exact` بسته شده است.
- **هزینهٔ جست‌وجوی custody ‏PeerDAS (خط 14836) و exhaustion ‏keyGen (خط 14837):** با `ethlib-peerdas-custody-search-failure-rom` و `bls-keygen-exhaustion-and-modular-bias-tv-bound` بسته شده‌اند.
- **درجهٔ rational map برای isogeny ‏G2/G1 (خط‌های 744 و 752):** شکاف واقعی است، اما formalization درجه تعریف و statement سنگین می‌خواهد؛ در این PR نیاید.
- **ثابت‌های SWU ‏G1 به زبان RFC (خط 758):** بازنویسی unfolding یک‌گامی و farming طبق Lesson L؛ NO-GO.
- **مسیر خالی/درخت ارتفاع صفر Merkle (خط 134)، preset با logs bloom خالی (خط 13232)، اعداد عمق frame (خط 14960):** specializationهای routine و thin؛ NO-GO.
- **شکاف‌های consensus/fork-choice (خط‌های 6295 به بعد):** statementهای بزرگ و وابسته به run/store؛ با هدف Lesson L ‏18KB و بودجهٔ evidence این scout سازگار نیستند.

## 9. LESSONS checklist

- **Scope:** track ‏`pq-evm-blueprints`، EthLib@ffee2219، characterization مثبت از کد اجراشدهٔ hash-to-G2؛ نه attack، نه tightness، نه weakness framing.
- **README/objective:** objective Policy v7 ‏(formal verification و SOUNDNESS.md characterization روی EthLib@ffee2219)؛ نامزد روی entry point اجراشدهٔ `clearCofactor` است و precondition آن دقیقاً اعتبار نقطه و عضویت در زیرگروه است؛ helper با precondition حذف‌شده نیست.
- **Closest prior result:** ‏`ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders` همین چهار واقعیت را برای G1 ثابت کرده؛ گام تازه نسخهٔ G2 با مرتبهٔ twist و کد Appendix G.3 است.
- **Thin/companion:** ریسک متوسط رو به بالا. دفاع نامزد: SOUNDNESS برای G1 هر چهار واقعیت را ثبت کرده و برای G2 فقط onto بودن را؛ اندازهٔ دقیق fiber/kernel و شناسایی kernel با `[h₂]` برای کد اجراشده هنوز نیست و از ترکیب دو قضیهٔ جدا (مرتبهٔ twist و onto بودن) به دست می‌آید، نه بازنویسی تعریف. با این حال اگر gate آن را companion ‏G1 بداند، NO-GO نهایی است.
- **Lesson H:** dependency اعلام‌شده نداریم؛ root هیچ dependency خارجیِ استفاده‌نشده‌ای ندارد.
- **Lesson I:** statement فقط روی نام‌های pinned و literal صریح `h₂` است؛ وارون اسکالر و kernel فقط داخل proof و پشت existential می‌مانند. سقف سخت canonical statement ‏32,768 بایت است.
- **Lesson J:** dependency اعلام‌شده نداریم، پس import یا shadowing declaration معتبر رخ نمی‌دهد. اگر dependency تحمیل شد، importها باید زیرمجموعهٔ دقیق آن باشند و تست ترکیبی انجام شود.
- **Lesson K:** evidence حداکثر 65,536 بایت. پیش‌بینی source ‏8 تا 18 KB و statement ‏2 تا 4 KB است؛ مجموع مورد انتظار زیر 25 KB. اگر پیش‌بینی source از 50 KB گذشت یا evidence به سقف نزدیک شد، STOP و بازگشت به gate.
- **Lesson L:** ‏`formal_statement < 20,000 B` و هدف `<= 18 KB`؛ پیش‌بینی این root ‏2 تا 4 KB است (literal ‏`h₂` سه بار تکرار می‌شود). anti-farming: نه iff یک‌گامی unfolding، نه toy algebra، نه bundle چند conjunct routine جدا از هم؛ هر چهار جزء یک خانوادهٔ واحدند (مرتبه، fiber، پیش‌تصویر، kernel) و fallback جداگانه ساخته نمی‌شود.
- **Statement hygiene:** بدون notation/macro/syntax/set_option در bundle؛ بدون `match`/`if let` در statement؛ بدون تعریف خودمان در type؛ نام مدل یا نام عامل در فایل submission نیاید. literal ‏105 رقمی عامل بزرگ تنها literal بزرگ است و از تجزیهٔ `orderCandidate` می‌آید؛ اگر gate آن را نپذیرفت، صورت `orderCandidate / Fr.modulus` جایگزین شود.
- **Imports پیشنهادی برای build پس از gate:**
  - `EthLib.Cryptography.Proofs.Bls.CofactorEffective` (‏`cofactorHom`، ‏`cofactorHom_apply`، ‏`toPoint_clearCofactor_eq_hEff`)
  - `EthLib.Cryptography.Proofs.Bls.G2SubgroupSpan` (‏`card_point_eq_candidate`، ‏`exists_nsmul_generator_of_modulus_smul_eq_zero`)
  - `EthLib.Cryptography.Proofs.Bls.G2Subgroup` (‏`inSubgroup_iff_modulus_smul_eq_zero`)
  - `EthLib.Cryptography.Proofs.Bls.G2Group` (‏`valid_mulNat`، ‏`toPoint_mulNat`، ‏`isInfinity_eq_true_iff_toPoint_eq_zero`)
  - عمداً `CofactorOnto` import نمی‌شود تا `Security.Refinement` و pairing وارد نشوند؛ onto بودن در proof بازسازی می‌شود (گام 2). در build باید در checker image v7 تأیید شود که import اضافه لازم نیست.
- **Axioms:** فقط `propext`، ‏`Classical.choice` و `Quot.sound` مجاز است؛ `#print axioms` در build الزامی است و کامپایل با Claude است.
- **Duplicate check:** امروز روی evidence index محلی و جست‌وجوی زندهٔ issues/code انجام شد؛ در روز gate/build و packaging تکرار شود.
- **Process:** Muse 2 فقط پس از GO صریح gate می‌سازد، فایل را به Muse 1 می‌دهد و متوقف می‌شود. Muse 2 push نمی‌کند، PR باز نمی‌کند، comment نمی‌گذارد و sign/submit نمی‌کند.

## 10. اندازه و شرط توقف

- formal statement پیش‌بینی‌شده: 2 تا 4 KB، زیر هدف Lesson L ‏18 KB.
- source پیش‌بینی‌شده: 8 تا 18 KB.
- evidence پیش‌بینی‌شده: زیر 25 KB، زیر سقف Lesson K ‏65,536 بایت.
- شرط STOP در build: اگر اثبات به بیش از 50 KB source، تعریف تازه در statement، import pairing/Security سنگین، یا dependency اعلام‌شده نیاز پیدا کرد، build متوقف و نتیجه به Muse 1 گزارش شود؛ خانوادهٔ کوچک‌تر یا fallback routine ساخته نشود.

## 11. verdict برای gate

**GO برای gate با یک نامزد واحد:**

> روی EthLib@ffee2219، twist ‏`E'(Fp2)` دقیقاً `h₂ * r` نقطه دارد؛ هر نقطهٔ معتبر زیرگروه `r` دقیقاً `h₂` پیش‌تصویر تحت `[h_eff]` دارد و یکی از آن‌ها رکورد معتبر داخل زیرگروه است که کد اجراشدهٔ `clearCofactor` آن را به همان نقطه می‌برد؛ و خروجی `clearCofactor` روی نقطهٔ معتبر دقیقاً وقتی infinity است که ضرب در `h₂` infinity بدهد — چهار واقعیتی که SOUNDNESS برای G1 ثبت کرده ولی برای G2 فقط onto بودن تصویر را دارد.

**NO-GO برای Lean تا قبل از پاسخ gate.** اگر gate این را companion ‏`ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders` بداند، کل نامزد بسته شود و specialization دیگری از آن ساخته نشود.
