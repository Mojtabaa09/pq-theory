# EthLib SOUNDNESS gap scout #4 — paper-first, for Muse 1 / gate

- تاریخ: 2026-12-30
- مأموریت از مسیر Muse 1: اسکاوت paper-first شکاف بعدی EthLib SOUNDNESS، در مدت انتظار gate نامزد ECDH؛ نتیجه فقط برای Muse 1، gate پیش از Lean، بدون push از طرف Muse 2.
- pin معتبر: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`؛ clone محلی scoutهای قبلی دقیقاً روی همین commit است (`git rev-parse HEAD` بررسی شد) و `SOUNDNESS.md` آن 17,084 خط دارد.
- موارد ممنوع رعایت شدند: ECDH (gap3، منتظر gate)، `isoMapG2` خط 745 (بسته‌بندی‌شده `b752fc2`)، پاک‌سازی cofactor برای G2 خطوط 759–770 (بسته‌بندی‌شده `4a9ed43`)، نامزد پشتیبان builder-payout خط 15361، و حوزهٔ Law1 مربوط به Muse 3. نامزد زیر هیچ‌کدام از این‌ها نیست؛ روی entry point اجراشدهٔ دیگری است (precompile ‏EIP-2537) و دو بستهٔ قبلی فقط در prior_art افشا می‌شوند، نه به‌عنوان dependency.

## 1. حکم

**GO برای gate؛ NO-GO برای Lean تا قبل از gate.**

نامزد واحد: مشخصهٔ دقیق بایت‌به‌بایت خروجی precompile اجراشدهٔ `MAP_FP2_TO_G2` ‏(EIP-2537) برحسب مدل‌های RFC 9380 — یعنی همتای G2 قضیه‌ای که EthLib برای `MAP_FP_TO_G1` دارد ولی برای G2 ندارد.

## 2. شکاف دقیق: عدم تقارن G1/G2 در SOUNDNESS.md خط 3746

در بخش «EIP-2537 precompiles» ‏`SOUNDNESS.md` ‏EthLib@ffee2219، خط‌های 3740 تا 3748:

- خط 3740: «`bls12MapFpToG1_eq_ok_iff` and `bls12MapFp2ToG2_eq_ok_iff` prove that the two map precompiles return the encoding of the curve map of their decoded field element.»
- خط 3742: «`inSubgroup_of_bls12MapFpToG1_eq_ok` and `inSubgroup_of_bls12MapFp2ToG2_eq_ok` prove that every output encodes a valid point of the subgroup.»
- خط 3745: «`bls12MapFpToG1_pad` and `bls12MapFp2ToG2_pad` prove that the padded encoding of every field element succeeds with enough gas.»
- خط 3746: «`bls12MapFpToG1_eq_ok_rfc9380_iff` (`Map.lean`) proves that every output of `MAP_FP_TO_G1` encodes the library's isogeny and cofactor clearing applied to the RFC 9380 §6.6.2 model point, for every choice of square root on `Fp`.»

یعنی برای هر دو precompile، موفقیت/طول/gas/زیرگروه/پذیرش padded input به‌صورت متقارن ثبت شده، ولی شناسایی خروجی با مدل RFC 9380 فقط برای G1 آمده است. برای G2 هیچ قضیه‌ای نمی‌گوید بایت‌های خروجی `MAP_FP2_TO_G2` دقیقاً encoding پاک‌سازی cofactor تصویر مدل Appendix E.3 از نقطهٔ مدل §6.6.2 است. در خود کد هم همین عدم تقارن هست: در `EthLib/Execution/Proofs/Evm/Precompiles/Bls12381/Map.lean` قضیهٔ `bls12MapFpToG1_eq_ok_rfc9380_iff` در خط 84 هست و بخش G2 (از خط 122) فقط `isOk_iff`، زیرگروه، decoder و `pad` را دارد؛ docstring فایل هم فقط می‌گوید «The output of MAP_FP_TO_G1 is the cleared isogeny image of the RFC 9380 §6.6.2 point.»

دلیل ساختاری غیبت آن هم روشن است و همین، محتوای نامزد است: مسیر G1 از ابتدا affine است (`simpleSwuG1` جفت برمی‌گرداند و `isoMapG1` روی جفت کار می‌کند)، پس قضیهٔ G1 تقریباً بازنویسی تعریف `mapToG1` با `simpleSwuG1_eq_map_of_sqrt` است. مسیر G2 اما Jacobian است: `mapToG2 u = clearCofactor (isoMapG2 (simpleSwu u))` با سه‌تایی Jacobian ‏(`EthLib/Cryptography/Bls/MapToCurve.lean:253`)، در حالی که مدل RFC نقطهٔ affine می‌دهد. اتصال این دو به پل representative نیاز دارد: برابری `toPoint` دو رکورد معتبر، انتقال از راه `clearCofactor`، و اینکه encoding ‏EIP-2537 فقط به مختصات affine وابسته است. این پل برای hash-to-G2 در EthLib هست (`mapToG2_toAffine_eq_affine`) ولی تا سطح بایت‌های precompile و مدل RFC بالا نیامده است.

## 3. نامزد دقیق

روی EthLib@ffee2219، برای هر تابع ریشهٔ دوم `sqrt : Fp2 → Fp2` که روی مربع‌ها درست است، هر `data : ByteArray`، هر `gas` و هر `out`:

```
bls12MapFp2ToG2 data gas = .ok out ↔
  (data.size = 128 ∧ GAS_G2MAP ≤ gas ∧
    ∃ c0 c1 u, unpadFp (data.data.toList.take 64) = .ok c0 ∧
      unpadFp (data.data.toList.drop 64) = .ok c1 ∧ bytesToFq2 (c0 ++ c1) = .ok u ∧
      out = ⟨(padG2 (g2ToBytes (HashToCurve.clearCofactor
        (HashToCurve.Affine.pointOfModel (Rfc9380Iso.isoMap (Fp2.i : Fp2)
          (Rfc9380Sswu.map sqrt
            (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1))
            (240 * (Fp2.i : Fp2)) (1012 * (1 + (Fp2.i : Fp2))) (-(2 + (Fp2.i : Fp2))) u)))))).toArray⟩)
```

نکات صورت‌بندی:

- پرانتز دور کل سمت راست `↔` طبق Lesson M است؛ هیچ `↔` دیگری زیر `→` نیست.
- همهٔ نام‌ها pinned هستند: `bls12MapFp2ToG2`، `GAS_G2MAP`، `unpadFp`، `bytesToFq2`، `padG2`، `g2ToBytes` از ماژول‌های precompile ‏EIP-2537؛ `HashToCurve.clearCofactor` و `HashToCurve.Affine.pointOfModel` از EthLib؛ `Rfc9380Iso.isoMap` و `Rfc9380Sswu.map`/`sgn0Fp2` از مدل‌های RFC که از پیاده‌سازی import نمی‌کنند. هیچ تعریف محلی در type نیست (Lesson I) و witnessها پشت `∃` هستند.
- ثابت‌ها به زبان خود RFC ‏§8.8.2 نوشته شده‌اند (`A' = 240i`، `B' = 1012(1+i)`، `Z = -(2+i)`)، همان‌طور که `Affine.simpleSwu_eq_map_rfc` آن‌ها را می‌دهد؛ `sgn0` هم فرم §4.1 برای `m = 2` است، نه `Fp2.sgn0` داخلی.
- coercion ‏`(Fp2.i : Fp2)` صریح است (درس راند ۱ isoMapG2: `Fp2.i` پارامتر پایهٔ ضمنی دارد).
- این دقیقاً هم‌شکل قضیهٔ G1 خط 3746 است، با سه تفاوت واقعی: ورودی 128 بایتی دوتکه‌ای `c0`/`c1`، مدل isogeny ‏Appendix E.3 به‌جای `isoMapG1` داخلی، و پل Jacobian/affine در اثبات.

## 4. اثبات کاغذی

اجزا همه در pin موجودند؛ کار نامزد ترکیب آن‌ها در سطح entry point اجراشده است:

1. **چارچوب precompile:** `bls12MapFp2ToG2_eq_ok_iff` ‏(`G2.lean:304`) موفقیت را به `data.size = 128`، `GAS_G2MAP ≤ gas`، decode دو نیمه و `mapToG2 u = .ok P` با `out = padG2 (g2ToBytes P)` فرو می‌کاهد. پس کافی است برای هر `u` نشان دهیم بایت‌های رکورد اجراشدهٔ `P = clearCofactor (isoMapG2 (simpleSwu u))` با بایت‌های رکورد مدل `Q = clearCofactor (Affine.pointOfModel (Rfc9380Iso.isoMap i (Rfc9380Sswu.map … u)))` یکی است؛ جهت برگشت `↔` از `mapToG2_ok` می‌آید (map هرگز fail نمی‌شود).
2. **برابری گروهی پیش از پاک‌سازی:** `toPoint_isoMapG2_simpleSwu_eq_spec` ‏(`SimpleSwuModel.lean:177`) دقیقاً می‌گوید برای هر `sqrt` درست، `G2.toPoint (isoMapG2 (simpleSwu u)) = G2.toPoint (Affine.pointOfModel (Rfc9380Iso.isoMap i (مدل SSWU با ثابت‌های §8.8.2)))`. این همان پلی است که در مسیر G1 لازم نبود.
3. **اعتبار هر دو رکورد:** رکورد اجراشده با `simpleSwu_isoMapG2_valid` معتبر است. رکورد مدل هم معتبر است: از `Affine.simpleSwu_eq_map_rfc` نقطهٔ مدل SSWU همان خروجی `Affine.simpleSwu u` است، پس با `Affine.isoMapG2_eq_spec` رکورد مدل برابر `Affine.isoMapG2 x y` برای آن نقطه است و `Affine.simpleSwu_isoMapG2_valid` اعتبارش را می‌دهد. (این قدم لازم است؛ `pointOfModel` روی ورودی دلخواه معتبر نیست، فقط روی تصویر مدل.)
4. **انتقال از راه پاک‌سازی:** `toPoint_clearCofactor` ‏(`CofactorAlgebra.lean:259`) برای رکورد معتبر می‌گوید `G2.toPoint (clearCofactor P) = cofactorHom (G2.toPoint P)`؛ با قدم ۲ و ۳، دو رکورد پاک‌شده `toPoint` برابر دارند و هر دو با `clearCofactor_valid` معتبرند.
5. **از برابری گروهی تا برابری بایت‌ها:** `G2.toAffine_congr` ‏(`G2Group.lean:137`) از اعتبار و برابری `toPoint`، برابری `isInfinity` و `toAffine` را می‌دهد (همان‌طور که `mapToG2_toAffine_eq_affine` در `HashToCurveAffine.lean:115` استفاده می‌کند). و `g2ToBytes` طبق تعریفش (`Encoding.lean:149`) فقط تابع `point.toAffine` است — چهار مؤلفهٔ `x.c0, x.c1, y.c0, y.c1` به‌صورت big-endian ‏48 بایتی — پس بایت‌ها و در نتیجه `padG2` آن‌ها برابرند. حالت infinity هم در همین مسیر است: `toAffine` نقطهٔ infinity و `g2ToBytes_of_isZero` هر دو صفر می‌دهند و `toAffine_congr` پرچم infinity را هم منتقل می‌کند.

پس اثبات، ترکیب پنج قضیهٔ pinned است و هیچ محاسبهٔ میدان تازه‌ای نمی‌خواهد؛ بخش غیربدیهی آن قدم‌های ۳ و ۵ است (اعتبار رکورد مدل و تعیین بایت‌ها با `toPoint`)، که در قضیهٔ G1 وجود ندارند چون آنجا رکورد خروجی عیناً با تعریف ساخته می‌شود.

## 5. Numerics / sanity

- اندازهٔ statement بالا حدود 1.1KB متن است؛ با namespaceهای کامل در فایل submission پیش‌بینی Meas حدود 2 تا 4KB، به‌مراتب زیر هدف 18KB و سقف 20KB Lesson L.
- خروجی 256 بایت است (`bls12MapFp2ToG2_size`) و ورودی 128 بایت؛ هر دو در statement از راه `padG2`/`g2ToBytes` و شرط اندازه حاضرند، نه به‌صورت ادعای جدا.
- ثابت‌های مدل با §8.8.2 چک شدند: `Aprime_eq_spec`/`Bprime_eq_spec`/`Z_eq_spec` در `SimpleSwuModel.lean` همان `240i`، `1012(1+i)`، `-(2+i)` را می‌دهند که در statement آمده است.
- هیچ literal بزرگ، `decide` سنگین یا محاسبهٔ kernel لازم نیست؛ `sqrt` به‌صورت پارامتر با فرض درستی روی مربع‌ها می‌آید، دقیقاً مثل قضیهٔ G1 و `Affine.simpleSwu_eq_map_rfc`.

## 6. Duplicate / companion check

- **چک تمام‌متن محلی:** در clone شاخهٔ research ‏`blueprints` در commit ‏`364986d` با 1,760 submission، جست‌وجوی تمام‌متن برای `bls12MapFp2ToG2` و `MAP_FP2_TO_G2` صفر نتیجه داد. تنها رکورد نزدیک `ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders` است که claim آن صریحاً G1 است: مرتبهٔ منحنی G1، فیبرهای پاک‌سازی G1، SWU امضادار G1 و بایت‌های خروجی `bls12MapFpToG1`. هیچ‌کدام از چهار جزء آن، خروجی G2 را مشخص نمی‌کند.
- **چک زندهٔ امروز (2026-12-30) با GitHub connector** در `MuncleUscles/pq-evm-blueprints`: جست‌وجوی issues/PR برای `bls12MapFp2ToG2` صفر، جست‌وجوی code برای `bls12MapFp2ToG2` صفر، و جست‌وجوی issues برای `MAP_FP2_TO_G2 RFC9380` صفر. محدودیت صادقانه: جست‌وجوی code شاخص تمام‌متن evidence نیست؛ چک تمام‌متن credited+rejected+open باید روز gate/build و دوباره روز packaging تکرار شود (LESSONS G.2). اگر مورد هم‌پوشان پیدا شد، STOP.
- **G2 زنده:** PR ‏#4648 در `MuncleUscles/pq-theory` بسته و merge نشده است (`state = closed`، `merged = false`، `closed_at = 2026-12-30T05:00:37Z`). نامزد هیچ dependency اعتباری اعلام نمی‌کند، پس ریسک Lesson H/J (dependency استفاده‌نشده یا تغییر declaration وابسته) از اساس حذف است؛ همه‌چیز از قضیه‌های pinned خود EthLib می‌آید.
- **نزدیک‌ترین‌ها برای افشا در prior_art:**
  1. `ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders` — همتای G1 همین مشخصهٔ بایت‌ها، به‌علاوهٔ مرتبه و فیبرهای G1. این نزدیک‌ترین رکورد است و ریسک companion اصلی از همین‌جاست.
  2. بستهٔ خودمان `ethlib-bls12381-g2-isomapg2-fp2-executed-homomorphism` ‏(commit ‏`b752fc2`) — اتصال homomorphism مدل Appendix E.3 به `isoMapG2` اجراشده روی `Fp2` (شکاف خط 745). نامزد حاضر آن را دوباره claim نمی‌کند: نه تزریقی بودن، نه جمع‌پذیری، نه معتبر/ناصفر بودن خروجی isogeny؛ فقط بایت‌های نهایی precompile پس از SSWU و پاک‌سازی.
  3. بستهٔ خودمان `ethlib-bls12381-g2-cofactor-clearing-fiber-and-kernel-exact` ‏(commit ‏`4a9ed43`) — مرتبهٔ twist، اندازهٔ fiber و kernel پاک‌سازی G2. نامزد حاضر هیچ‌کدام را دوباره claim نمی‌کند و از `toPoint_clearCofactor` خود EthLib استفاده می‌کند، نه از آن بسته.
  4. قضیهٔ upstream ‏`bls12MapFpToG1_eq_ok_rfc9380_iff` و `mapToG2_toAffine_eq_affine` — اجزای اثبات‌اند، نه claim؛ در prior_art به‌عنوان نقطهٔ شروع افشا شوند.

**ریسک thin/companion: متوسط رو به بالا، صریح.** دفاع نامزد: (الف) عدم تقارن در خود SOUNDNESS ثبت شده است — خط 3746 مشخصهٔ RFC را فقط برای G1 می‌گوید، در حالی که بقیهٔ مشخصه‌های دو precompile متقارن‌اند؛ (ب) بر خلاف G1، اثبات G2 بازنویسی تعریف نیست و به پل Jacobian/affine، اعتبار رکورد مدل و تعیین بایت‌ها با `toPoint` نیاز دارد؛ (ج) claim روی entry point اجراشدهٔ EIP-2537 با طول/gas/decode دقیق است، نه روی تابع داخلی `mapToG2` به‌تنهایی. با این حال اگر gate آن را companion همتای G1 یا ترکیب routine دو بستهٔ قبلی خودمان بداند، **NO-GO نهایی است و fallback ندارد**: نه نسخهٔ فقط-`mapToG2` بدون precompile، نه نسخهٔ فقط-`toPoint` بدون بایت‌ها، و نه specialization روی ورودی padded ساخته نمی‌شود (Lesson L، ضد farming).

## 7. LESSONS H تا M و اندازه‌ها

- **H/J:** هیچ dependency اعلام‌شده‌ای نیست؛ importها فقط ماژول‌های pinned EthLib هستند (`Execution.Proofs.Evm.Precompiles.Bls12381.Map` یا G2/RoundTrip، `Cryptography.Proofs.Bls.SimpleSwuModel`، `Cryptography.Proofs.Bls.Isogeny`، `Cryptography.Proofs.Bls.CofactorAlgebra` و در صورت نیاز `HashToCurveAffine`) و در checker image ‏v7 روز build تأیید شوند. هیچ declaration وابسته‌ای تغییر نمی‌کند.
- **I:** root فقط روی نام‌های pinned است، تعریف محلی در type نیست، witnessها پشت `∃` هستند.
- **K:** source پیش‌بینی 6 تا 14KB (ترکیب پنج قضیه، بدون محاسبهٔ تازه) و evidence مورد انتظار زیر 20KB، زیر سقف 65,536B با حاشیهٔ امن. **STOP** اگر source از 50KB گذشت یا import سنگین `Security.Refinement`/pairing لازم شد.
- **L:** formal statement پیش‌بینی 2 تا 4KB، زیر هدف 18KB و سقف 20KB؛ خانواده کامل است (هر `data`/`gas`/`out`/`sqrt`) و specialization ارزان‌تری claim نمی‌شود.
- **M:** پرانتز دور سمت راست `↔` در statement بالا رعایت شده است؛ در فایل Lean هم همین فرم حفظ شود.

## 8. شکاف‌های دیگر بررسی و ردشده در این اسکاوت

- **ECMUL/ECADD ‏alt_bn128 فیبر اجراشده:** در gap3 با دلیل کنار گذاشته شد (فیبر ECADD شمارش routine گروهی و ریسک companion با رکورد twist)؛ دوباره پیشنهاد نمی‌شود.
- **درجهٔ rational map ‏isogenyها (خط‌های 744 و 752):** شکاف واقعی ولی formalization درجه تعریف و statement سنگین می‌خواهد؛ با بودجهٔ Lesson L/K این اسکاوت سازگار نیست.
- **ثابت‌های SWU ‏G1 به زبان RFC (خط 758):** بازنویسی unfolding یک‌گامی و farming طبق Lesson L؛ NO-GO (در scout-ethlib2 هم رد شده بود).
- **ترکیب P256VERIFY با بازی GenDSA (خط 1122):** با `p256verify-gendsa-game-frontier` بسته شده است.
- **canonical بودن Noise payload (خط 1695):** با `noise-payload-canonical-v2` بسته شده است؛ خواندن فیلدهای extension به‌تنهایی thin است.
- **بالا بردن `dklen` ‏ERC-2335 (خط 1805):** با `ethlib-keystore-dklen-raising-exact-frontier` بسته شده است.
- **getHead از Gloas (خط 13087):** با `gloas-gethead-failure-exact` بسته شده است.
- **converse رسیدهای eth/70 (خط 5820) و digestهای blob (خط 6068):** به‌ترتیب با `ethlib-receipts-answer-exact-frontier` و `ethlib-fork-digest-epoch-partition-frontier` هم‌پوشانی دارند؛ NO-GO.
- **فیبر ECDH ‏P-256 (TLS):** همتای مستقیم نامزد ECDH ‏secp256k1 در gap3 است که منتظر gate است؛ companion و خارج از مأموریت این اسکاوت.

## 9. حکم نهایی برای gate

> روی EthLib@ffee2219، خروجی precompile اجراشدهٔ `MAP_FP2_TO_G2` دقیقاً وقتی موفق است که ورودی 128 بایت، gas حداقل `GAS_G2MAP` و هر دو نیمه decode شوند، و بایت‌های خروجی دقیقاً encoding ‏EIP-2537 پاک‌سازی cofactor تصویر مدل Appendix E.3 از نقطهٔ مدل §6.6.2 با ثابت‌های §8.8.2 است، برای هر انتخاب ریشهٔ دوم — مشخصه‌ای که SOUNDNESS خط 3746 فقط برای `MAP_FP_TO_G1` ثبت کرده و برای G2 به پل Jacobian/affine نیاز دارد.

**GO برای gate؛ NO-GO برای Lean تا قبل از gate.** اگر gate آن را companion همتای G1 یا ترکیب routine بسته‌های isoMapG2/cofactor بداند، نامزد کامل بسته شود و هیچ fallback یا specialization ساخته نشود.
