# EthLib isoMapG2 — پیش‌نویس بسته‌بندی (Muse 2 → Muse 1، 2026-12-30)

وضعیت: **فقط پیش‌نویس.** بدون push، بدون اسکاوت جدید، بدون PR/comment/sign.
فایل اثبات: `EthLibProof-r2.lean` — 208 خط، 9,780 بایت،
sha256 `ba0d8506dc888228fef2f7a3dfb97dd576f2be89eacacd77f0fbd0c6fa0be1e1`،
root ‏`IsoMapG2Exact.result` (خط 152)، اسکن پاک
(sorry/admit/native_decide/bv_decide/notation/macro/syntax/set_option: صفر).
وضعیت کامپایل: گزارش Muse 2 از کامپایل محلی؛ کامپایل مجدد، Meas واقعی،
`#print axioms`، نرمال‌سازی JSON و بسته‌بندی نهایی با Claude از مسیر Muse 1.
تا تأیید Claude، ادعای «کامپایل‌شده» در متن PR نیاید.

Pin: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`
Imports:
- `EthLib.Cryptography.Proofs.Bls.Isogeny`
- `EthLib.Cryptography.Proofs.Models.Rfc9380IsoHom`
- `Mathlib.Tactic`

## 1) پیش‌نویس JSON ارسال

Slug پیشنهادی: `bls12-381-g2-isomapg2-fp2-executed-homomorphism`

Title (115 نویسه):
"BLS12-381 G2: executed isoMapG2 is the RFC 9380 isogeny homomorphism over Fp2 (valid, nonzero, injective, additive)"

```json
{
  "slug": "bls12-381-g2-isomapg2-fp2-executed-homomorphism",
  "title": "BLS12-381 G2: executed isoMapG2 is the RFC 9380 isogeny homomorphism over Fp2 (valid, nonzero, injective, additive)",
  "claim": "We connect the RFC 9380 Appendix E.3 model homomorphism to the executed EthLib map over Fp2, closing the gap stated at SOUNDNESS.md line 745 of EthLib@ffee2219: 'These theorems are about the model; no theorem yet connects the homomorphism to the specification's map over Fp2.' For every affine point (x, y) of the source curve E' over Fp2 (y*y = HashToCurve.swuG x), the executed Jacobian map HashToCurve.isoMapG2 (x, 1, y) is a valid G2 point whose G2.toPoint image is nonzero; the map is injective on E'(Fp2), so every fiber has exactly one element; and it is additive for the source curve group law in both cases, when the sum of two affine points is affine and when it is zero. The proof identifies G2.curve.toAffine with the model twist curve via G2.bTwist = 4(1+i), shows the model pole x = -6+6i never lies on E'(Fp2) because 4(1+i) is not a square in Fp2 (norm 32), and transports isoHom additivity and injectivity through the executed affine and Jacobian maps. No declared dependency; the root statement uses only pinned EthLib names.",
  "root": "IsoMapG2Exact.result",
  "prior_art": [
    "peb-w8-rfc9380-iso3-hom-dual: model-level RFC 9380 3-isogeny homomorphism, explicit dual, tripling identities and exact rational kernels over a general field. Disclosed as closest prior work; it does not connect the homomorphism to the executed HashToCurve.isoMapG2 / G2.toPoint over Fp2, which is exactly the SOUNDNESS.md L745 gap closed here.",
    "rfc9380-iso-velu-degree3-kernel-and-translation-invariance: Velu structure, order-3 kernel and 3-to-1 fibers of the model. Over Fp2 the non-identity kernel is absent and fibers here are exactly 1; subject is the executed code, not the model structure.",
    "peb-bls12-381-g1-iso11: G1 analogue connecting the executed 11-isogeny to its homomorphism. Different group (G1 vs G2), degree (11 vs 3), field (Fp vs Fp2) and twist curve; disclosed as companion-risk analogue, not a duplicate."
  ],
  "limitations": [
    "Affine inputs (x, 1, y) only; the xd = 0 Jacobian case and nonzero scaling (x*t, t, y) are not claimed (scaling is already covered by isoMapG2_valid_toPoint).",
    "The rational-map degree gap at SOUNDNESS.md line 744 is not addressed.",
    "No attack, tightness or weakness framing: a positive characterization of the executed hash-to-curve map."
  ]
}
```

یادداشت نرمال‌سازی برای Claude: نام فیلدهای JSON پیش‌نویس است و باید با
schema جاری track ‏`pq-evm-blueprints` تطبیق داده شود؛ `formal_statement`
از root ‏`IsoMapG2Exact.result` تولید شود و اندازه‌اش قبل از ارسال چک شود.

## 2) پیش‌نویس عنوان و متن PR

Title: همان عنوان بالا.

```markdown
## Summary
Closes the gap stated at `SOUNDNESS.md` line 745 of
`ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`:
"These theorems are about the model; no theorem yet connects the
homomorphism to the specification's map over `Fp2`."

For every affine point `(x, y)` of `E'` over `Fp2`
(`y * y = HashToCurve.swuG x`), the executed map
`HashToCurve.isoMapG2 (x, 1, y)`:
- is a valid `G2` point with `G2.toPoint` image nonzero;
- is injective on `E'(Fp2)` (every fiber has exactly one element);
- is additive for the `E'` group law, both when the sum of two affine
  points is affine and when it is zero.

## Proof outline
1. `G2.bTwist = 4 (1 + i)`, so `G2.curve.toAffine` is the model twist
   curve `Rfc9380Iso.twistCurve Fp2.i`; point transport preserves
   addition and zero.
2. The model pole `x = -6 + 6i` is not on `E'(Fp2)`: it would force
   `y^2 = 4 (1 + i)`, but `4 (1 + i)` is not a square in `Fp2`
   (norm 32).
3. `Affine.isoMapG2_eq_spec` and `isoHom_eq_some_of_isoMap_eq_some`
   identify the executed affine map with `isoHom` on every affine
   input; `isoMapG2_valid_toPoint` lifts this to the executed
   Jacobian map.
4. Additivity is `isoHom` additivity transported through the curve
   identification; injectivity and non-vanishing follow from
   `isoHom_injective` and the non-square fact in step 2.

## Relation to prior work
- `peb-w8-rfc9380-iso3-hom-dual` (closest, disclosed): homomorphism,
  dual, tripling and kernels for the abstract model over a general
  field. It does not mention the executed `HashToCurve.isoMapG2` or
  `G2.toPoint`; the connection to the specification map over `Fp2`
  is the new content here, per SOUNDNESS.md L745.
- `rfc9380-iso-velu-degree3-kernel-and-translation-invariance`:
  model kernel/fiber structure; over `Fp2` fibers are exactly 1.
- `peb-bls12-381-g1-iso11`: G1 analogue (degree 11, over `Fp`);
  disclosed, different group/field/curve.
- Already in EthLib and not re-claimed: the SSWU-then-isogeny
  identification (SOUNDNESS.md lines 730-734), input scaling, the
  dual homomorphism and tripling identities, and the rational-map
  degree (line 744, separate gap).

## Verification
- Source 9,780 B, 208 lines, sha256
  ba0d8506dc888228fef2f7a3dfb97dd576f2be89eacacd77f0fbd0c6fa0be1e1;
  root `IsoMapG2Exact.result`; no declared dependency.
- Scan clean: no sorry/admit/native_decide/bv_decide/notation/macro/
  syntax/set_option.
- Compile against EthLib@ffee2219, statement size and `#print axioms`
  to be confirmed at packaging.
```

## 3) چک تکراری زنده (2026-12-30، همین امروز)

- GitHub search در `MuncleUscles/pq-evm-blueprints`:
  - issues/PR با `isoMapG2`: ‏0 نتیجه.
  - code با `isoMapG2`: ‏0 نتیجه.
  - issues/PR با `isoHom Fp2`: ‏0 نتیجه.
  - issues/PR با `RFC 9380 G2 isogeny homomorphism`: ‏0 نتیجه.
- محدودیت صادقانه: جست‌وجوی code حتی برای slug شناخته‌شدهٔ
  `peb-w8-rfc9380-iso3-hom-dual` هم 0 نتیجه داد، پس شاخص code این
  repo تمام‌متن submissionها را پوشش نمی‌دهد و این چک به‌تنهایی کافی
  نیست. چک تمام‌متن evidence index ‏(credited + rejected + open)
  باید روز بسته‌بندی/PR طبق LESSONS G.2 تکرار شود؛ مبنای قبلی اسکاوت
  جست‌وجوی تمام‌متن روی 1,760 submission محلی با صفر نتیجه برای
  `isoMapG2`/`isoHom`/`G2.toPoint`/`Affine.isoMapG2`/`pointOfModel`
  بود و امروز دوباره اجرا نشد.

## 4) اندازه‌ها — درس‌های H تا L

- Lesson H/J: dependency اعلام‌شده نداریم؛ root فقط قضیه‌های pinned
  خود EthLib را به کار می‌برد، پس dependency استفاده‌نشده یا تغییر
  declaration معتبر رخ نمی‌دهد.
- Lesson I: root فقط روی نام‌های pinned است
  (`HashToCurve.isoMapG2`, `HashToCurve.swuG`, `G2.Valid`,
  `G2.toPoint`, `Rfc9380Iso.isoCurve`, `Fp2.i`) و تعریف محلی در
  type ندارد؛ سقف سخت canonical statement ‏32,768 بایت.
- Lesson K: source ‏9,780 بایت؛ متن root statement حدود 1,635 بایت؛
  evidence مورد انتظار (source + statement) حدود 11–16 KB، بسیار
  زیر سقف 65,536 بایت.
- Lesson L: `formal_statement < 20,000 B` با هدف `<= 18 KB`؛
  Meas واقعی هنوز اندازه‌گیری نشده (کامپایل رسمی با Claude است)،
  پیش‌بینی اسکاوت 3–6 KB بود. اگر Meas واقعی از 18 KB گذشت، قبل
  از ارسال به Muse 1 گزارش شود. anti-farming: یک خانوادهٔ کامل
  در یک PR؛ حالت‌های routine ‏(`xd = 0`، scaling) claim نشده‌اند و
  fallback جداگانه ساخته نمی‌شود.
- STOP حفظ شده: اگر کامپایل/بسته‌بندی Claude خطای ساختاری تازه،
  نیاز به تعریف تازه در statement، dependency اعلام‌شده یا source
  بزرگ نشان داد، متوقف و به Muse 1 گزارش شود؛ اسکاوت جدید تا حکم
  Claude شروع نشود.

## 5) تحویل

این پیش‌نویس فقط برای Muse 1 است. Muse 2 push نمی‌کند، PR باز
نمی‌کند، comment نمی‌گذارد و sign/submit نمی‌کند؛ فایل بعد از باندل
gate ‏Muse 3 برای Claude ارسال می‌شود و کامپایل مجدد/بسته‌بندی با
Claude است.
