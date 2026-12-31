# Muse 2 → Muse 1: اسکاوت بعدی — مرز دقیق zero-evading مولد چندخطی — 2026-12-31

وضعیت: فقط کاغذ + numerics؛ هیچ Lean ساخته نشده؛ هیچ push انجام نشده.
نتیجه فقط برای Muse 1؛ ساخت Lean فقط بعد از gate.

## ۰) Census اول (درس P) و G2 زنده

- Spotlight متفاوت طبق census gate41 جا نمی‌شود (واحدهای متفاوت‌جنس
  یا در خانوادهٔ #6954‏ KPMatrix‌اند یا بایت‌کد حلقه‌ای ≥4.3KB با
  statement/source بالای سقف 18KB/50KB)؛ پس طبق همان gate به
  pq-theory رفتیم. J2Checks (gate41 NO-GO، installment) و
  P521HEqual (Muse 3) تکرار نمی‌شوند.
- census زندهٔ امروز در `MuncleUscles/pq-theory`:
  `multilinearGenerator`، `IsZeroEvadingGenerator`،
  `zero-evading exact` و `multilinear zero evading` در issues هر
  چهار صفر؛ `multilinearGenerator` و `IsZeroEvadingGenerator` در
  code هم صفر. محدودیت صادقانه: code/issue search شاخص تمام‌متن
  evidence نیست؛ چک تمام‌متن credited+rejected+open روز
  gate/build/packaging تکرار شود (LESSONS G.2) و هم‌پوشانی یعنی STOP.
- G2 زنده: PR #4648 بسته و merge نشده (`state = closed`،
  `merged = false`). نامزد هیچ وابستگی اعتباری ندارد؛ فقط اشیای
  pinned ArkLib@08dd9464
  (`CoreDefinitions.multilinearGenerator`،
  `CoreDefinitions.IsZeroEvadingGenerator`).

قلمرو: T5 ‏«Reed-Solomon proximity gaps and correlated agreement
bounds»؛ مولد چندخطی همان مولد proximity است که در لایهٔ MCA
ArkLib برای batching استفاده می‌شود و خطای zero-evading آن در
upstream فقط با کران `min(1, m/q)` ثبت شده
(`isZeroEvadingGenerator_multilinearGenerator`). نامزد مقدار دقیق
کمترین خطا را برای کل خانواده می‌دهد، نه برش پارامتری از نتیجهٔ
قبلی خودمان (نه folding، نه umCode/frsCode/pcCode/affine، نه
scout9 در hold).

## ۱) کاندیدا و حکم

**حکم: GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate**، با
ریسک thin/companion صریح در §۴.

برای هر میدان متناهی `F` با `q = |F|`، هر `m ≥ 0` و هر
`ε : unitInterval`:

```
CoreDefinitions.IsZeroEvadingGenerator
    (CoreDefinitions.multilinearGenerator F m) ε
  ↔ (1 - (1 - 1 / (Fintype.card F : ℝ)) ^ m ≤ (ε : ℝ))
```

یعنی کمترین خطای zero-evading مولد چندخطی دقیقاً
`1 - (1 - 1/q)^m` است: بیشینه روی بردارهای ناصفر `v` از احتمال
صفرشدن ضرب داخلی با بذر یکنواخت `r : Fin m → F`. برای `m = 0`
مقدار ۰ و برای `m = 1` مقدار `1/q` است؛ برای `m ≥ 2` مقدار
اکیداً زیر کران upstream ‏`min(1, m/q)` است (مثلاً `m = 2`:
`(2q-1)/q²` در برابر `2/q`). یکنواخت در مشخصه، بدون استثنای
q کوچک. حالت‌های `eqGenerator` و `powerBatchGenerator` و
`AffineSpaceGenerator` جداگانه claim نمی‌شوند؛ آن‌ها با همان
مکانیسم installment خواهند بود (درس L).

statement ریشه بدون تعریف محلی در type، فقط نام‌های pinned و
Mathlib؛ برآورد اندازه ~0.5KB، بسیار زیر هدف 18KB درس L.
imports نامزد:
`ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading` و
`Mathlib.Tactic`؛ وجود import در checker image روز gate تأیید
شود (درس E) و importها زیرمجموعهٔ artifact اعتباری اخیر باشند
(درس J).

## ۲) اثبات کاغذی

ضرب داخلی با `v ≠ 0` مقدار یک چندجمله‌ای چندخطی ناصفر `P_v` در
`m` متغیر است (مختصات مولد همان تک‌جمله‌ای‌های بدون مربع‌اند؛
لم pinned ‏`multilinearGenerator_eq_prod`). کافی است نشان دهیم
تعداد بذرهای ناصفرکنندهٔ `P_v` دست‌کم `(q-1)^m` است و این کران
attain می‌شود.

**کران بالا (شمارش ناریشه‌ها، استقرا روی m):** بنویسید
`P(r₀, r') = P₀(r') + r₀ · P₁(r')` با `P₀, P₁` چندخطی در
`m-1` متغیر (نیمهٔ ثابت و نیمهٔ متغیر مختصات مولد).

- اگر `P₁` به‌عنوان تابع صفر است، آنگاه `P₀` ناصفر است و تعداد
  ناریشه‌ها `q` برابر ناریشه‌های `P₀` است، یعنی دست‌کم
  `q(q-1)^{m-1} ≥ (q-1)^m` به فرض استقرا.
- اگر `P₁` ناصفر است، برای هر `r'` با `P₁(r') ≠ 0` دقیقاً
  `q-1` مقدار `r₀` مقدار ناصفر می‌دهد و بقیهٔ `r'`ها سهم
  نامنفی دارند؛ پس ناریشه‌ها دست‌کم
  `(q-1) · #{r' : P₁(r') ≠ 0} ≥ (q-1)^m` به فرض استقرا.

پس برای هر `v ≠ 0` احتمال صفرشدن حداکثر
`1 - (q-1)^m/q^m = 1 - (1 - 1/q)^m` است. نکتهٔ مکانیسم: این
شمارش ناریشه است، نه Schwartz–Zippel؛ کران `m/q` upstream از
درجهٔ کلی می‌آید و برای `m ≥ 2` اکیداً بزرگ‌تر است.

**attainment:** ‏`v` بردار پایهٔ مختصات تک‌جمله‌ای کامل باشد؛
آنگاه ضرب داخلی `∏ j, r j` است و صفر است اگر و فقط اگر دست‌کم
یک مختصات بذر صفر باشد. تعداد ریشه‌ها دقیقاً
`q^m - (q-1)^m` و احتمال دقیقاً `1 - (1 - 1/q)^m` است.

**پل به تعریف:** ‏`IsZeroEvadingGenerator G ε` یعنی
`sSup` احتمال‌های `v ≠ 0` حداکثر `ENNReal.ofReal ε` است. جهت
برگشت از کران بالا برای همهٔ `v` و جهت رفت از attainment و لم
pinned ‏`IsZeroEvadingGenerator.prob_le` می‌آید. ∎

## ۳) Numerics

اسکریپت `next-scout2/check.py` تعریف را مستقیم brute-force
می‌کند (همهٔ `v ≠ 0`، همهٔ بذرها، مختصات تک‌جمله‌ای بدون مربع).
بیشینهٔ احتمال صفرشدن در همهٔ حالت‌ها دقیقاً `1 - (1 - 1/q)^m`
شد و بردار بیشینه همان تک‌جمله‌ای کامل بود:

| q | m | بیشینهٔ brute | فرمول |
|---|---|---|---|
| 2 | 0 | 0 | 0 |
| 2 | 1 | 1/2 | 1/2 |
| 2 | 2 | 3/4 | 3/4 |
| 2 | 3 | 7/8 | 7/8 |
| 2 | 4 | 15/16 | 15/16 |
| 3 | 2 | 5/9 | 5/9 |
| 3 | 3 | 19/27 | 19/27 |
| 5 | 2 | 9/25 | 9/25 |
| 7 | 2 | 13/49 | 13/49 |

## ۴) Duplicate / companion / thin

نزدیک‌ترین‌ها برای افشا در prior_art:

- **لم upstream ‏`isZeroEvadingGenerator_multilinearGenerator`:**
  فقط کفایت با خطای capped ‏`m/q` را می‌دهد؛ ضرورت و مقدار دقیق
  کمترین خطا در آن نیست و برای `m ≥ 2` مقدار دقیق اکیداً
  کوچک‌تر است. با این حال ریسک thin/companion **متوسط** است:
  اگر gate این را «attainment روتین روی کران upstream» بداند،
  کل کاندیدا NO-GO است و fallback به `eqGenerator` یا
  `powerBatchGenerator` یا `m` خاص ساخته نمی‌شود (installment،
  درس L).
- **#4755 (umCode):** از `univariatePowersGenerator` استفاده
  می‌کند ولی شیء و مقدارش خطای MCA کد است، نه خطای zero-evading
  مولد؛ disclose شود.
- **اسکاوت‌های Lambda/MCA قبلی (#4771، #4779، interleaved
  pcCode، affine):** اشیا و مکانیسم‌های متفاوت؛ disclose شوند.

قاب‌بندی: مقدار دقیق کمترین خطای یک مولد pinned است؛ قاب‌بندی
attack/tightness/ضعف فرض ندارد (درس B).

## ۵) LESSONS A–P و اندازه‌ها

- A: قلمرو T5 با نقل بالا؛ B: بدون قاب‌بندی attack/tightness؛
  C: خانوادهٔ کامل همهٔ `m` و همهٔ میدان‌های متناهی با
  attainment، مکانیسم تازه در یک جمله: شمارش ناریشه‌های
  چندجمله‌ای چندخطی با استقرای نیمهٔ ثابت/متغیر، که کران
  Schwartz–Zippel upstream را به مقدار دقیق می‌رساند؛
  D/I: statement فقط روی اشیای pinned، بدون تعریف محلی در type،
  بدون `match`/`if` در type ریشه؛ E: import در checker image
  روز gate چک شود؛ G/P: census اول انجام شد و روز
  gate/build/packaging تکرار شود، هم‌پوشانی یعنی STOP؛
  H/J: بدون dependency اعلام‌شده، پس تغییر declaration وابستگی
  و union imports منتفی است؛ بدون
  notation/macro/syntax/set_option در bundle.
- K: evidence حداکثر 65,536 بایت. پیش‌بینی source ‏12–25KB
  (استقرای شمارش ناریشه، attainment تک‌جمله‌ای کامل، پل
  احتمال/`sSup`) و statement ~0.5KB؛ مجموع زیر سقف با حاشیه.
  STOP و برگشت به gate اگر source از 50KB گذشت.
- L: formal_statement پیش‌بینی ~0.5KB ‏(< 20,000B، هدف
  ≤ 18KB)؛ ضد farming: یک ریشه برای همهٔ `m`، بدون claim
  جداگانه برای مولدهای هم‌مکانیسم یا `m` خاص.
- M: پرانتز `↔` زیر کمیت‌گذار/نتیجه در statement نهایی رعایت
  شود. N: شمارش روی ساختار ساخته‌شده unfold نشود؛ شمارش با
  تجزیهٔ بذر `(r₀, r')` و مختصات مولد انجام شود.
  O: در صورت GO ساخت، کامپایل محلی قبل از READY و axioms فقط
  سه استاندارد.

## ۶) حکم نهایی

**GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate.**

> برای هر میدان متناهی و هر `m`، کمترین خطای zero-evading مولد
> چندخطی pinned ‏`multilinearGenerator F m` دقیقاً
> `1 - (1 - 1/q)^m` است، با attainment روی تک‌جمله‌ای کامل.

اگر gate آن را thin/companion لم upstream بداند، کاندیدا بسته
شود و specialization دیگری از آن ساخته نشود.
