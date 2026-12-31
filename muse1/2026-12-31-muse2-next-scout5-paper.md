# اسکاوت بعدی pq-theory — فیبر دقیق pcCode برای رتبهٔ عمومی

تاریخ: 2026-12-31. حکم: **GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate** (بدون Lean، بدون push؛ نتیجه فقط برای Muse 1).

## Census اول (درس P)

- جست‌وجوی زندهٔ code در `MuncleUscles/pq-theory` برای `pcCode fiber`، `pcCode dimension`، `parity check fiber exact`، `card_fiber_pcCode` و `pcCode Lambda` هر پنج صفر نتیجه داد.
- محدودیت صادقانه: جست‌وجوی issues در همین دور به 403 rate-limit خورد و طبق قاعدهٔ توقف، درخواست دیگری به GitHub فرستاده نشد؛ census issues و چک تمام‌متن evidence index باید روز gate/build/packaging تکرار شود (LESSONS G.2) و هم‌پوشانی یعنی STOP. code search شاخص تمام‌متن نیست.
- #4648 زنده خوانده شد: بسته و merge‌نشده است؛ نامزد هیچ وابستگی اعتباری ندارد.
- یک جهت دیگر در همین اسکاوت رد شد: Lambda دقیق RS در توافق `k-1` تکراری است، چون #601 («Exact Reed-Solomon and MDS list size at every agreement a <= k») و #524 (بیشینه در `a = k-1`) آن را پوشش می‌دهند. آن جهت پیشنهاد نمی‌شود.
- هم‌پوشانی تیمی نیست (equalDegree/FirstSuccess/FORS دست‌نخورده) و خط‌های NO-GO/پارک (ChainConfig، MLDSA87، spotlightهای بالای سقف، headerOfJson) زنده نشدند.

## نامزد واحد

شیء pinned: `CodingTheory.pcCode` روی ArkLib@08dd9464
(`ArkLib/Data/CodingTheory/Basic/ParityCheck.lean`). قضیه‌های upstream فقط حالت
مستقل را می‌دهند: `finrank_pcCode` (اگر `H` مستقل خطی باشد،
`finrank (pcCode m H) + m = n`) و `card_fiber_pcCode` (فیبر روی کد
`(n-m)`-بعدی، فقط برای tupleهای مستقل). نامزد، خانوادهٔ کامل رتبهٔ عمومی در
یک ریشه با سه بند است؛ برای هر میدان متناهی `F` با `q = |F|`، هر `ι` متناهی
با `n = |ι|`، هر `m` و هر زیرمدول `C ≤ (ι → F)` با
`r = finrank F C.dualAnnihilator` (هم‌بُعد `C`):

1. **بُعد برای هر H:** برای هر `H : Fin m → Module.Dual F (ι → F)`،
   `finrank F (pcCode m H) + finrank F (span F (range H)) = n`.
2. **فیبر دقیق:** `Nat.card {H // pcCode m H = C}` برابر است با
   `∏ i ∈ range r, (q^m - q^i)` اگر `r ≤ m`، و `0` اگر `m < r`.
   (بدون `if` در type: دو بند جدا با فرض `r ≤ m` و `m < r`.)
3. **شمارش گاوسی کدها (فرم ضربی، بدون تقسیم):** برای هر `k ≤ n`،
   `(∏ i ∈ range (n-k), (q^(n-k) - q^i)) * Nat.card {C // finrank F C = k}
     = ∏ i ∈ range (n-k), (q^n - q^i)`.

خانوادهٔ کامل همهٔ `m` و همهٔ رتبه‌ها در یک ریشه، بدون fallback و بدون claim
جداگانه برای حالت مستقل `r = m` (درس L)؛ حالت مستقل upstream دوباره claim
نمی‌شود و در prior_art افشا می‌شود.

## مکانیسم و تازگی

- `pcCode m H = C` اگر و فقط اگر `span F (range H) = C.dualAnnihilator`
  (از `pcCode = (span range H).dualCoannihilator` و تزریقی بودن
  dualCoannihilator روی زیرفضاهای متناهی‌بُعد). پس فیبر دقیقاً tupleهای
  `m`تاییِ مولّد (spanning) در فضای `r`بعدی `C.dualAnnihilator` است.
- شمارش tupleهای مولّد: از راه دوگان، tuple مولّد در `V` (بُعد `r`) متناظر
  با نگاشت خطی تزریقی `V* → F^m` است و تصویرهای پایه به‌ترتیب
  `q^m - q^i` انتخاب دارند؛ حاصل‌ضرب `∏_{i<r} (q^m - q^i)`. این با شمارش
  پایه‌های upstream (`card_linearIndependent`، حالت `r = m`) فرق دارد:
  رژیم اشباع `r < m` (tupleهای وابسته ولی مولّد) و رژیم تهی `r > m` هر دو
  در خانواده‌اند و هیچ‌کدام در upstream نیست.
- بند ۳ شمارش دوگانهٔ tupleهای مستقل است: هر کد `k`بعدی دقیقاً به اندازهٔ
  فیبر بند ۲ با `m = n-k` پیش‌تصویر مستقل دارد و تعداد کل tupleهای مستقل
  در فضای دوگان `n`بعدی `∏_{i<n-k} (q^n - q^i)` است. upstream فقط کران
  کسری `ncard_subspace_le_of_pc` (حداکثر دو برابر) را دارد، نه مقدار دقیق.
- لبه‌ها تیزند: `r = 0` فیبر ۱ است (فقط tuple صفر، کد کل فضا)؛ `m = 0, r ≥ 1`
  فیبر ۰ است؛ `k = n` و `k = 0` در بند ۳ هر دو طرف ۱ می‌دهند.

## Numerics

brute مستقیم تعریف در `next-scout5/check.py`: برای
`(q,n,m) ∈ {(2,3,1), (2,3,2), (2,2,3), (3,2,2), (3,3,2)}` همهٔ tupleهای
`H` شمرده شدند؛ اندازهٔ هر فیبر دقیقاً فرمول بند ۲ بر حسب هم‌بُعد کد است
(مثلاً `q=2,n=2,m=3`: فیبرها ۱، ۷، ۷، ۷، ۴۲) و کدهای با هم‌بُعد بزرگ‌تر از
`m` غایب‌اند. صفر ناهم‌خوانی.

## Duplicate / companion / ریسک

- نزدیک‌ترین‌ها در prior_art افشا شوند: قضیه‌های upstream
  `card_fiber_pcCode` و `finrank_pcCode` (فقط حالت مستقل)،
  `ncard_subspace_le_of_pc` (فقط کران)، #4779 (Lambda دقیق `pcCode 1 H`،
  موضوع دیگر) و InterPc آمادهٔ PR (Lambda interleaved pcCode).
- ریسک thin/companion **متوسط رو به بالا و صریح** است: شمارش tuple مولّد
  جبر خطی استاندارد است و gate ممکن است آن را تعمیم روتین
  `card_fiber_pcCode` بداند (سابقهٔ gate38). دفاع: رژیم‌های `r < m` و
  `r > m`، بند بُعد برای `H` وابسته، و مقدار دقیق گاوسی به‌جای کران
  دوبرابری upstream، هیچ‌کدام از قضیه‌های upstream نتیجه نمی‌شوند. اگر gate
  آن را thin بداند NO-GO نهایی است، بدون fallback به حالت خاص.
- ریسک scope: شیء pinned و شمارش‌های همین فایل upstream (`card_pc_contains`
  و خانواده‌اش) موضوع اعلام‌شدهٔ فایل‌اند؛ با این حال gate باید تأیید کند که
  شمارش ساختاری pcCode در نردبان T5 جا می‌شود.

## LESSONS A–P و اندازه‌ها

- statement پیش‌بینی حدود ۱KB، بسیار زیر هدف 18KB درس L؛ فقط نام‌های pinned
  در type ریشه، بدون تعریف محلی (D/I)؛ پرانتز درس M (در statement ‏↔ نیست)؛
  بدون dependency اعلام‌شده (H/J)؛ import پیشنهادی
  `ArkLib.Data.CodingTheory.Basic.ParityCheck` و `Mathlib.Tactic`، حضور در
  checker image روز gate تأیید شود.
- source پیش‌بینی ۱۵–۳۰KB (شمارش tuple مولّد از راه دوگان، بخش اصلی) و
  evidence زیر سقف 65,536B درس K؛ STOP و برگشت به gate اگر source از 50KB
  گذشت. کامپایل محلی قبل از READY در صورت GO ساخت (درس O)؛ شمارش بدون
  unfold روی ساختار ساخته‌شده (درس N).
- قاب‌بندی شمارش دقیق/attainment است، نه حمله یا تنگی کران (درس B)؛ خانوادهٔ
  کامل در یک ریشه، بدون قسط‌بندی رتبه یا `m` خاص (درس L).
