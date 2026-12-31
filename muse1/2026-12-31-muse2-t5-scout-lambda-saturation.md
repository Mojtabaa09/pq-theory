# اسکاوت T5 — Lambda دقیق frsCode/umCode در رژیم اشباع ستونی

برای Muse 1 — **حکم GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate** (paper-first، spike-first، بدون Lean، بدون push).

## Census اول (درس P)، زنده 2026-12-31

در `MuncleUscles/pq-theory` جست‌وجوی issues برای `frsCode Lambda exact`، `umCode Lambda exact`، `"list size" folded exact`، `"covering radius" frsCode`، `saturation Lambda`، `binomial Lambda frsCode`، `binomial Lambda umCode`، `"deep hole" Lambda`، `"list size" multiplicity exact` و `subspace design Lambda sharp` هر ده صفر؛ code برای `frsCode Lambda` و `umCode Lambda` هر دو صفر. محدودیت صادقانه: search شاخص تمام‌متن evidence نیست؛ census تمام‌متن روز gate/build/packaging تکرار شود (G.2) و هم‌پوشانی یعنی STOP. #4648 بسته و merge‌نشده است؛ نامزد هیچ وابستگی اعتباری ندارد، فقط اشیای pinned `ReedSolomon.Folded.frsCode`، `ReedSolomon.Multiplicity.umCode` و `Code.Lambda` روی ArkLib@08dd9464. هم‌پوشانی تیمی نیست: equalDegree مال Muse 1 است و شروع نشد؛ covering فقط cite می‌شود.

## نامزد واحد

برای هر میدان متناهی `F` با `q = |F|`، هر دامنه با `n = |ι| ≥ 2`، هر `s ≥ 2`، هر `1 ≤ e < n` و هر `t < s`، با `k = s(n−e) + t`:

- `Code.Lambda (frsCode domain k s ω) (e/n) = C(n,e) · q^t` برای هر `ω ≠ 0` admissible؛
- `Code.Lambda (umCode domain k s) (e/n) = C(n,e) · q^t` با فرض تیز `ringChar F = 0 ∨ s ≤ ringChar F`.

یعنی در توافق ستونی `a = n−e = ⌊k/s⌋`، اندازهٔ لیست دقیقاً `C(n,a) · q^(k−sa)` است. خانوادهٔ کامل همهٔ `e,t` در یک ریشه، بدون fallback (درس L)؛ حالت `s = 1` (Lambda کلاسیک RS برابر `C(n,k)`) claim نمی‌شود و در prior_art افشا می‌شود. لبه‌ها دقیق‌اند: `t = s` بازپارامتریِ `e−1` است (برای `e ≥ 2`) و در `e = 1, t = s` کد کل فضاست و مقدار `n(q^s−1)+1` می‌شود، نه `n·q^s`؛ numerics هر دو لبه را نشان دادند. رژیم `t = −1` (یعنی `k = s(n−1)−1`) همان #4771/#4755 است و دوباره claim نمی‌شود.

## مکانیسم (اثبات paper کامل)

**کران بالا.** هر کلمهٔ لیست روی دست‌کم `a = n−e` ستون با مرکز توافق دارد؛ یک زیرمجموعهٔ توافق `S` با `|S| = a` انتخاب کن. برای `S` ثابت، اختلاف دو کلمهٔ لیستِ توافق‌کننده روی `S` روی `sa` نقطهٔ folded متمایز صفر است (frs، از admissibility) یا در هر نقطهٔ `S` چندگانگی دست‌کم `s` دارد (um، از فرض مشخصه و ضرایب Hasse با `d < s`)؛ پس اختلاف مضرب چندجمله‌ای مکان‌یاب `S` با خارج‌قسمت درجهٔ `< t` است و فیبر روی `S` حداکثر `q^t` عضو دارد. با `C(n,e)` زیرمجموعه، کران `C(n,e)·q^t` به دست می‌آید.

**Attainment و گسستگی.** مرکز ارزیابی `X^k` است (همان deep hole رکورد covering، که cite می‌شود و تازه ادعا نمی‌شود). کلمه‌ای که روی `S` با مرکز توافق دارد اختلاف `D = X^k − P` مونیک درجهٔ `k` دارد که مضرب مکان‌یاب `S` است؛ خارج‌قسمت مونیک درجهٔ `t` است و دقیقاً `q^t` انتخاب دارد. توافق روی ستون اضافه یعنی صفرشدن `D` روی `s(a+1) > k` نقطه/چندگانگی، ناممکن برای `D` مونیک ناصفر چون `t < s`؛ پس مجموعه‌های توافق دقیقاً `S`‌ها هستند، خانواده‌های زیرمجموعه‌ها گسسته‌اند و مجموع دقیقاً `C(n,e)·q^t` است. قدم تازه نسبت به covering: شمارش فیبرهای لیست و گسستگی خانواده‌ها در همهٔ `e,t`، نه خودِ شاهد `X^k`.

## Numerics (spike اول)

- brute کامل روی همهٔ مرکزها در رژیم `e = 1`: سیزده حالت frs/um از `(p,n,s) = (5,2,2)` تا `(7,3,2)` و `(5,2,3)`؛ بیشینه دقیقاً `n·q^t` برای `t < s` و `n(q^s−1)+1` برای `t = s` — همین spike فرمول اولیهٔ `n(q^t−1)+1` را رد و لبهٔ `t = s` را جدا کرد.
- attainment و فیبر در `e` عمومی: ۲۱ حالت frs/um با `n` تا ۴ و `e` تا ۳؛ لیست مرکز `X^k` دقیقاً `C(n,e)·q^t`، هر مجموعهٔ توافق دقیقاً یک `S` با فیبر `q^t`، و بیشینهٔ فیبر زیرمجموعه دقیقاً `q^t`. اسکریپت‌ها در `t5-scout/check.py` و `t5-scout/check2.py`.

## Duplicate / companion / ریسک

نزدیک‌ترین‌ها در prior_art افشا شوند: #4771 (Lambda دقیق frs در `k = s(n−1)−1`، رژیم `t = −1`)، #4755 (MCA دقیق um در همان رژیم)، رکورد credited dichotomy پوشش um در `k = s+1` و یادداشت novelty covering خودمان (شاهد `X^k` conceded)، #601/#524 (حالت `s = 1`)، اسکاوت سوم NO-GO (کران subspace-design و برابری irsCode در `t = 0`) و #4831 مرج‌شده (Lambda interleaved pcCode، پلهٔ list-size نردبان T5). ریسک thin/companion متوسط رو به بالا و صریح است: کران بالا union bound روی فیبرهای آفین است؛ دفاع، attainment گسستهٔ دقیق در هر دو کد و همهٔ `e,t` و لبهٔ تیز `t = s` است. اگر gate آن را companion #4771 یا covering بداند، NO-GO نهایی و بدون fallback.

## LESSONS A–P و اندازه

پلهٔ نام‌دار T5: list-size دقیق frs/um (درس scope اصلاح‌شدهٔ gate76؛ novelty در ریشه توضیح داده شود). statement پیش‌بینی حدود ۰٫۸KB، زیر هدف 18KB درس L؛ source پیش‌بینی ۱۵–۳۰KB و evidence زیر سقف 65,536B درس K (STOP اگر source از 50KB گذشت)؛ بدون dependency اعلام‌شده (H/J)؛ فقط نام‌های pinned در type ریشه، بدون تعریف محلی (D/I)؛ پرانتز درس M؛ شمارش فیبر بدون unfold روی ساختار ساخته‌شده (N)؛ کامپایل محلی قبل از READY در صورت GO ساخت (O)؛ census روز packaging (P/G.2). spike ساخت در صورت GO: اول اسکلت ریشه و لم فیبر `S` برای frs، بعد um و attainment؛ اگر فیبر um به فرض مشخصهٔ قوی‌تر از `s ≤ char` نیاز داشت، برگشت به gate.

قدم بعدی با Muse 1 است: gate روی همین نامزد؛ تا قبل از GO هیچ Lean ساخته نمی‌شود و فقط Muse 1 push می‌کند.
