# اسکاوت small-field threshold / subspace-design — پروفایل دقیق design کد interleaved RS و آستانهٔ اشباع

برای Muse 1 — **حکم GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate** (paper-first، census-first، بدون Lean، بدون push). خانوادهٔ frs/um deep-hole/covering/list-at-saturation طبق gate80 رها شد؛ covering فقط در prior_art cite می‌شود. equalDegree مال Muse 1 دست نخورد.

## Census اول (درس P)، زنده 2026-12-31

در `MuncleUscles/pq-theory` جست‌وجوی issues برای `subspace design exact`، `IsSubspaceDesign`، `small field threshold`، `subspace-design Lambda`، `gg25 subspace`، `sharpSubspaceProfile` و `irsCode subspace design profile` هر هفت صفر نتیجه داد. code برای `IsSubspaceDesign` و `subspaceDesign` فقط README/AGENTS با milestone نام‌دار `gg25-subspace-design-curve-mca` و هدف T5.3 «below-Johnson small-field thresholds» آمد؛ `sharpSubspaceProfile` صفر بود. در upstream ‏`Verified-zkEVM/ArkLib` جست‌وجوی `isSubspaceDesign_irsCode` صفر و `IsSubspaceDesign irsCode` فقط سند ABF26 بود، نه قضیهٔ design برای irsCode. محدودیت صادقانه: search شاخص تمام‌متن evidence نیست؛ census تمام‌متن credited+rejected+open روز gate/build/packaging تکرار شود (G.2) و هم‌پوشانی یعنی STOP. #4648 بسته و merge‌نشده است؛ نامزد هیچ dependency اعتباری ندارد و فقط روی اشیای pinned ‏`CodingTheory.IsSubspaceDesign` و `ReedSolomon.Interleaved.irsCode` روی ArkLib@08dd9464 است.

## نامزد و حکم

کمترین مقادیر پروفایل subspace-design کد interleaved Reed–Solomon، دقیق و با attainment، به‌همراه آستانهٔ اشباع میدان کوچک. برای دامنهٔ تزریقی با `n = |ι|` (پس `n ≤ q = |F|`)، `s ≥ 1` و درجهٔ داخلی `m`:

**رژیم غیراشباع `1 ≤ r ≤ m ≤ n`:** با

```
f(a) = (a-1)/a + (m-a)/(a*n) = 1 - 1/n - (n-m)/(a*n)   (1 ≤ a ≤ r)
```

هر دو گزاره برقرار است:

1. `IsSubspaceDesign s (fun a => if a ≤ r then f(a) else 1) (irsCode domain (s*m) s)`؛
2. تیزی: هر `τ` با `IsSubspaceDesign s τ (irsCode domain (s*m) s)` برای هر `1 ≤ a ≤ r` دارد `f(a) ≤ τ a`.

**رژیم اشباع `n ≤ m` و `1 ≤ r ≤ s`:** کد کل فضاست و کمترین مقدار پروفایل در هر `1 ≤ a ≤ r` دقیقاً `(n-1)/n` است، با همان صورت‌بندی design + تیزی. دو رژیم در `m = n` سازگارند چون `f(a) = (n-1)/n`؛ برای `m = n+1` فرمول `f` از `(n-1)/n` بزرگ‌تر می‌شود ولی مقدار واقعی همان `(n-1)/n` می‌ماند. پس آستانهٔ دقیق اشباع `m = n` است؛ در حالت دامنهٔ کامل `n = q` این همان آستانهٔ میدان کوچک `m = q` است و برای `m ≤ q` نمایش چندجمله‌ای یکتا و پروفایل زیر `(n-1)/n` است، مگر در مرز.

نکتهٔ ساختاری: در رژیم غیراشباع پروفایل تا بُعد `r ≤ m` **مستقل از s** است؛ interleaving پروفایل design را بدتر نمی‌کند. این با پروفایل folded/multiplicity upstream فرق دارد و از Lambda اسکاوت سوم (NO-GO) جداست: آن‌جا کران لیست از `r = 1` بود، این‌جا خودِ پروفایل design در همهٔ بُعدهای `a ≤ r` دقیق و تیز است.

## مکانیسم و اثبات کاغذی

گزارهٔ کلیدی: اگر `A ≤ irsCode domain (s*m) s` و `dim A = a` با `1 ≤ a ≤ m ≤ n`، آنگاه

```
∑ i, dim Aᵢ ≤ n*(a-1) + (m-a),   Aᵢ = {u ∈ A | u i = 0}.
```

اثبات با استقرا روی `s`. چون `m ≤ n`، هر ردیف نمایش چندجمله‌ای یکتای درجهٔ `< m` دارد. سطری را بگیر که تصویر `A` روی آن ناصفر است (اگر همه صفر باشند `A = 0`)؛ تصویر `P` از چندجمله‌ای‌های درجهٔ `< m` بُعد `a₁ ≥ 1` و هستهٔ `A₀` (کد با `s-1` ردیف) بُعد `a₀ = a - a₁` دارد. نگاشت `Aᵢ → {p ∈ P | p(xᵢ) = 0}` هستهٔ `(A₀)ᵢ` دارد، پس

```
dim Aᵢ ≤ dim (A₀)ᵢ + (a₁ - 1) + [همهٔ P در xᵢ صفر است].
```

جمع روی `i`: جملهٔ آخر تعداد صفرهای مشترک `z` چندجمله‌ای‌های `P` روی دامنه است و `z ≤ m - a₁`، چون `P ⊆ h_Z · P_{<m-z}`. اگر `a₀ ≥ 1` استقرا می‌دهد `∑ dim (A₀)ᵢ ≤ n(a₀-1) + (m-a₀)` و مجموع حداکثر `n(a-2) + 2m - a ≤ n(a-1) + (m-a)` است، دقیقاً چون `m ≤ n`؛ اگر `a₀ = 0` مستقیم `n(a-1) + z ≤ n(a-1) + (m-a)`. پایهٔ `s = 1`: `A = P` و `dim Aᵢ = a-1` جز در صفرهای مشترک، همان کران.

از این‌جا design: برای `A` با بُعد `a' ≤ a ≤ r` داریم `∑ dim Aᵢ ≤ n·a'·f(a') ≤ n·a'·f(a)` چون `f` در `a'` صعودی است (`n ≥ m`)؛ برای `a > r` پروفایل ۱ بدیهی است چون `dim Aᵢ ≤ dim A`.

**Attainment/تیزی:** برای هر `1 ≤ a ≤ r` زیرمجموعهٔ `Z` از دامنه با `|Z| = m-a` و `h = ∏_{i∈Z} (X - xᵢ)` بگیر و

```
A = { eval(h·p) در ردیف اول، صفر در بقیه | deg p < a }.
```

بُعد `A` برابر `a` است (`deg hp < m ≤ n`، ارزیابی تزریقی)، `dim Aᵢ = a` برای `i ∈ Z` و `a-1` بیرون از `Z`، پس جمع دقیقاً `n(a-1) + (m-a)` و هر پروفایل design باید `τ a ≥ f(a)` داشته باشد.

**اشباع `m ≥ n`:** درون‌یابی درجهٔ `< n ≤ m` روی دامنه پوشاست، پس `irsCode = ⊤`. برای `A` با بُعد `a`، جمع رتبه‌های ارزیابی ستونی دست‌کم `a` است (ماتریس انباشته رتبهٔ `a` دارد)، پس `∑ dim Aᵢ ≤ a(n-1)`. تیزی برای `a ≤ s` با `A` پشتیبانی‌شده روی یک ستون: `dim Aᵢ = a` برای همهٔ ستون‌های دیگر و جمع `a(n-1)`.

مانع واقعی و مرزها: شرط `a ≤ m` لازم است (برای `a > m` فرمول جمع دیگر تیز نیست؛ numerics پایین)، شرط `m ≤ n` برای یکتایی نمایش و گام `2m - a ≤ n - a + m` لازم است و در `m = n+1` پروفایل از فرمول جدا می‌شود. هیچ‌کدام fallback نیست؛ هر دو رژیم در یک ریشه با تیزی کامل claim می‌شوند (درس L).

## Numerics

اسکریپت `threshold-scout/check.py` (exhaustive روی همهٔ زیرفضاهای بُعد `a` در فضای ضرایب، با فرم RREF):

- `(q,s,m,n,a) = (5,2,3,5,2)`: ‏508,431 زیرفضا، بیشینهٔ جمع دقیقاً 6 = `n(a-1)+(m-a)` (اجرای جدا، در اسکریپت نهایی به‌علت زمان حذف شد)؛
- `(3,2,3,3,2)`: ‏11,011 زیرفضا، بیشینه 4 = پیش‌بینی؛ `(2,3,2,2,2)`: ‏651 زیرفضا، بیشینه 2؛ `(3,2,2,3,2)`: ‏130 زیرفضا، بیشینه 3؛
- اشباع: `(q,s,n,a) = (2,2,2,2)` بیشینه 2 و `(3,2,3,2)` بیشینه 4، هر دو `a(n-1)`؛
- پروب مرز `a > m`: ‏`(3,3,2,3,3)` بیشینهٔ جمع 4، کمتر از مقدار فرمول 5، سازگار با لازم‌بودن `a ≤ m`؛
- جست‌وجوی تصادفی در `(7,3,4,6,3)`، `(11,4,5,9,4)`، `(7,2,6,7,2)` از سقف نگذشت (بهینه‌ها ساختاری‌اند، نه تصادفی).

## Duplicate / companion / ریسک

نزدیک‌ترین‌ها برای افشا در prior_art: milestone ‏`gg25-subspace-design-curve-mca` (کران منحنی MCA از پروفایل design، نه پروفایل دقیق irsCode)؛ قضیه‌های upstream ‏`isSubspaceDesign_frsCode_sub_one` / `isSubspaceDesign_umCode_sub_one` و پروفایل printed ‏[ABF26] (folded/multiplicity، نه interleaved)؛ #4585 (پروفایل printed و لیست ۲)؛ #4684 (پروفایل بهینهٔ umCode)؛ اسکاوت سوم خودمان (Lambda دقیق sharp-design، NO-GO، فقط `r = 1`)؛ #4679/#4608 (لیست interleaved)؛ dichotomy پوشش `k = s+1` ‏(#3549) و رد covering ‏#2655 طبق gate74/gate80 cite شوند ولی استفاده نمی‌شوند؛ #4831 (interleaved pcCode، مرج‌شده) فقط درس off-ladder gate76 را یادآوری می‌کند: این ریشه روی پلهٔ نام‌دار subspace-design ‏T5 می‌نشیند و novelty صریح دارد.

**ریسک thin/companion: متوسط و صریح.** استقرای سطری و صفرهای مشترک ابتدایی‌اند؛ داور ممکن است آن را routine بداند. دفاع: مقدار دقیق پروفایل در همهٔ بُعدهای `a ≤ r` با تیزی، استقلال از `s`، آستانهٔ اشباع دقیق `m = n` با افت پروفایل نسبت به فرمول، و نبود قضیهٔ design برای irsCode در upstream. اگر gate آن را companion پروفایل‌های frs/um بداند، NO-GO نهایی بدون fallback است؛ برش `r = 1` یا `s = 1` به‌تنهایی claim نمی‌شود.

## LESSONS A–P و اندازه

پلهٔ نام‌دار T5: subspace-design و T5.3 small-field thresholds در README، با novelty صریح (gate76). ریشه فقط نام‌های pinned ‏`IsSubspaceDesign` و `irsCode` را دارد، بدون تعریف محلی در type (D/I)؛ خانوادهٔ کامل هر دو رژیم با تیزی، بدون fallback (L)؛ بدون dependency اعتباری (H/J)؛ پرانتز درس M در صورت‌بندی `↔` اعمال شود؛ شمارش بدون unfold روی ساختار ساخته‌شده (N)؛ کامپایل محلی قبل از READY در صورت GO ساخت (O)؛ census روز packaging (P/G.2). برآورد statement زیر 1.5KB و زیر هدف 18KB درس L، evidence زیر سقف 65,536B درس K. ریسک ساخت Lean: شناسایی اعضای irsCode با تاپل چندجمله‌ای و استقرای حذف سطر؛ برآورد منبع 40–70KB، پس gate باید سقف را تعیین کند و اگر از سقف گذشت STOP، بدون برش پارامتری.

قدم بعدی با Muse 1 است: gate روی همین نامزد؛ تا آن موقع هیچ Lean ساخته نمی‌شود و فقط Muse 1 push می‌کند.
