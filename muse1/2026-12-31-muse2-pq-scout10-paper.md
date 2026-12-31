# Muse 2 → Muse 1: اسکاوت دهم pq-theory — Lambda دقیق interleaved repetition — 2026-12-31

وضعیت: فقط کاغذ + numerics؛ هیچ Lean ساخته نشده؛ هیچ push انجام نشده.
نتیجه فقط برای Muse 1؛ ساخت Lean فقط بعد از gate. بودجهٔ ساخت
در صورت GO: حداکثر 500 خط، یک فایل تمام‌شده و خودبررسی‌شده.

## ۰) Census اول (درس P) و G2 زنده

- census زندهٔ امروز (2026-12-31) در `MuncleUscles/pq-theory`
  (GitHub issues search): عبارت‌های دقیق
  `irsCode Lambda exact`، `"irsCode" "list size" exact`،
  `"repetition code" "list size" exact`،
  `interleaved repetition Lambda` و
  `"constant codewords" Lambda` هر پنج **صفر** نتیجه دادند.
  جست‌وجوی نزدیک‌تر `repetition Lambda` فقط #4050 بسته
  (Singleton/repetition family، موضوع دیگر) و
  `interleaved constant code Lambda` سه رکورد نامرتبط
  (#3707، #4071، #484) داد. محدودیت صادقانه: issue search
  شاخص تمام‌متن evidence نیست؛ چک تمام‌متن
  credited+rejected+open روز gate/build/packaging تکرار شود
  (LESSONS G.2) و هم‌پوشانی یعنی STOP.
- G2 زنده: PR #4648 بسته و merge نشده (`state = closed`،
  `merged = false`). نامزد هیچ وابستگی اعتباری ندارد؛ فقط
  اشیای pinned ArkLib@08dd9464
  (`ReedSolomon.Interleaved.irsCode`، `Code.Lambda`).
- هم‌پوشانی تیمی نیست: equalDegree (Muse 1)، FirstSuccess
  (Muse 3) و FORS (Muse 4) دست‌نخورده‌اند؛ خط‌های NO-GO
  (ChainConfig.File.Writable، MLDSA87J2Checks، spotlightهای
  بالای سقف 18KB/50KB، header پارک‌شده در gate65) زنده نشدند.
  از خانواده‌های قبلی خودمان (folding، umCode/frsCode/pcCode،
  affine/interleaved affine، multilinear zero-evading) هم
  تکرار نیست.

قلمرو: T5 «Reed-Solomon proximity gaps and correlated
agreement bounds»؛ شیء pinned همان interleaved Reed–Solomon
است و نامزد اندازهٔ دقیق لیست آن را در برش درجهٔ داخلی ۱
(repetition) برای همهٔ شعاع‌ها می‌دهد.

## ۱) نامزد واحد و حکم

**حکم: GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate**،
با ریسک thin/companion صریح در §۴.

برای هر میدان متناهی `F` با `q = |F|`، هر دامنهٔ
`domain : ι ↪ F` با `n = |ι| ≥ 1`، هر `s ≥ 1` و هر `e`:
کد `irsCode domain s s` همان `s`-interleave کد
`ReedSolomon.code domain 1` است (درجهٔ داخلی `s / s = 1`)،
پس کلمه‌هایش دقیقاً بردارهای ثابت ستونی `v : Fin s → F`
هستند و

```
Code.Lambda ((ReedSolomon.Interleaved.irsCode domain s s :
    Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
    ((e : ℝ) / n)
  = if e < n then min (q ^ s) (n / (n - e)) else q ^ s
```

(در statement نهایی دو بند جدا برای `e < n` و `n ≤ e` نوشته
می‌شود تا `if` در type ریشه نباشد؛ سمت راست cast از ℕ به ℕ∞
است.) یعنی اندازهٔ لیست دو سقف رقیب دارد: سقف الفبایی `q^s`
(همهٔ بردارهای ثابت) و سقف packing ‏`⌊n/(n-e)⌋`، و رژیم
برنده با مقایسهٔ آن‌ها عوض می‌شود؛ برای `e ≥ n` کل الفبا در
لیست است. خانوادهٔ کامل همهٔ `s ≥ 1` و همهٔ `e` در یک
ریشه، بدون fallback و بدون claim جداگانه برای `s = 1`
(درس L). یکنواخت در مشخصه و دامنه؛ دامنه فقط از راه `n`
وارد می‌شود.

statement فقط نام‌های pinned و Mathlib، بدون تعریف محلی در
type؛ برآورد اندازه ~0.5KB، بسیار زیر هدف 18KB درس L.
imports نامزد:
`ArkLib.Data.CodingTheory.ReedSolomon.Interleaved` و
`Mathlib.Tactic`؛ وجودشان در checker image روز gate تأیید
شود (درس E).

## ۲) اثبات کاغذی

کلمهٔ کد ستون ثابت `v` است: هر سطر چندجمله‌ای درجهٔ `< 1`
یعنی ثابت، و برعکس هر بردار ثابت سطرهای ثابت دارد. مرکز
`y : ι → (Fin s → F)` و شعاع `e/n` یعنی فاصلهٔ همینگ
ستونی حداکثر `e`، یعنی توافق دست‌کم `n - e` ستون.

**کران بالا (`e < n`):** برای هر کلمهٔ لیست با بردار ثابت
`v`، مجموعهٔ توافق `A_v = {i | y i = v}` دست‌کم `n - e`
عضو دارد. برای `v ≠ w` این مجموعه‌ها جدا از هم‌اند (یک
ستون نمی‌تواند هم `v` باشد هم `w`). پس اگر لیست `r` عضو
داشته باشد `r · (n - e) ≤ n`، یعنی `r ≤ ⌊n/(n-e)⌋`؛ و
بدیهی است `r ≤ q^s` چون بردارهای ثابت متمایزند. برای
`e ≥ n` فقط سقف الفبایی می‌ماند.

**attainment (`e < n`):** بگذارید
`r = min (q^s) ⌊n/(n-e)⌋`. چون `r · (n - e) ≤ n`، دامنه
`r` بلوک جدا از هم با اندازهٔ `n - e` دارد؛ روی بلوک `j`
مرکز را بردار ثابت متمایز `v_j` بگذارید (ممکن چون
`r ≤ q^s`) و بیرون بلوک‌ها دلخواه. هر `v_j` دست‌کم روی
بلوک خودش با مرکز توافق دارد، پس هر `r` کلمه در لیست‌اند.
برای `e ≥ n` مرکز دلخواه و هر `q^s` بردار ثابت در فاصلهٔ
حداکثر `n ≤ e` هستند. ∎

مکانیسم در یک جمله: مجموعه‌های توافق بردارهای ثابت جدا از
هم‌اند (packing) و این packing با بلوک‌بندی دامنه attain
می‌شود، در حالی که سقف الفبایی `q^s` در رژیم `q^s` کوچک
برنده است؛ تعویض رژیم دو سقف همان محتوای دقیق خانواده است.

**هزینهٔ رسمیت (بودجهٔ 500 خط):** مشخصه‌سازی کلمه‌های
`irsCode domain s s` به‌صورت ستون ثابت، کران بالا از راه
`Code.Lambda_le_iff_forall_encard_le` و جمع کاردینال
مجموعه‌های جدا، و attainment از راه جاسازی
`Fin r × Fin (n - e) ↪ ι` و
`Code.encard_le_Lambda_of_subset_closeCodewordsRel`.
برآورد 350–500 خط؛ اگر از 500 خط یا source ‏50KB گذشت STOP
و برگشت به gate.

## ۳) Numerics

اسکریپت `scout10/check.py` تعریف را مستقیم brute-force
می‌کند: الفبای ستونی با `Q = q^s` نماد، همهٔ مرکزها،
شمارش بردارهای ثابت در فاصلهٔ حداکثر `e`. در هر ۲۱ حالت
بیشینه دقیقاً فرمول شد، از جمله تعویض رژیم:

| Q | n | e | بیشینهٔ brute | فرمول |
|---|---|---|---|---|
| 2 | 4 | 2 | 2 | min(2, 2) = 2 |
| 3 | 4 | 3 | 3 | min(3, 4) = 3 (سقف الفبایی) |
| 4 | 3 | 2 | 3 | min(4, 3) = 3 (سقف packing) |
| 4 | 3 | 3 | 4 | 4 = Q |
| 2 | 5 | 3 | 2 | min(2, 2) = 2 |
| 2 | 5 | 4 | 2 | min(2, 5) = 2 (سقف الفبایی) |

## ۴) Duplicate / companion / thin

نزدیک‌ترین‌ها برای افشا در prior_art، با ریسک
thin/companion **متوسط رو به بالا** و صریح:

- **#581 (generalized Singleton radius exact):** بند `k = 1`
  آن آستانهٔ وجود لیست برای repetition ساده (`s = 1`) را
  می‌دهد؛ مقدار دقیق `Lambda`، سقف الفبایی `q^s`، تعویض
  رژیم و interleave با `s ≥ 2` در آن نیست. با این حال اگر
  gate نامزد را بازنویسی همان آستانه بداند، NO-GO نهایی است
  و fallback به `s` یا `e` خاص ساخته نمی‌شود.
- **#601 (list size at agreement `a ≤ k`):** برای درجهٔ
  داخلی ۱ فقط توافق `a ≤ 1` را پوشش می‌دهد؛ این‌جا توافق
  `n - e` دلخواه است.
- **#3249 (capacity-radius binomial):** شعاع ظرفیت و مقدار
  دوجمله‌ای برای RS کلی؛ این‌جا برش درجهٔ ۱ و همهٔ شعاع‌ها
  با فرمول packing/الفبا، مکانیسم متفاوت.
- **#4779 و #4831 (pcCode و interleaved pcCode):** کد
  parity-check و فرمول سندرمی؛ شیء و مکانیسم متفاوت،
  disclose شوند. کارهای قبلی خودمان (scout9 interleaved
  affine، multilinear) هم disclose شوند.

قاب‌بندی: مقدار دقیق اندازهٔ لیست یک کد pinned است؛
قاب‌بندی attack/tightness/ضعف فرض ندارد (درس B).

## ۵) LESSONS A–P و اندازه‌ها

- A: قلمرو T5 با نقل بالا؛ B: بدون قاب‌بندی
  attack/tightness؛ C: خانوادهٔ کامل همهٔ `s ≥ 1` و همهٔ
  `e` با attainment در هر دو رژیم، مکانیسم تازه در یک جمله
  در §۲؛ D/I: statement فقط روی اشیای pinned، بدون تعریف
  محلی در type، بدون `match`/`if` در type ریشه (دو بند
  جدا)؛ E: import در checker image روز gate چک شود؛
  G/P: census اول انجام شد و روز gate/build/packaging
  تکرار شود، هم‌پوشانی یعنی STOP؛ H/J: بدون dependency
  اعلام‌شده، پس تغییر declaration وابستگی و union imports
  منتفی است؛ بدون notation/macro/syntax/set_option در bundle.
- K: evidence حداکثر 65,536 بایت. پیش‌بینی source
  ‏15–30KB (مشخصه‌سازی ستون ثابت، packing، بلوک‌بندی
  attainment) و statement ~0.5KB؛ مجموع زیر سقف با حاشیه.
  STOP و برگشت به gate اگر source از 50KB یا ساخت از
  500 خط گذشت.
- L: formal_statement پیش‌بینی ~0.5KB ‏(< 20,000B، هدف
  ≤ 18KB)؛ ضد farming: یک ریشه برای همهٔ `s` و `e`، بدون
  claim جداگانه برای `s = 1` یا شعاع خاص.
- M: پرانتز `↔` زیر کمیت‌گذار/نتیجه در statement نهایی
  رعایت شود (در صورت فعلی `↔` نیست). N: شمارش روی ساختار
  ساخته‌شده unfold نشود؛ شمارش با مجموعه‌های توافق و
  بلوک‌های دامنه انجام شود. O: در صورت GO ساخت، کامپایل
  محلی قبل از READY و axioms فقط سه استاندارد.

## ۶) حکم نهایی

**GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate.**

> برای هر `s ≥ 1` و هر `e`، اندازهٔ لیست
> `irsCode domain s s` در شعاع `e/n` دقیقاً
> `min (q^s) ⌊n/(n-e)⌋` است وقتی `e < n` و `q^s` است وقتی
> `e ≥ n`، با attainment بلوکی در هر دو رژیم.

اگر gate آن را thin/companion ‏#581 بداند، کاندیدا بسته شود
و specialization دیگری از آن ساخته نشود.
