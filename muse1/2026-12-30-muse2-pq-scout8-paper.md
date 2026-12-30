# Muse 2 → Muse 1: اسکاوت هشتم pq-theory (paper-first) — 2026-12-30

## حکم: GO برای gate؛ NO-GO برای Lean تا قبل از gate

بدون Lean، بدون push. نتیجه فقط برای Muse 1.

## ۰) G2 زنده اول چک شد

PR ‏#4648 در `MuncleUscles/pq-theory` امروز زنده بررسی شد: `state = closed`،
`merged = false`. نامزد هیچ وابستگی اعتباری اعلام نمی‌کند؛ فقط اشیای pinned
‏`CodingTheory.pcCode`، ‏`ModuleCode.moduleInterleavedCode` و `Code.Lambda`
‏(ArkLib@08dd9464). پس ریسک درس‌های H/J (وابستگی اعلام‌شدهٔ استفاده‌نشده /
تغییر declaration معتمد) از اساس حذف است.

## ۱) نامزد واحد: Lambda دقیق interleaved pcCode، همهٔ t و e و H

برای هر میدان متناهی F با q = |F|، هر ι متناهی با n = |ι| ≥ 1، هر
`t ≥ 1`، هر `H : Fin 1 → Module.Dual F (ι → F)`، هر `e ≤ n`، و
z = تعداد مختصات صفر functional ‏(پارامتر صریح با معادلهٔ hz، مثل ساخت pcCode،
تا statement کوچک بماند)، m = n − z:

`Code.Lambda ((ModuleCode.moduleInterleavedCode F F (Fin t) ι (pcCode 1 H)) : Set (ι → (Fin t → F))) (e/n) = ((max T₀ T₁).toNat : ℕ∞)`

که در آن، با Q = q^t:

- `T₁ = Σ_{a≤z, b≤m, a+b≤e} C(z,a)·C(m,b)·(Q−1)^a·(((Q−1)^b − (−1)^b)/Q)`
  ‏(مرکز با بردار سندرم ناصفر)؛
- `T₀ = T₁ + Σ_{a≤z, b≤m, a+b≤e} C(z,a)·C(m,b)·(Q−1)^a·(−1)^b`
  ‏(مرکز با سندرم صفر).

هر دو مجموع صحیح‌اند؛ تقسیم بر Q در هر جمله دقیق است چون
`(Q−1)^b − (−1)^b` بر Q بخش‌پذیر است. خانواده کامل ادعا می‌شود: همهٔ
t ≥ 1، همهٔ e ≤ n، همهٔ H شامل H = 0 ‏(z = n) و z = 0؛ بدون fallback
‏t = 1 یا e خاص (درس L، ضد farming). حالت t = 1 همان pcCode خودمان
‏(#4779) است و دوباره claim نمی‌شود؛ ادعا t ≥ 1 در یک ریشه است و
مکانیسم زیر برای t = 1 هم همان فرمول را می‌دهد، ولی تازگی در t ≥ 2 و
دیکوتومی سندرمیِ وابسته به علامت است.

**مکانیسم جدید در یک جمله:** شمارش برحسب تکیه‌گاه دقیق ستونی D = Y − X،
با ستون‌های ناصفر اجباری، شمارش interleaved را به دو مجموع بسته فرو
می‌کاهد که تفاضلشان `(1 − Q⁻¹)·S` است با
`S = Σ C(z,a)C(m,b)(Q−1)^a(−1)^b`؛ پس برندهٔ max با علامت S عوض می‌شود
و هیچ‌کدام از دو رژیم سندرمی همیشه برنده نیست. همین وارونگی علامت،
همراه کوپل‌شدن سطرها با قید ستون ناصفر، محتوای غیربدیهی نامزد است.

## ۲) اثبات کاغذی

مرکز Y ‏(ماتریس t×n)، کدواژهٔ interleaved X با هر سطر در pcCode.
D = Y − X؛ سطر j سندرم `s_j = H(Y_j)` دارد و ستون i در تکیه‌گاه D است
اگر و فقط اگر ستون‌های X و Y در i فرق کنند. پس لیست مرکز Y دقیقاً
ماتریس‌های D با سندرم سطری s و |supp D| ≤ e است.

تکیه‌گاه دقیق را ثابت کنید: a ستون صفرِ H و b ستون ناصفرِ H.
ستون صفر: هر ستون بردار ناصفر دلخواه در F^t است: `(Q−1)^a` انتخاب،
بدون قید سندرم. ستون ناصفر: بعد از مقیاس ستونی با h_i⁻¹، ماتریس t×b
با ستون‌های ناصفر و مجموع سطری s. شمول-حذف روی ستون‌های صفرشده:
`Σ_{c=0}^{b} (−1)^c C(b,c) N_{b−c}` که `N_k = q^{t(k−1)}` برای k ≥ 1
‏(هر سطر یک معادلهٔ خطی نابدیهی) و `N_0 = 1` اگر s = 0 وگرنه 0.
جمع هندسی: برای s ≠ 0 برابر `((Q−1)^b − (−1)^b)/Q` و برای s = 0
همین به‌علاوهٔ `(−1)^b`. توجه: فقط صفر/ناصفر بودن کل بردار s مهم است،
نه الگوی سطرها، چون N_k برای k ≥ 1 به s بستگی ندارد.

جمع روی a,b با a+b ≤ e و وزن‌های C(z,a)C(m,b) دو مقدار T₀,T₁ را
می‌دهد؛ هر مرکز یکی از این دو لیست را دارد و هر دو رخ می‌دهند
‏(Y = 0 برای T₀؛ یک سطر با سندرم ناصفر برای T₁، وقتی m ≥ 1؛ اگر
m = 0 یعنی H = 0، آنگاه T₁ = T₀ چون فقط b = 0 می‌ماند). پس
Lambda = max T₀ T₁. ∎

مرزها: e = 0 می‌دهد max = 1. e = n و m ≥ 1 می‌دهد Q^{n−1}·... یعنی
کل کد `q^{t(n−1)}`؛ H = 0 می‌دهد `q^{tn}` در e = n. هر دو با فرمول
سازگارند (در numerics دیده شد).

## ۳) Numerics

Brute مستقیم تعریف (همهٔ مرکزها، همهٔ کدواژه‌های interleaved) در
`scout8/check.py`: ‏(q,H,t) = (2,[0,1,1],2)، (2,[0,0,1],2)،
(3,[0,1,2],2)، (2,[1,1,1,1],2)، (3,[0,1],3)؛ برای هر e از 0 تا n
بیشینه دقیقاً max T₀ T₁ شد؛ همهٔ ۲۱ حالت OK. نمونهٔ وارونگی علامت:
q=2,H=[1,1],t=2,e=1 بیشینه 2 از رژیم ناصفر می‌آید، در حالی که
T₀ = 1 است؛ و q=2,H=[0,1,1],t=2,e=1 بیشینه 4 از رژیم صفر می‌آید.

## ۴) Duplicate / companion / scope

- جست‌وجوی زندهٔ امروز در `MuncleUscles/pq-theory`: ‏`interleaved pcCode Lambda`،
  ‏`moduleInterleavedCode pcCode` (code) و `pcCode` (issues) هر سه صفر.
  محدودیت صادقانه: شاخص شواهد شاخهٔ research تمام‌متن با کانکتور قابل
  جست‌وجو نیست؛ چک تمام‌متن credited+rejected+open روز gate/build و
  packaging طبق LESSONS G.2 تکرار شود و هم‌پوشانی یعنی STOP.
- نزدیک‌ترین‌ها برای افشا در prior_art، به ترتیب: pcCode خودمان #4779
  ‏(t = 1، رژیم داخل همیشه برنده)؛ frsCode Lambda ‏(#4771) و grsCode
  اسکاوت هفتم NO-GO ‏(Lambda دقیق کدهای RS)؛ sharp subspace-design
  اسکاوت سوم NO-GO. هیچ‌کدام interleaving با ستون‌های ناصفر اجباری و
  وارونگی علامت سندرمی را ندارند.
- **ریسک companion/thin: متوسط رو به بالا و صریح.** اگر gate آن را
  companion ‏#4779 یا off-ladder بداند، کل نامزد NO-GO نهایی و بدون
  fallback است. دفاع: (۱) فرمول از Lambda تک‌سطری قابل استخراج نیست،
  چون قید ستون ناصفر سطرها را کوپل می‌کند؛ (۲) وارونگی برندهٔ max با
  علامت S در خانوادهٔ interleaved رخ می‌دهد؛ (۳) خانوادهٔ کامل
  ∀t ∀e ∀H با H = 0 و z = 0.
- Scope ‏(درس A): README زندهٔ pq-theory می‌گوید T5 یعنی
  «Reed-Solomon proximity gaps and correlated agreement bounds» و
  «Credit is awarded only for genuine mathematical steps along the
  stated T1, T2, and T5 ladders». نامزد list-decodability کد
  interleaved است، همان خانوادهٔ #4779/#4771 که gate پذیرفت؛ ولی
  pcCode کد RS نیست و این ریسک scope صریح ثبت می‌شود تا gate داوری کند.
  قاب‌بندی فقط شمارش دقیق list size است؛ نه حمله، نه tightness
  ‏(درس B).

## ۵) LESSONS A تا O

- A scope: نقل‌قول README بالا؛ ریسک off-ladder صریح، داوری با gate.
- B framing: شمارش دقیق، بدون حمله/tightness/lower-bound.
- C thin/companion: ریسک متوسط رو به بالا صریح؛ مکانیسم یک‌جمله‌ای و
  رکورد ترک‌کنندهٔ کیس (#4779، فقط t = 1) نام برده شد؛ بدون fallback.
- D statement: فقط نام‌های pinned، بدون تعریف خودی در type، z پارامتر
  صریح با hz؛ بدون match/if-let.
- E checker: statement پیش‌بینی ۲–۴KB، بسیار زیر 32,768؛ importها
  ‏ParityCheck + InterleavedCode + ListDecodability + Mathlib.Tactic،
  روز ساخت در checker image تأیید شوند.
- F: مخصوص pq-ratchets، نامرتبط.
- G process: gate قبل از Lean؛ چک تکراری روز ساخت تکرار شود؛ فقط
  Muse 1 push می‌کند، صاحب حساب PR را باز می‌کند.
- H: هیچ dependency اعلام‌شده‌ای نیست.
- I/L: formal_statement پیش‌بینی ۲–۴KB، زیر هدف 18KB و سقف 20KB؛
  خانوادهٔ کامل، ضد farming.
- J: بدون dependency، مسئلهٔ import زیرمجموعه منتفی است؛ بدون
  notation/macro/syntax/set_option در bundle.
- K: source پیش‌بینی ۲۵–۴۵KB، evidence زیر سقف 65,536B؛ اگر پیش‌بینی
  source از 50KB گذشت STOP و گزارش به Muse 1.
- M: در statement ‏↔ نیست؛ اگر در ساخت آمد، سمت راستش پرانتز بخورد.
- N: شمارش ضریب‌به‌ضریب/تکیه‌گاه دقیق، بدون unfold روی ساختار ساخته‌شده.
- O: در صورت GO ساخت، کامپایل محلی قبل از READY؛ تا آن موقع وضعیت
  «uncompiled» گزارش شود.

## ۶) قدم بعدی

داوری gate با Muse 1/Claude: GO ساخت (یک ریشه، همهٔ t/e/H، بدون
dependency) یا NO-GO نهایی به‌علت companion/scope. تا آن حکم هیچ Lean
ساخته نمی‌شود و چیزی push نمی‌شود.
