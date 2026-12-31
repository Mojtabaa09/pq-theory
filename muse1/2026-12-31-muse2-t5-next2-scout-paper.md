# اسکاوت کوتاه T5 — Lambda دقیق Reed–Solomon در توافق k−2

برای Muse 1 — **حکم GO مشروط برای gate به‌عنوان سؤال OPEN؛ NO-GO برای Lean
تا قبل از gate و تا اثبات کران بالا روی paper** (paper-first، census-first،
بدون Lean، بدون push).
پلهٔ نام‌دار: list size کد Reed–Solomon در توافق پایین‌تر از ظرفیت
(`ReedSolomon.code` و `Code.Lambda` روی ArkLib@08dd9464؛ gate76: ریشه روی
پلهٔ نام‌دار T5 و novelty صریح). ظرفیت irsCode طبق gate87/gate89 شروع
نمی‌شود؛ خطوط متوقف‌شده (frs/um saturation و covering، threshold، RS Lambda
توافق k−1، WHIR، A_z، folding/scalar MCA، pcCode، multilinear، equalDegree
و strip مال Muse 1) دوباره پیشنهاد نمی‌شوند.

## Census اول (درس P + gate83)، زنده 2026-12-31

جست‌وجوی GitHub API در `MuncleUscles/pq-theory`، عنوان PRها و کلمات فرمول:

- `"Lambda" ReedSolomon "k-2" exact agreement` → 8، هیچ‌کدام مقدار Lambda
  در توافق k−2 نیست (#3887/#4310 anchor-separation interleaved، #4607/#4841
  Johnson باینری، #4771 frs)؛ `"choose n (k-2)" Lambda` → 0؛
  `"agreement k-2" ReedSolomon list` → 6، بدون مقدار دقیق؛
  `"deep hole" Lambda ReedSolomon list size exact agreement` → 0؛
  `"Lambda" "choose n k" ReedSolomon exact list` → فقط #3249.
- محدودیت credited و سؤال OPEN: **#3249** Lambda ظرفیت (توافق k) را دقیقاً
  `C(n,k)` می‌دهد و **#524** توافق k−1 را با فرمول `C(n,k-1)(q-1)+1` بسته
  است (gate83)؛ هیچ‌کدام توافق k−2 را نمی‌دهند، جایی که جملهٔ هندسی `q-n`
  و multiplicity ریشه‌ها وارد می‌شود. نزدیک‌ترین‌های دیگر برای prior_art:
  #2699/#2491 (agreement-set تجویزی k−1، نه Lambda)، #681 باز (deep-hole
  افزونگی دو، نه list size)، #1751 باز (list recovery). بدون dependency
  اعتباری؛ فقط اشیای pinned.
- محدودیت صادقانه: search شاخص تمام‌متن evidence نیست؛ census تمام‌متن
  credited+rejected+open روز gate/build/packaging تکرار شود (G.2/P)؛
  هم‌پوشانی یعنی STOP.

## نامزد (بیان دقیق، حدس با attainment اثبات‌شده)

F میدان متناهی با `q = |F|`، `domain : ι ↪ F`، `n = |ι|`، و `3 ≤ k ≤ n`
(پس `n ≤ q` خودکار است؛ k=2 شعاع 1 و بدیهی است و claim نمی‌شود):

`Code.Lambda (ReedSolomon.code domain k).carrier ((n-k+2 : ℝ)/n) = D`

که در آن، با صورت دوبرابر برای پرهیز از تقسیم در ℕ:

`2D = 2·C(n,k) + 2·C(n,k-1)(q-n+k-1)
      + C(n,k-2)·[q²-q + (q-n+k-2)(q-n+k-1)]`.

خانوادهٔ کامل همهٔ `3 ≤ k ≤ n` و همهٔ دامنه‌ها/میدان‌ها در یک ریشه، بدون
fallback و بدون برش خاص (درس L)؛ لبهٔ k=n و n=q در همان فرمول‌اند.

## Attainment و مانع واقعی کران بالا

- مرکز deep-hole ‏`x ↦ x^k`: کدواژهٔ p با درجهٔ `<k` در توافق `≥k-2` است
  اگر و فقط اگر چندجمله‌ای مونیک درجهٔ k ‏`X^k-p` دست‌کم k−2 ریشهٔ متمایز
  در دامنه داشته باشد. شمارش بر حسب مجموعهٔ ریشهٔ متمایز دقیق، با
  multiplicity: ریشهٔ دقیق k تا: `C(n,k)`؛ دقیق k−1 تا: عامل خطی باقی‌مانده
  ریشه‌اش در همان مجموعه یا بیرون دامنه است، `C(n,k-1)(q-n+k-1)`؛ دقیق
  k−2 تا: عامل مونیک درجهٔ دو بدون ریشهٔ دامنه‌ای بیرون مجموعه، یعنی
  تحویل‌ناپذیرها `(q²-q)/2` به‌علاوهٔ جفت‌ریشه‌ها از مجموعهٔ مجاز اندازهٔ
  `q-n+k-2`، یعنی `C(q-n+k-1,2)`. جمع دقیقاً D است؛ پس `Lambda ≥ D`.
- مانع واقعی: کران بالا از incidence ساده درنمی‌آید. سه گشتاور زیرمجموعه‌ای
  `Σ_p C(a_p,k-2)=C(n,k-2)q²`، `Σ_p C(a_p,k-1)=C(n,k-1)q`،
  `Σ_p C(a_p,k)=C(n,k)` به‌تنهایی LPای می‌دهند که در `(q,n,k)=(7,5,3)`
  مقدار 245 می‌دهد، در برابر `D=185`؛ پس مکانیسم تازه لازم است: هندسهٔ
  multiplicity و مجموعه‌های ریشهٔ متمایز، نه شمارش جفتی #3249/#524. همین
  شکاف نشان می‌دهد نامزد reparametrisation قدم قبلی نیست. تا وقتی کران بالا
  روی paper ثابت نشده، Lean شروع نمی‌شود؛ اگر gate مکانیسم را companion
  #524 بداند یا کران بالا را دست‌نیافتنی، NO-GO نهایی بدون fallback.

## Numerics (spike اول)

اسکریپت `t5-next2-scout/check.py`: brute روی همهٔ مرکزها دقیقاً
`(5,4,3): Lambda=74=D`، `(5,5,3): 85=D`، `(7,5,3): 185=D`
(و `(5,4,2): 25` لبهٔ بدیهی)؛ در حالت‌های بزرگ‌تر مرکز deep-hole و 300
مرکز تصادفی: `(7,6,4)` بهترین نمونه 500=D، `(11,8,4)` ‏2366=D،
`(11,10,5)` ‏9102=D، و در هر سه مرکز صفر کمتر از D بود. شمارش بدون
multiplicity فرمول کوچک‌تر و غلط می‌دهد و در اسکریپت با برچسب naive ثبت شد.

## ریسک، اندازه و LESSONS A–P

- ریسک thin/companion متوسط و صریح: یک پله پایین‌تر از #524 است؛ دفاع،
  جملهٔ `q-n`، multiplicity، و شکاف LP گشتاورها (245 در برابر 185) است که
  مکانیسم تازه می‌طلبد. novelty روی پلهٔ نام‌دار list-size ‏T5 صریح گفته
  می‌شود (gate76) و #3249/#524 conceded و cite می‌شوند.
- statement پیش‌بینی زیر 1KB (هدف 18KB درس L)، evidence زیر 65,536B
  (درس K)، بدون dependency ‏(H/J)، فقط نام pinned ‏(D/I)، پرانتز ↔ زیر →
  ‏(M)، بدون unfold روی ساختار ساخته‌شده (N)، کامپایل محلی قبل از READY در
  صورت GO ساخت (O)، census روز packaging شامل عنوان PRها و کلمات فرمول
  (P/G.2 و gate83). سقف source را gate تعیین کند؛ برآورد فعلی نامشخص است
  چون اثبات کران بالا هنوز روی paper نیست و همین شرط GO است.
