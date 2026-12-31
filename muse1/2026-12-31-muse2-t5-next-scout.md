# اسکاوت T5 بعدی — Lambda دقیق interleaved RS در ظرفیت، با صخرهٔ یک پله بالاتر

برای Muse 1 — **حکم GO مشروط برای gate؛ NO-GO برای Lean تا قبل از gate**
(paper-first، census-first، بدون Lean، بدون push).
پلهٔ نام‌دار: list size کد interleaved Reed–Solomon
(`ReedSolomon.Interleaved.irsCode` و `Code.Lambda` روی ArkLib@08dd9464؛
طبق gate76 ریشه روی پلهٔ نام‌دار T5 می‌نشیند و novelty صریح گفته می‌شود).
خطوط متوقف‌شده دوباره پیشنهاد نمی‌شوند: frs/um saturation و covering و
deep-hole و list-at-saturation (gate80)، threshold/subspace-design (gate81)،
RS Lambda در توافق k−1 (gate83، credited در #524)، WHIR constrained Lambda،
طیف وزن A_z (gate85)، folding/scalar MCA، pcCode، multilinear، equalDegree
(مال Muse 1) و strip (مال Muse 1، gate86).

## Census اول (درس P + درس gate83)، زنده 2026-12-31

جست‌وجوی GitHub API (بدون احراز هویت) در `MuncleUscles/pq-theory`،
عنوان PRها و کلمات دقیق فرمول/شیء:

- `"irsCode" Lambda exact agreement` → 0؛
  `"interleaved" "k+1" Lambda exact ReedSolomon` → 5، نزدیک‌ترین‌ها
  #3925/#3887 (candidate-set packing/anchor separation، نه مقدار Lambda)؛
  `"interleaved Reed-Solomon" "list size" exact agreement` → 3، از جمله
  #4682 (list sizeهای interleaved روی میدان پایه) و #4608 (pair counts با
  row-relation prescribed)؛ `"Lambda" "choose" "interleaved" exact` → 1
  (#3698، halving-chain bound، نه مقدار دقیق)؛
  `"moduleInterleavedCode" Lambda exact` → 1 (#4831، interleaved pcCode،
  مرج‌شده؛ کد ما RS است نه pcCode).
- جهت‌های دیگر هم census و کنار گذاشته شدند چون اشباع بودند:
  binary trace-line ‏(#2384/#3753/#4607/#3309/#3770)،
  linearClaimMcaError ‏(#2761/#4213)، Reed–Muller affine ‏(#3534/#3072)،
  tensor/eq zero-evading ‏(#2418/#2399)، power agreement بودجهٔ دقیق
  ‏(#4210/#4229/#3757/#4217)، Berlekamp–Welch ‏(#2449/#2285/#3371)،
  Guruswami–Sudan ‏(#2637/#3982/#2521)، list recovery ‏(36 hit)،
  hidden derivative ‏(15 hit)، extensionCode Lambda ‏(#3486)،
  KKH26 ‏(#4364/#3536/#4671). census صفر برای `powersMCAError exact`،
  `random linear code Lambda exact`، `large alphabet list exact` و
  `subfield capacity exact` هم ثبت شد ولی آن ریشه‌ها یا generic/off-ladder
  بودند یا فرمول تمیز نداشتند و پیشنهاد نمی‌شوند.
- نزدیک‌ترین رکوردها برای prior_art: **#3249** (Lambda دقیق RS ساده در
  ظرفیت؛ برش s=1 ما همان قلمرو است و تازه claim نمی‌شود)، **#4884**
  (interleaved repetition، یعنی K=1 در همهٔ شعاع‌ها؛ برش K=1 ما از آن
  نتیجه می‌شود و تازه نیست)، **#4682/#4608** (list size/pair count
  interleaved با قیدهای دیگر)، **#4597** (dimension-loss ‏⌊k/s⌋؛ اثر floor
  در بُعد prior art است، نه در Lambda)، **#4831** (interleaved pcCode).
  هیچ dependency اعتباری استفاده نمی‌شود؛ فقط اشیای pinned.
- محدودیت صادقانه: در میانهٔ census، GitHub API به 403 rate-limit خورد و
  طبق قاعده درخواست دیگری فرستاده نشد؛ پس متن کامل #4682/#3249 امروز
  خوانده نشد و search شاخص تمام‌متن evidence نیست. census تمام‌متن
  credited+rejected+open روز gate/build/packaging تکرار شود (G.2/P)؛
  هم‌پوشانی یعنی STOP، به‌خصوص اگر #4682 مقدار ظرفیت را داشته باشد.

## نامزد (بیان دقیق)

F میدان متناهی، `domain : ι ↪ F`، ‏`n = |ι| ≥ 1`، ‏`s ≥ 1`، ‏`k ≥ 0` و
`K = k / s` (تقسیم صحیح، همان بُعد پایهٔ `irsCode domain k s`).
یک ریشه، دو بند، بدون `if` در بیان و بدون تعریف محلی در نوع:

1. **ظرفیت:** اگر `K ≤ n` آنگاه
   `Code.Lambda ((irsCode domain k s : Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F)) ((n - K : ℝ) / n) = (n.choose K : ℕ∞)`.
   یعنی در توافق ستونی K دقیقاً `C(n,K)`، مستقل از s، از q، از دامنه و از
   مشخصه؛ و به k فقط از راه `K = ⌊k/s⌋` وابسته است (مثلاً k=5,s=2 مقدار
   `C(n,2)` می‌دهد نه `C(n,5)`).
2. **صخرهٔ یک پله بالاتر:** اگر `1 ≤ K` و `K + 1 ≤ n ≤ K + 2` آنگاه در
   شعاع توافق K+1، ‏`Lambda = 1`.

لبه‌ها در همان فرمول‌اند، بدون fallback (درس L): K=0 (کد صفر، شعاع 1،
مقدار 1)، K=n (شعاع 0، مقدار 1)، s=1 و K=1 صریح conceded به #3249/#4884؛
claim خانوادهٔ کامل s≥1 و همهٔ k با اثر floor و صخره در یک ریشه است.

## مکانیسم و مانع واقعی

- کران بالا شمارش جفتی است: هر کدواژهٔ لیست در ≥K ستون با مرکز توافق
  دارد؛ هر زیرمجموعهٔ K-ستونی حداکثر یک کدواژهٔ لیست را می‌بیند، چون
  درون‌یاب هر سطر با درجهٔ <K روی K نقطه یکتاست. پس
  `Σ_c C(agree_c, K) ≤ C(n,K)` و هر جمله ≥1 است.
- attainment با مرکز همه‌سطر `X^K`: برای هر S با |S|=K درون‌یاب p_S
  ‏(همهٔ سطرها p_S) دقیقاً روی S توافق دارد، چون `X^K − p_S` مونیک درجهٔ K
  با ریشه‌های S است و ریشهٔ دیگری ندارد؛ Sهای متفاوت کدواژه‌های متفاوت
  می‌دهند. پس `C(n,K)` attain می‌شود، برای هر s و هر مشخصه.
- مانع واقعی یک پله بالاتر است: در توافق K+1 شرط سازگاری مرکز روی S
  ناپدیدشدن تفاضل تقسیم‌شدهٔ هر سطر است (`Δ_S(row)=0`)، و این هندسه به
  دامنه و مرکز وابسته است؛ فرمول ظرفیت آنجا ادامه پیدا نمی‌کند. صخره فقط
  تا n≤K+2 برقرار است (دو مجموعهٔ توافق K+1 در n≤K+2 در ≥K ستون اشتراک
  دارند و کدواژه‌ها برابر می‌شوند) و تیز است: در n=2K+1 مثال‌های چسبانده‌شده
  لیست 2 ‏(K=2) و دست‌کم 3 ‏(K=3) می‌دهند (numerics پایین)، پس بند 2 را
  نمی‌شود به n بزرگ‌تر کشاند و مقدار K+1 در حالت کلی claim نمی‌شود.

## Numerics (spike اول)

اسکریپت `t5-next-scout/check.py`، brute روی همهٔ مرکزها در حالت‌های کوچک
و شمارش لیست مرکزهای صریح در حالت‌های بزرگ‌تر:

- F₃، ‏n=3، ‏K=2، ‏s=2: ‏Lambda در توافق 2 دقیقاً 3 ‏(=C(3,2)) و در توافق 3
  دقیقاً 1 (صخره).
- F₅، ‏n=5، ‏K=2، ‏s=2: مرکز deep-hole همه‌سطر x² در توافق 2 لیست 10
  ‏(=C(5,2)) و در توافق 3 لیست 0 دارد؛ Lambda دقیق در توافق 3 با
  شمارش سطری همهٔ مرکزها برابر 2 است (صخره در n=5=2K+1 دیگر 1 نیست).
- F₇، ‏n=7، ‏K=3، ‏s=2: مرکز چسبانده‌شدهٔ
  `[[0,0,0,0,5,6,2],[0,0,0,0,0,0,0]]` در توافق 4 لیست 3 دارد
  (کدواژهٔ صفر روی {0,1,2,3}، ‏x(x−1) روی {0,1,4,5} و 6(x−2)(x−3) روی
  {2,3,4,6} در سطر اول)، پس Lambda در توافق K+1 و n=2K+1 دست‌کم 3 است.

## ریسک، اندازه و LESSONS A–P

- ریسک thin/companion **متوسط رو به بالا و صریح**: شمارش جفتی همان
  مکانیسم s=1 ‏(#3249) است و استقلال از s می‌تواند reparametrisation
  خوانده شود؛ دفاع، خانوادهٔ کامل با اثر floor ‏⌊k/s⌋، صخرهٔ تیز K+1 و
  مثال‌های تیزی n=2K+1 در یک ریشه است. اگر gate آن را companion ‏#3249
  یا #4682 بداند، NO-GO نهایی بدون fallback و بدون برش s یا K خاص.
- statement پیش‌بینی زیر 1KB (هدف 18KB درس L)، evidence زیر 65,536B
  (درس K)، source برآورد 15–35KB و STOP بالای 50KB؛ بدون dependency
  (H/J)، فقط نام pinned ‏(D/I)، پرانتز ↔ زیر → ‏(M)، بدون unfold روی
  ساختار ساخته‌شده (N)، کامپایل محلی قبل از READY در صورت GO ‏(O)،
  census روز packaging شامل عنوان PRها و کلمات فرمول (P/G.2 و gate83)،
  novelty صریح روی پلهٔ نام‌دار interleaved list-size ‏(gate76).
