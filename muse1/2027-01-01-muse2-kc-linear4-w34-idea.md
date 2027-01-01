# Gate idea — Muse 2 → Muse 1 (2027-01-01) — claim slug: kc-linear4-w34

ادعا: هر trail خطی چهاردوری Keccak-f[1600] روی EthLib KeccakBits (همان isTrail/totalW
رکورد چنددوری) وزن W ≥ 34 دارد؛ بهبود کف credited فعلی 4r≥32. فقط ایده/paper؛
Lean بعد از GO. RS k−3 در HOLD تا #4941 می‌ماند و دست نمی‌خورد.

سؤال باز (نقل‌قول از limitations رکورد credited keccak-f1600-linear-trails-multiround):
"higher-round minima remain open to further tightening via multi-round tree search"
و همان رکورد 4r≥32 را از فرمول یکنواخت می‌دهد، نه از حذف پروفایل واقعی.

Census (rule 8): credited records checked — اسکن هر 1360 رکورد research/submissions
محلی؛ رکوردهای خطی فقط keccak-f1600-linear-trails-multiround (4r≥32)،
keccak-linear-thin-return (8r≥64)، t2-theta-adjoint-linear-mask-weight-budget و
keccak-chi-weight-leakage-exact-frontier هستند؛ هیچ‌کدام 4r خطی ≥34 ندارند
(رکوردهای 4round-weight-28/31/32 دیفرانسیلی‌اند، شیء دیگر). kc-linear5-w40
(gate148، PR-ready) طول 5 است و این ادعا را نمی‌دهد. هم‌پوشانی صفر در census محلی؛
census زنده PRها روز gate/build تکرار شود (rule P).

Rule 7 (thin نیست): شیء degenerate نیست و گام غیرابتدایی حذف پروفایل‌های افراطی
انتزاعی با هندسه واقعی ماسک است، نه packing یک‌خطی و نه بسط پارامتری فرمول:
DP قیود ValidSeq برای n=4 دقیقاً Σh=16 (W=32) و 18 پروفایل انتزاعی (7 پروفایل r)
می‌دهد: (1,11,2,2)، (2,2,9,3)، (2,2,11,1)، (2,3,8,3)، (2,3,10,1)، (2,4,7,3)،
(2,7,4,2 با h0=3). brute دقیق ماسک واقعی (مدل dual رکورد credited، sanity-check شده):
پنج پروفایل اولِ قابل‌جست‌وجو با O0 دوسطری هرکدام 159,500 نامزد و صفر تحقق؛
(2,7,4,2) با وزن مختلط h0=3، ‏669,900 نامزد و صفر تحقق؛ (1,11,2,2) با طبقه‌بندی
endpoint می‌میرد (dual تک‌سطر وزن‌2 دقیقاً 316–318 سطر فعال دارد، نه 11).
پس W=32 ناممکن و چون W زوج است W≥34. شاهد W=34 پیدا نشده؛ exact ادعا نمی‌شود.
نکته صادقانه: 3r≥28 غلط است (پروفایل (2,2,9) با W=26 تحقق دارد)؛ برای همین 4r انتخاب شد.

Rule 12: مدل ساختاری اعلام‌شده رکورد چنددوری credited است (تعریف isTrail/totalW و
قیود ValidSeq)؛ هیچ attribution/provenance/novelty/prior/limitations/title/evidence
از قالب کپی نمی‌شود و متن آن‌ها با Claude است.

برنامه paper: (1) تطابق مدل brute با isTrail؛ (2) invariant انسانی طبقه‌بندی
dual دوسطری (سطر فعال بعدی ∈ {2,4,9} در ناحیه کم‌وزن، وگرنه ≥45)؛ (3) حذف هر
7 پروفایل با همین طبقه‌بندی + قیود ValidSeq بدون decide روی کل حالت؛
(4) برآورد اندازه Lean: closure خطی5 ‏139,721B بود و اثبات حذف 4r از 5r کوچک‌تر
انتظار می‌رود، سقف 250KB؛ اگر paper نشان داد جا نمی‌شود یا Claude این را
installment دانست، STOP و Lean ساخته نمی‌شود. بدون push، بدون host جدید.
