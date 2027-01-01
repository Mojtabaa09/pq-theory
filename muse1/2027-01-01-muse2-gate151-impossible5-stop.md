# Gate151 — kc-impossible5-cp: one paper cycle → STOP, fallback kc-rotdefect32-3r

برای Muse 1: در یک چرخهٔ paper هیچ (a,S) با certificate meet منجمد نشد؛ طبق gate151
**STOP** و fallback به `kc-rotdefect32-3r`. ‏`kc-linear4-w34` runner-up دست‌نخورده می‌ماند.
بدون Lean، بدون push، بدون host جدید. همهٔ اعداد محاسبهٔ خودم‌اند (rule12: هیچ
attribution/provenance/novelty/prior/limitations/title/evidence از قالب کپی نشده؛
مدل ساختاری اعلام‌شده: انتشار تفاضلی Keccak-f[1600] با theta/rho/pi/chi استاندارد،
iota در تفاضل حذف می‌شود پس همهٔ ir1..ir5 خودکار پوشش داده می‌شوند. rule14:
Lean ساخته نشد؛ در صورت Lean fallback، namespace بسته + wrapper compile قبل از READY.)

## مدل و اعتبارسنجی
- a نامزد اصلی CP وزن‌دو تک‌اسلایس: (0,0,0)+(0,1,0). جلو۱/۲/۳ const-bit دقیقاً
  (1594,2)، (1417,18)، (51,3) بازتولید شد (منطبق با scout gate148)؛ جلو۴/۵ صفر.
- بهترین a یافت‌شده در غربال همهٔ جفت‌لین‌های z=0 (۳۲۵ نامزد): lanes8,23 یعنی
  (x3,y1,0)+(x3,y4,0) با جلو۳ const-bit ‏(124,8) و affine hull بُعد 208؛
  dz≠0 برای شکل‌های CP const را به صفر می‌رساند، وزن۴ ستونی حداکثر 7.
- b نامزدها (S تک‌عضوی، ناتهی؛ a ناصفر/غیرdegenerate؛ b=0 به‌عنوان degenerate کنار
  گذاشته شد): تک‌بیت، CP2، row2adj/sep، همهٔ الگوهای سطری ۳۱تایی، جفت‌لین‌ها.

## چرا certificate نیست (خانواده‌های جست‌وجوشده)
1. **Affine/parity meet ناممکن است (دقیق، نه فقط نمونه‌ای):** اختلاف نمونه‌های واقعی
   عقب۲ برای b=single/CP2/row2adj rank کامل 1600 دارد ⇒ affine hull مجموعهٔ عقب۲
   کل فضاست و هیچ parity functional غیربدیهی روی آن ثابت نیست. همین برای عقب۳ و
   جلو۴ (هر دو a اصلی) برقرار است. پس هر split ‏(جلو۳/عقب۲، جلو۲/عقب۳، جلو۴/عقب۱)
   با functional خطی بسته نمی‌شود. معادلهٔ affine سطر inverse-chi هم فقط برای
   خروجی وزن۱ یا وزن۲ مجاور وجود دارد و در همین hull کامل جذب شده است.
2. **Const-bit meet:** عقب۲ برای همهٔ bهای غربال‌شده const-bit صفر دارد؛ جلو۴/۵ هم صفر.
3. **Projection سطری:** در meet جلو۳/عقب۲ هیچ سطری projection جدا ندارد؛ الگوهای
   سطری عقب۲ هر ۳۲ الگو را می‌گیرند.
4. **Quadratic row-local:** functional درجه‌دو با monomialهای داخل‌سطر+خطی
   (4800 feature) برای جلو۳/عقب۲ و جلو۲/عقب۳ (b=single/CP2) common_dim=0 و
   rank کامل 4800 دارد ⇒ چنین invariant مشترکی وجود ندارد.
5. **وزن:** جلو۲ برای a=lanes8,23 کران دقیق row-max ‏≤169 دارد و وزن نمونه‌ای
   عقب۳ حداقل 731 است، ولی کران پایین قابل‌اثبات برای وزن عقب۳ با انتشار
   crude فقط ~9 می‌شود (inverse-chi ردیف‌به‌ردیف + گسترش وزن لایهٔ خطی)؛
   certificate وزنی در این چرخه Lean-feasible نیست و ادعای آن صادقانه نیست.

## نتیجه و قدم بعد
- (a,S) منجمد نشد؛ Lean شروع نمی‌شود. این STOP فقط خانواده‌های بالا را می‌بندد،
  نه وجود انتزاعی جفت ناممکن پنج‌دوری را.
- fallback طبق gate151: `kc-rotdefect32-3r` (paper اول، gate قبل از Lean).
- runner-up: `kc-linear4-w34` بدون تغییر.
- کدها در `hidden_files/gate151/`: ‏keccak.py، fast.py، hull.py، search1–7.py.
