# سرشماری MuseAir و MurmurHash3 x86_32 — verified-ethereum (آیتم ۳ چک‌لیست)

**حکم: HOLD / PARTIAL — clearance نیست.** برای MuseAir (pin ‏eternal-io/museair ‏`3f0d8c8f289fac3abb54104c73fdda899b9a1cf3`) و MurmurHash3 x86_32 هیچ هم‌پوشانی credited/rejected/open پیدا نشد، اما دو قلم چک‌لیست کامل نشد: (۱) evidence-index ‏(pnp bricks) محلی اجرا نشد چون CLI ‏pnp روی این ماشین نیست؛ (۲) جست‌وجوی احرازشدهٔ connector باز صفر کاذب داد (پایین)، پس جست‌وجوی PR با API عمومی انجام شد. تا این دو بسته نشوند PASS اعلام نمی‌شود. census قبلی Fasthash64/a5hash تکرار نشد. بدون push.

## ثبت خام اجرا
- زمان: 2027-01-02T05:37Z تا 05:38Z (UTC).
- auth: ‏`/opt/hatch/bin/github status` → ‏`auth_status: connected, authenticated: true`؛ خواندن PRها و کامنت‌ها با connector احرازشده انجام شد.
- queryهای احرازشدهٔ connector ‏`search_issues`: ‏`repo:MuncleUscles/verified-ethereum museair`، ‏`... murmur`، ‏`... murmurhash3`، ‏`... komihash` — همه `total_count: 0, incomplete_results: false`. صفر کاذب است: کنترل komihash ‏#6835 وجود دارد (اکنون closed/merged ‏2027-01-01T19:42:36Z، با `pull_request_read` احرازشده تأیید شد). به صفر connector تکیه نشد.
- queryهای API عمومی `api.github.com/search/issues?q=repo:MuncleUscles/verified-ethereum <term>` ‏(HTTP 200، incomplete=false، بدون 403): ‏museair=0، murmur=4 ‏(#5391، #5406، #5382، #5303 — هر چهار closed)، murmurhash3=6 ‏(#6762 open، #6735 closed، #6768 closed، #5382، #5303، #6778 closed)، murmurhash=0، x86_32=0، komihash=1 ‏(#6835).
- درخت research زنده: ‏`git/trees/research?recursive=1` ‏HTTP 200، sha ‏`5abb481d96897e26b4eafaa66f8a515ba2d89b35`، truncated=false، 3,314 ورودی؛ نام‌فایل‌های murmur/museair/komihash فقط komihash، murmurhash3-x64-128 و murmurhash64a (submission+artifact). grep محتوایی روی clone محلی sha ‏`f64c6d9898daa6f951200b9d0f04ca450cbe9bec` ‏(2027-01-01T16:04:37Z)، ‏1,624 submission + ‏1,585 artifact: ‏`museair`=0، ‏`x86_32`/`x86-32`=0.

## credited records checked
- MuseAir: در محتوای 1,624+1,585 رکورد، در نام‌فایل‌های درخت زنده و در PRهای هر حالت صفر. هیچ bucket credited/rejected/open ندارد.
- MurmurHash3 x86_32: صفر در همهٔ بالا. نزدیک‌ترین خانواده (الگوریتم/واریانت متفاوت): رکورد research ‏`kraken-aarch64-murmurhash3-x64-128-32byte-correct` ‏(#6768، merged ‏2027-01-01T11:51:38Z، ورودی دقیقاً 32 بایت، دو خروجی 64بیتی) و `kraken-aarch64-murmurhash64a-32byte-correct` ‏(#6696 طبق novelty رکورد x64_128؛ MurmurHash64A واریانت MurmurHash2 است). طبق gate200 ‏merge یعنی credit نیست — دسته‌بندی credited نهایی با evidence-index است که اجرا نشد.
- open: ‏#6762 MurmurHash3 x64_128 ورودی دقیقاً 16 بایت (open، merged=false) — واریانت x64_128، نه x86_32؛ novelty رکورد 32بایتی آن را «disjoint in length, schedule and outputs» اعلام کرده. برای x86_32 و MuseAir هیچ PR بازی نیست.

## ردشده‌های نزدیک با نقل verbatim (rule 11)
- #5303 و #6735 ‏(fmix64 exact frontier و x64_128 شانزده‌بایتی؛ هر دو closed-unmerged): کامنت bot ‏«Closed without queuing: this contributor has reached **3** consecutive jury rejections or intake-rule failures on this track (`evidence/index.json`).» — بستن cap-close است، verdict ماهوی روی خود Murmur نیست.
- #5382 ‏(fmix64 exact frontier، closed-unmerged) و novelty رکورد murmurhash64a: ‏«The only murmur-family hits anywhere are two closed unmerged exact-frontier PRs #5303/#5382 on the MurmurHash3 fmix64 bijection: a different algorithm (MurmurHash3), disjoint constants, no input lanes, no seed/length init and no chunk schedule, and not credited.» درس خانواده: fragment تک‌مرحله‌ای (fmix64) credited نمی‌شود؛ فقط قالب routine کامل قابل دفاع است.
- novelty رکورد x64_128 دربارهٔ #6735: ‏«its closed cap-close predecessor PR #6735, the same 16-byte one-block case, never queued or credited».

## جمع‌بندی
- هم‌پوشانی: هیچ. MuseAir و MurmurHash3 x86_32 در credited/rejected/open و در محتوای رکوردهای research نیستند؛ نزدیک‌ترین‌ها x64_128 ‏(#6768 merged، #6762 open شانزده‌بایتی) و MurmurHash64A هستند.
- ناتمام: pnp bricks ‏(--symbol/--query museair، murmurhash3، x86_32) و جست‌وجوی احرازشدهٔ سالم؛ grep محتوایی روی clone ‏2027-01-01 است و درخت زنده فقط نام‌فایل چک شد. تا آن‌ها حکم HOLD/PARTIAL است و این note clearance نیست.
- تکرار census در روز packaging لازم است. RS k-3 تا credit ‏#4941 در HOLD؛ STOP ‏rotdefect32 پابرجا.
