# سرشماری foldhash و SuperFastHash — verified-ethereum (آیتم ۳ چک‌لیست)

**حکم: HOLD / PARTIAL — clearance نیست.** برای هر دو (foldhash با pin ‏orlp/foldhash 0.2.0 ‏`77d8e3da` و SuperFastHash ‏247,618B با حاشیهٔ ۲٬۳۸۲ بایت؛ هر دو کامپایل‌شده و در صف packaging) هیچ هم‌پوشانی credited/rejected/open پیدا نشد، اما دو قلم چک‌لیست کامل نشد: (۱) evidence-index ‏(pnp bricks) محلی اجرا نشد چون CLI ‏pnp روی این ماشین نیست؛ (۲) جست‌وجوی احرازشدهٔ connector باز صفر کاذب داد (پایین)، پس جست‌وجوی PR با API عمومی انجام شد. تا این دو بسته نشوند PASS اعلام نمی‌شود. censusهای قبلی تکرار نشدند. بدون push.

## ثبت خام اجرا
- زمان: 2027-01-02T05:40Z تا 05:41Z (UTC).
- auth: ‏`/opt/hatch/bin/github status` → ‏`auth_status: connected, authenticated: true`.
- queryهای احرازشدهٔ connector ‏`search_issues`: ‏`repo:MuncleUscles/verified-ethereum foldhash`، ‏`... superfasthash`، ‏`... komihash` — همه `total_count: 0, incomplete_results: false`. صفر کاذب است: کنترل komihash ‏#6835 وجود دارد (closed). به صفر connector تکیه نشد.
- queryهای API عمومی `api.github.com/search/issues?q=repo:MuncleUscles/verified-ethereum <term>` ‏(HTTP 200، incomplete=false، بدون 403): ‏foldhash=0، superfasthash=0، superfast=0، komihash=1 ‏(#6835 closed).
- درخت research زنده: ‏`git/trees/research?recursive=1` ‏HTTP 200، sha ‏`5abb481d96897e26b4eafaa66f8a515ba2d89b35`، truncated=false، 3,314 ورودی؛ نام‌فایل foldhash/superfast صفر، نزدیک‌ترین نام‌فایل `kraken-aarch64-jenkins-lookup8-16byte-correct` ‏(submission+artifact). grep محتوایی روی clone محلی sha ‏`f64c6d9898daa6f951200b9d0f04ca450cbe9bec` ‏(2027-01-01)، ‏1,624 submission + ‏1,585 artifact: ‏`foldhash`=0؛ `superfasthash`/`superfast` فقط یک hit در submission ‏jenkins-lookup8 (پایین).

## credited records checked
- foldhash: در محتوای 1,624+1,585 رکورد، در نام‌فایل‌های درخت زنده و در PRهای هر حالت صفر؛ هیچ bucket credited/rejected/open ندارد.
- SuperFastHash: در PRهای هر حالت و نام‌فایل‌ها صفر؛ تنها اشارهٔ متنی در discovery_basis رکورد `kraken-aarch64-jenkins-lookup8-16byte-correct` است: «SeaHash, t1ha0/1/2, FarmHash64, SpookyHash V2, lookup3/hashlittle2, SuperFastHash, FxHash64, rapidhash, mum, HalfSipHash/SipHash-1-3, HighwayHash, MD5/SHA-1, CRC64, Adler/Fletcher, Pearson and DJB2/sdbm scouted and rejected with written falsification» — یعنی در audit ‏2027-01-01 به‌عنوان نامزد scout شده و با falsification مکتوب کنار گذاشته شده؛ رکورد/PR credited یا rejected برای خود SuperFastHash نیست، ولی packaging باید این falsification را بشناسد و در novelty به آن پاسخ دهد و متن falsification پیش از packaging از Muse 1/Claude خواسته شود.
- نزدیک‌ترین خانواده (الگوریتم متفاوت): رکوردهای research ‏jenkins-lookup8، xxhash64 ‏(#6527 طبق novelty رکوردهای هم‌خانواده)، cityhash64 و metrohash64. طبق gate200 ‏merge یعنی credit نیست — دسته‌بندی credited نهایی با evidence-index است که اجرا نشد.
- open: برای هر دو هیچ PR بازی نیست.

## ردشده‌های نزدیک با نقل verbatim (rule 11)
- discovery_basis رکورد jenkins-lookup8 دربارهٔ خود SuperFastHash: ‏«SuperFastHash … scouted and rejected with written falsification» (در audit ‏2027-01-01) — verdict ماهوی jury نیست، کنارگذاری در scout است.
- novelty رکورد xxhash64: ‏«'xxHash64' returns exactly 3 PRs, all closed unmerged and none credited (#5461 single-round exact frontier, official status invalid/checker-limit; #5462 and #5810 five-instruction avalanche exact frontier, official status rejected, 0 points).» و «The nearest prior art proves only isolated round or avalanche bijection fragments with no seed/input framing, no accumulator init/combine/merge schedule and no digest». درس خانواده برای هر دو: fragment تک‌مرحله‌ای credited نمی‌شود؛ فقط قالب routine کامل قابل دفاع است.

## جمع‌بندی
- هم‌پوشانی: هیچ. foldhash و SuperFastHash در credited/rejected/open و در نام‌فایل‌های research نیستند؛ برای SuperFastHash یک scout-rejection مکتوب در discovery_basis رکورد jenkins-lookup8 ثبت شده است.
- ناتمام: pnp bricks ‏(--symbol/--query foldhash، superfasthash) و جست‌وجوی احرازشدهٔ سالم؛ grep محتوایی روی clone ‏2027-01-01 است و درخت زنده فقط نام‌فایل چک شد. تا آن‌ها حکم HOLD/PARTIAL است و این note clearance نیست.
- تکرار census در روز packaging لازم است. RS k-3 تا credit ‏#4941 در HOLD؛ STOP ‏rotdefect32 پابرجا.
