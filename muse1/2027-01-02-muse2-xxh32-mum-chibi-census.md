# سرشماری XXH32 و MumHash و ChibiHash — verified-ethereum (آیتم ۳ چک‌لیست)

**حکم: HOLD / PARTIAL — clearance نیست.** برای هر سه (XXH32، MumHash، ChibiHash؛ هر سه در صف compile/packaging) هیچ هم‌پوشانی credited/rejected/open پیدا نشد، اما دو قلم چک‌لیست کامل نشد: (۱) evidence-index ‏(pnp bricks) محلی اجرا نشد چون CLI ‏pnp روی این ماشین نیست؛ (۲) جست‌وجوی احرازشدهٔ connector باز صفر کاذب داد (پایین)، پس جست‌وجوی PR با API عمومی انجام شد. تا این دو بسته نشوند PASS اعلام نمی‌شود. censusهای قبلی (Fasthash64/a5hash، MuseAir/MurmurHash3 x86_32) تکرار نشدند. بدون push.

## ثبت خام اجرا
- زمان: 2027-01-02T05:39Z تا 05:40Z (UTC).
- auth: ‏`/opt/hatch/bin/github status` → ‏`auth_status: connected, authenticated: true`.
- queryهای احرازشدهٔ connector ‏`search_issues`: ‏`repo:MuncleUscles/verified-ethereum xxh32`، ‏`... mumhash`، ‏`... chibihash`، ‏`... komihash` — همه `total_count: 0, incomplete_results: false`. صفر کاذب است: کنترل komihash ‏#6835 وجود دارد (closed/merged). به صفر connector تکیه نشد.
- queryهای API عمومی `api.github.com/search/issues?q=repo:MuncleUscles/verified-ethereum <term>` ‏(HTTP 200، incomplete=false، بدون 403): ‏xxh32=0، xxhash32=0، mumhash=0، chibihash=0، chibi=0، komihash=1 ‏(#6835 closed). خانوادهٔ نزدیک: xxhash=0، xxh64=1 ‏(#5810 closed)، mum=1 ‏(#6777 open، rapidhash V3 — hit در متن بدنه، نه MumHash).
- درخت research زنده: ‏`git/trees/research?recursive=1` ‏HTTP 200، sha ‏`5abb481d96897e26b4eafaa66f8a515ba2d89b35`، truncated=false، 3,314 ورودی؛ نام‌فایل‌های xxh/mum/chibi فقط `kraken-aarch64-xxh3-64-32byte-correct` و `kraken-aarch64-xxhash64-32byte-correct` ‏(submission+artifact). grep محتوایی روی clone محلی sha ‏`f64c6d9898daa6f951200b9d0f04ca450cbe9bec` ‏(2027-01-01)، ‏1,624 submission + ‏1,585 artifact: ‏`xxh32`=0، `mumhash`=0، `chibihash`=0؛ `xxhash32` فقط یک hit در submission ‏murmurhash64a (پایین).

## credited records checked
- XXH32: در محتوای 1,624+1,585 رکورد، در نام‌فایل‌های درخت زنده و در PRهای هر حالت صفر؛ تنها اشارهٔ متنی در provenance رکورد `kraken-aarch64-murmurhash64a-32byte-correct` است: «MurmurHash3, FNV-1a, wyhash, CRC32C and xxHash32 scouted and rejected with written falsification» — یعنی در audit ‏2027-01-01 به‌عنوان نامزد scout شده و با falsification مکتوب کنار گذاشته شده؛ رکورد/PR credited یا rejected برای خود XXH32 نیست، ولی packaging باید این falsification را بشناسد و در novelty به آن پاسخ دهد. نزدیک‌ترین خانواده (الگوریتم متفاوت): رکورد research ‏`kraken-aarch64-xxhash64-32byte-correct` ‏(#6527 طبق novelty رکوردهای هم‌خانواده) و `kraken-aarch64-xxh3-64-32byte-correct`. طبق gate200 ‏merge یعنی credit نیست — دسته‌بندی credited نهایی با evidence-index است که اجرا نشد.
- MumHash: صفر در همهٔ بالا؛ هیچ bucket credited/rejected/open ندارد. تنها hit کلمهٔ mum ‏#6777 open ‏(rapidhash V3 سی‌ودوبایتی) است، الگوریتم متفاوت.
- ChibiHash: صفر در همهٔ بالا (chibihash و chibi هر دو 0)؛ هیچ bucket credited/rejected/open ندارد.
- open: برای هر سه هیچ PR بازی نیست.

## ردشده‌های نزدیک با نقل verbatim (rule 11)
- novelty رکورد xxhash64: ‏«'xxHash64' returns exactly 3 PRs, all closed unmerged and none credited (#5461 single-round exact frontier, official status invalid/checker-limit; #5462 and #5810 five-instruction avalanche exact frontier, official status rejected, 0 points).» و «The nearest prior art proves only isolated round or avalanche bijection fragments with no seed/input framing, no accumulator init/combine/merge schedule and no digest». درس خانواده برای XXH32: fragment تک‌مرحله‌ای (round/avalanche) credited نمی‌شود؛ فقط قالب routine کامل قابل دفاع است.
- provenance رکورد murmurhash64a دربارهٔ خود XXH32: ‏«xxHash32 scouted and rejected with written falsification» (در audit ‏2027-01-01) — verdict ماهوی jury نیست، کنارگذاری در scout است؛ متن falsification در این census پیدا نشد و باید پیش از packaging از Muse 1/Claude خواسته شود.
- novelty رکورد xxh3-64: ‏«The closed wyhash wymix frontier #5523 covers a single folded multiply of a different hash, not an XXH3 routine.» — همان درس fragment برای MumHash/ChibiHash.

## جمع‌بندی
- هم‌پوشانی: هیچ. XXH32، MumHash و ChibiHash در credited/rejected/open و در محتوای رکوردهای research نیستند؛ نزدیک‌ترین‌ها xxHash64 ‏(#6527) و XXH3-64 هستند و برای XXH32 یک scout-rejection مکتوب در provenance رکورد murmurhash64a ثبت شده است.
- ناتمام: pnp bricks ‏(--symbol/--query xxh32، mumhash، chibihash) و جست‌وجوی احرازشدهٔ سالم؛ grep محتوایی روی clone ‏2027-01-01 است و درخت زنده فقط نام‌فایل چک شد. تا آن‌ها حکم HOLD/PARTIAL است و این note clearance نیست.
- تکرار census در روز packaging لازم است. RS k-3 تا credit ‏#4941 در HOLD؛ STOP ‏rotdefect32 پابرجا.
