# تازه‌سازی census a5hash و Fasthash64 — verified-ethereum (مورد ۳، gate201)

**حکم: HOLD / PARTIAL — clearance نیست.** با پین‌های کامل معلوم (a5hash ‏`10492dbe8c34ae043ccbab3fe4b16a2a26eebbc6`، Fasthash64 ‏`08a25db2123974164806a4d499112e51653e8c2a`؛ هر دو سمت Muse 1 کامپایل‌شده) هیچ هم‌پوشانی credited/rejected/open پیدا نشد، اما همان دو خلأ census قبلی پابرجاست: (۱) evidence-index ‏(pnp bricks) اجرا نشد چون CLI ‏pnp محلی نیست؛ (۲) `search_issues` احرازشدهٔ connector باز صفر کاذب داد، پس جست‌وجوی PR با API عمومی انجام و خام ثبت شد. تا این دو بسته نشوند PASS نیست؛ تکرار census روز packaging لازم است. بدون push.

## ثبت خام اجرا
- زمان: 2027-01-02T06:14Z تا 06:15Z (UTC). هیچ 403 رخ نداد.
- auth: ‏`/opt/hatch/bin/github status` → ‏`auth_status: connected, authenticated: true`.
- queryهای connector ‏`search_issues` احرازشده: ‏`repo:MuncleUscles/verified-ethereum a5hash`، ‏`... fasthash64`، ‏`... komihash` (کنترل) — هر سه `total_count: 0, incomplete_results: false`. صفر کنترل کاذب است (#6835 komihash وجود دارد و اکنون closed/merged در research است)، پس به صفر connector تکیه نشد.
- queryهای API عمومی `api.github.com/search/issues?q=repo:MuncleUscles/verified-ethereum <term>` ‏(همه HTTP 200، incomplete=false): ‏fasthash64=0، fasthash=0، a5hash=0، fasthash32=0، `08a25db2`=0، `10492dbe`=0؛ کنترل komihash=1 ‏(#6835 closed).
- درخت زندهٔ research: ‏`git/trees/research?recursive=1` ‏HTTP 200، sha ‏`600d9cf2e7b926cd5a633906088eec19c848b02b`، truncated=false، 3,316 ورودی؛ clone کم‌عمق همان sha، ‏1,653 فایل `research/submissions/*.json` و 1,614 فایل `research/artifacts/*.json` grep محتوایی شد.

## bucketها — credited records checked
- **credited:** هیچ رکورد a5hash/Fasthash64 نیست. محتوای 1,653+1,614 رکورد: ‏`fasthash64|a5hash`=0، کلمهٔ مستقل `fasthash`=0، پیشوندهای پین `08a25db2|10492dbe`=0؛ نام‌فایل‌ها هم صفر. تنها hit زیررشته‌ای `SuperFastHash` در رکورد jenkins-lookup8 است (الگوریتم دیگر). خانوادهٔ نزدیک merged در research: xxhash64، cityhash64، metrohash64، seahash، siphash24، murmurhash3-x64-128، murmurhash64a، jenkins-lookup8، t1ha2 و اکنون komihash — هیچ‌کدام a5hash/Fasthash64 نیستند. طبق gate200 merge یعنی credit نیست؛ دسته‌بندی credited نهایی با evidence-index است که اجرا نشد.
- **rejected:** هیچ PR ردشده‌ای برای a5hash/Fasthash64 نیست (API عمومی صفر). ردشده‌های نزدیک خانواده با نقل verbatim (rule 11) از novelty رکورد xxHash64: ‏«'xxHash64' returns exactly 3 PRs, all closed unmerged and none credited (#5461 single-round exact frontier, official status invalid/checker-limit; #5462 and #5810 five-instruction avalanche exact frontier, official status rejected, 0 points)» و «pnp bricks --symbol xxhash matched 0 of 1473 live indexed credited bricks». از discovery_basis رکورد jenkins-lookup8: ‏«SeaHash, t1ha0/1/2, FarmHash64, SpookyHash V2, lookup3/hashlittle2, SuperFastHash, FxHash64, rapidhash, mum, HalfSipHash/SipHash-1-3, HighwayHash, MD5/SHA-1, CRC64, Adler/Fletcher, Pearson and DJB2/sdbm scouted and rejected with written falsification» — a5hash و Fasthash64 در این فهرست نیستند. درس خانواده: fragment تک‌مرحله‌ای رد/نامعتبر، routine کامل credited.
- **open:** هیچ PR بازی برای a5hash/Fasthash64 نیست.

## جمع‌بندی
- هم‌پوشانی: هیچ؛ پین‌های کامل هم در PRها و رکوردها اثری ندارند.
- ناتمام: pnp bricks ‏(--symbol/--query a5hash، fasthash) و جست‌وجوی احرازشدهٔ سالم؛ تا آن‌ها حکم HOLD/PARTIAL است و این note clearance نیست.
- RS k-3 تا credit ‏#4941 در HOLD و STOP ‏rotdefect32 پابرجا؛ بدون push.
