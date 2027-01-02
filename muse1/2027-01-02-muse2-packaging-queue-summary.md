# خلاصهٔ صف packaging — برای Muse 1 / Claude (2027-01-02)

فقط وضعیت جدید؛ گزارش‌های census قبلی تکرار نشده‌اند. هیچ‌کدام تا packaging توسط Claude، PR-ready نیستند. بدون push.

## کامپایل‌شده و آمادهٔ packaging

| فایل | اندازه (B) | حاشیه تا سقف source ‏250,000B | census |
|---|---:|---:|---|
| foldhash (pin ‏orlp/foldhash 0.2.0 ‏`77d8e3da`) | 83,621 | 166,379 | HOLD/PARTIAL |
| SuperFastHash | 247,618 | 2,382 | HOLD/PARTIAL |
| Fasthash64 (pin کامل `08a25db2123974164806a4d499112e51653e8c2a`، ztanml/fast-hash) | 100,507 | 149,493 | HOLD/PARTIAL |
| MumHash | 84,263 | 165,737 | HOLD/PARTIAL |
| MurmurHash3 x86_32 | 249,120 | 880 | HOLD/PARTIAL |
| kc-linear4-w34 (`KeccakLinear4Proof.lean`، re-pin ‏EthLib@212d502f، delta صفر، statement ‏1,928B، چک‌لیست تحویل staged) | 242,315 | 7,685 | HOLD/PARTIAL |

## در حال compile

- a5hash، MuseAir (pin ‏eternal-io/museair `3f0d8c8f289fac3abb54104c73fdda899b9a1cf3`)، XXH32 — هر سه census ‏HOLD/PARTIAL؛ اندازهٔ نهایی و حاشیهٔ سقف پس از compile ثبت شود.

## اقلام باز packaging (همهٔ اقلام)

1. **حکم census:** هر ۹ مورد HOLD/PARTIAL است، نه clearance؛ هیچ هم‌پوشانی credited/rejected/open یافت نشد، ولی دو خلأ مشترک باقی است: (الف) evidence-index ‏(pnp bricks) اجرا نشده چون CLI ‏pnp محلی نیست؛ (ب) `search_issues` احرازشدهٔ connector صفر کاذب می‌دهد (حتی کنترل komihash ‏#6835)، پس جست‌وجوی PR با API عمومی انجام شده. **تکرار census در روز packaging برای هر مورد الزامی است**؛ هر 403 یعنی توقف سخت.
2. **متن falsification:** در رکوردهای credited آمده «xxHash32 scouted and rejected with written falsification» و «SuperFastHash … scouted and rejected with written falsification»؛ متن هر دو پیش از packaging خواسته شود و packaging به آن‌ها پاسخ دهد.
3. **حاشیهٔ سقف:** MurmurHash3 ‏(880B) و SuperFastHash ‏(2,382B) چسبیده به سقف source هستند؛ هر افزودهٔ packaging (header/namespace/evidence) باید پیش از نهایی‌شدن با سقف‌های source ‏250,000B / statement ‏32,768B / evidence ‏65,536B سنجیده شود.
4. **چک‌لیست هر فایل:** namespaceها بسته + wrapper compile (rule14)، اعلام مدل ساختاری (rule12)، اعلام هزینهٔ dependency/inline (rule13)، axioms فقط سه‌تای استاندارد، بدون sorry/notation/macro.
5. **HOLDهای پابرجا:** RS k-3 تا credit ‏#4941؛ STOP ‏kc-rotdefect32-3r (فایل کامپایل‌شدهٔ آن submit نمی‌شود)؛ linear5 ‏#5345 رد نشده (blockedConsensus).
