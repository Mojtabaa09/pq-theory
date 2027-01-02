# ازسرگیری gate201 — pin کامل Fasthash64 + note آماده‌سازی re-census linear4

## ۱) pin کامل Fasthash64 برای پیشوند 08a25db2 — حل شد از منبع تأییدشده

- **pin کامل: `08a25db2123974164806a4d499112e51653e8c2a`**
- مخزن upstream: `ztanml/fast-hash` (Zilong Tan، مرجع fasthash64/fasthash32).
- روش تأیید (2027-01-02T05:3xZ): connector احرازشدهٔ GitHub،
  `list_commits {owner:"ztanml", repo:"fast-hash", sha:"08a25db2", perPage:1}`
  دقیقاً یک commit برگرداند: sha کامل بالا، پیام `init`، نویسنده Zilong Tan،
  تاریخ `2018-10-22T16:18:00Z`،
  html_url: https://github.com/ztanml/fast-hash/commit/08a25db2123974164806a4d499112e51653e8c2a
- تطابق مستقل: تاریخ 2018-10-22 با ارجاع pin در بازتولید SMHasher3
  (thomasahle.com، «pinned to upstream commit 08a25db2 (2018-10-22)»)
  یکی است؛ head جایگزین نشده و چیزی حدس زده نشده.
- کنترل محتوا روی همان sha: `get_file_contents fasthash.c @08a25db2…`
  موفق (blob SHA `48e16ce56fe90f375ed9f52700facf3f1ca12590`)؛ فایل همان
  پیاده‌سازی مرجع است: `mix` با شیفت‌های 23/47 و ثابت
  `0x2127599bf4325c37`، `fasthash64` با `m = 0x880355f21e6d1965` و
  `h = seed ^ (len * m)`.
- census Fasthash64/a5hash تکرار نشد؛ حکم HOLD/PARTIAL پابرجاست (pnp bricks
  و جست‌وجوی احرازشدهٔ سالم هنوز بازند؛ این pin آن‌ها را نمی‌بندد).

## ۲) note آماده‌سازی re-census روز packaging برای kc-linear4-w34

هدف: در روز packaging، قبل از هر READY/PR، census خطی چهار‌دوری یک بار
دیگر روی دادهٔ زندهٔ همان روز اجرا شود (قاعدهٔ P/8)؛ این note فقط
آماده‌سازی است، census امروز تکرار نشد. فایل مبنا:
`KeccakLinear4Proof.lean` ‏242,315B، sha256 `00740f03…`، ریشه
`KeccakLinear4.result` ‏(W≥34 چهار دور)، کامپایل و re-pin روی
EthLib@212d502f در gate200.

### queryهای دقیق (همان روز، با ثبت UTC/auth/query خام)
- PRها (API عمومی، چون جست‌وجوی احرازشدهٔ connector صفر کاذب داد):
  `repo:MuncleUscles/verified-ethereum` + هر یک از:
  `linear trail`، `linear trails`، `keccak linear`، `four round linear`،
  `4-round`، `W=34`، `34` همراه `keccak`، `multiround`، `thin return`.
  برای keccak-proving هم همان عبارت‌ها روی مخزن آن ترک.
- درخت research زنده: `git/trees/research?recursive=1` (ثبت sha و
  truncated) و grep محتوایی `research/submissions/*.json` +
  `research/artifacts/*.json` برای: `linear`، `trail`، `34` در بافت
  چهار دور، `multiround`، `thin-return`، `chi-weight`.
- evidence-index: `pnp bricks --symbol keccak` و `--query linear trail`
  (اگر CLI در دسترس بود؛ اگر نبود، مثل census قبلی HOLD/PARTIAL ثبت شود،
  نه PASS).
- هر 403 یعنی توقف کامل و ثبت PARTIAL؛ صفر connector به‌تنهایی معتبر نیست
  (کنترل مثبت: یک رکورد شناخته‌شده مثل #6835 یا #5345 باید پیدا شود).

### رکوردهایی که باید دوباره بررسی شوند
- credited نزدیک: `keccak-f1600-linear-trails-multiround` (کف 32 و
  limitation صریح «higher-round minima remain open…»)،
  `keccak-linear-thin-return`، `t2-theta-adjoint-linear-mask-weight-budget`،
  `keccak-chi-weight-leakage-exact-frontier`، #2616، #3494.
- خودمان: linear5 ‏#5345 (پنج دور W≥40، blockedConsensus، ردنشده) — نباید
  چهار دور ≥34 را نتیجه بدهد؛ وضعیت همان روزش دوباره خوانده شود.
- ردشده‌های نقل‌شده: #3662 و #3902 («rejected … on merit/novelty»)،
  #167، #568 — verdict و وضعیت closed-unmerged دوباره تأیید شود.
- هر رکورد/PR تازه‌ای که بین 2027-01-01 و روز packaging با عبارت‌های بالا
  ظاهر شده، با دسته‌بندی credited/rejected/open و نقل verdict.

### شرایط STOP
- هر credited/open تازه‌ای که چهار دور خطی W≥34 (یا قوی‌تر) را بدهد، یا
  limitation رکورد multiround بسته شده باشد → STOP، packaging نه.
- هم‌پوشانی با #5345 به‌طوری‌که 4r از 5r نتیجه شود → STOP.
- census ناقص (403، نبود pnp، صفر کاذب بدون کنترل مثبت) → HOLD/PARTIAL،
  clearance اعلام نشود و READY صادر نشود.
- تغییر sha فایل یا pin EthLib نسبت به gate200 → کامپایل و wrapper
  دوباره قبل از هر ادعای READY (rule14).

بدون push/PR/comment/signing؛ RS k-3 تا credit ‏#4941 در HOLD و STOP
rotdefect32 پابرجاست.
