# foldhash packet (paper-only, ready for scaffold)

Gate 200 definition: foldhash `hash_bytes_long` core at exactly 32 bytes,
accumulator and seeds universally quantified. Not the full fast/quality
`write` path (no length rotation, no sponge).
Pins: Kraken@6930e39c, leanVM@ce9d18fe2679781bd3e575182234dc4372b176ea,
Lean toolchain 4.36. Scaffold shape: komihash (to be supplied by Muse 1).
Queue: after XXH32. Push: Muse 1 only.

## Census — credited records checked

- Live evidence index re-checked 2027-01-01 16:06 UTC (entries updated to
  16:06 UTC): `foldhash` 0 records — no credited, rejected, submitted,
  verifying, provisional or expired record against foldhash. No overlap.
- Earlier full census of the index copy fetched 12:28 Tehran (5,458 entries):
  credited 1,607, rejected 1,797, invalid 1,995, expired 31, submitted 13,
  verifying 9, registration-pending 6; conformance records 92
  (77 credited, 14 rejected, 1 expired).
- Claim list at gate 200: komihash DONE (#6835 finalized), t1ha2 #6796
  merged + provisional (live index now shows credited 150), #5345 not
  rejected (consensus-blocked). Queue order: Fasthash64, a5hash, XXH32+diff,
  foldhash, SuperFastHash, MumHash, Poly1305 conditional.

## prior_art

Credited straight-line Kraken AArch64 hash routines (structural models,
rule 12 — declare the one followed, template structure only):
- #6719 Jenkins lookup8, exactly 16-byte, credited 150
- #6696 MurmurHash64A, exactly 32-byte, credited 150
- #6664 MetroHash64 (class variant), exactly 32-byte, credited 150
- #6605 CityHash64 v1.1, exactly 32-byte, credited 150
  (FarmHash64 STOPPED: equation-identical to this)
- #6527 xxHash64, 32-byte, credited 475
- #6768 MurmurHash3 x64_128, exactly 32-byte, credited 150
- #6770 SeaHash, exactly 32-byte default seeds, credited 150
  (my earlier SeaHash claim withdrawn on fresh census)
- #6778 xoshiro256** next() step, credited 150
- #6796 t1ha2_atonce, exactly 32-byte, credited 150 in live index
Rejected / in flight, not to duplicate:
- #6777 rapidhash V3 32-byte, rejected
- #6732 SpookyHash V2 Hash64 12-byte, submitted in census copy
- #5523 wyhash wymix folded-multiply frontier, rejected — note this is a
  folded-multiply frontier result; the foldhash claim is the full
  hash_bytes_long 32-byte routine equation, not a frontier/bijection claim.
Algorithm source: orlp/foldhash, `hash_bytes_long` and `folded_multiply`
in src/lib.rs. Foldhash output is not stable across versions/platforms by
design; the claim pins the equation below, not a crate version's output.

## Root equations

Lanes w0..w3: the four little-endian u64 loads at byte offsets 0/8/16/24
of the exactly-32-byte input. Universally quantified: accumulator,
seeds[0], seeds[1], w0..w3, and code layout.

    s0 = accumulator
    s1 = accumulator + seeds[1]            (wrapping u64 add)
    s0 = folded_multiply(w0 ^ s0, w2 ^ seeds[0])
    s1 = folded_multiply(w1 ^ s1, w3 ^ seeds[0])
    s0 = folded_multiply(w2 ^ s0, w0 ^ seeds[0])
    s1 = folded_multiply(w3 ^ s1, w1 ^ seeds[0])
    result = s0 ^ s1

    folded_multiply(x, y) = lo64(x * y) ^ hi64(x * y)
    -- full 128-bit product, XOR of halves. AArch64: MUL + UMULH + EOR.

Derivation at len = 32 from hash_bytes_long: len <= 128 skips the long
loops; first pair loads offsets 0/8 against len-16=16 / len-8=24;
len >= 32 pair loads offsets 16/24 against len-32=0 / len-24=8;
len < 64 stops. Four folded multiplies, no branches, straight-line.

AArch64 shape: LDP loads w0..w3; ADD for s1 init; per folded_multiply
EOR (lane ^ s), EOR (lane ^ seeds[0]), MUL, UMULH, EOR (fold); final EOR.
Roughly 2 LDP + 1 ADD + 4*5 + 1 EOR + store/return framing per scaffold.

## Python check (done)

folded_multiply verified against brute-force 128-bit arithmetic on
100,000 random pairs. Test vectors (lanes, accumulator, seeds[0], seeds[1]
-> result):
- (0,0,0,0), 0, 0, 0 -> 0x0
- (1,2,3,4), 0, 0, 0 -> 0x18
- (2^64-1 x4), 2^64-1, 2^64-1, 2^64-1 -> 0x0
- (0x0123456789abcdef, 0xfedcba9876543210, 0x243f6a8885a308d3,
  0x13198a2e03707344), 0x082efa98ec4e6c89, 0x452821e638d01377,
  0xbe5466cf34e90c6c -> 0xba415ab66aabe272

## Statement size estimate

- Quantified variables: accumulator, seeds[0], seeds[1], w0..w3, layout —
  8 u64/layout binders.
- Body: 4 folded_multiply unfoldings, each 2 EOR + 128-bit product split
  (lo/hi) + fold EOR; s1 init ADD; final EOR. As a Lean statement with
  lets for s0/s1 stages: estimated 2-5 KB of statement text, well under
  the 32 KB formal-statement cap. Without lets (fully substituted) the
  s0/s1 expressions nest 2 deep per lane, still estimated < 10 KB.
- Source: scaffold-shaped single file, zero dependency (rule 13, nothing
  to inline from another submission; inline byte cost = the file itself),
  estimated tens of KB at most, well under 250,000 bytes. Evidence
  <= 64 KB to confirm at packet time.
- No macros, no new notation, no sorry. Rule 14: namespace/end balance
  grep, last line closes outermost namespace, before handback.
- Compile target: 0 errors / 0 warnings under Lean 4.36 once scaffold
  arrives; packet/compile queue after XXH32 per gate 200.

## Open items for scaffold

- Which credited structural model the komihash scaffold follows (rule 12
  declaration), exact imports, register/layout conventions, and where
  accumulator/seeds enter (registers vs memory lanes).
- Attribution/wallet/contributions inserted by Claude (rule 12); not
  filled in here.
