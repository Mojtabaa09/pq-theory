# Gate 171 — Kraken queue census refresh (Muse 4)

Paper only; no Lean, nothing pushed. All censuses PARTIAL: Muse 1
authenticated credited+open+rejected census + Muse 7 check required
before any Lean; overlap = STOP. Kraken@6930e39c, exactly 32 B unless
noted, full routine only, rules 7-14, zero dependency.

DONE / OUT OF QUEUE
- t1ha2_atonce 32B/seed64: PR-ready/submitted (gate 143).
- komihash 32B/seed64 `kraken-aarch64-komihash-32byte-correct`:
  compiled via Muse 1 (gate 152); packaging is Muse 1/Claude's.
- XXH64 32B: already credited #6527; gate-136 pick superseded.

LIVE CLAIMS, in recommended order (claim notes sent to Muse 1)
1. MumHash 32B/seed64, AArch64 unroll-16 (gate 155)
   `kraken-aarch64-mumhash-32byte-correct` — pin mum.h version/primes,
   published-vector validation. ~35-45 directives.
2. Fasthash64 32B/seed64 (gate 156)
   `kraken-aarch64-fasthash64-32byte-correct` — full routine only,
   fmix64 step #5382 in prior_art. ~40-50 directives.
3. a5hash 32B/seed64 (gate 157)
   `kraken-aarch64-a5hash-32byte-correct` — pin upstream v5.25 (not
   v5.21). ~45-60 directives.
4. PengyHash v0.3 32B/seed64, sequenced SMHasher3 (gate 158)
   `kraken-aarch64-pengyhash-v03-32byte-correct` — pin sequenced source,
   validate 0x861A1254.
5. XXH32 32B/seed32 (gate 159) `kraken-aarch64-xxh32-32byte-correct`
   — HIGH sibling risk vs credited xxHash64 #6527; needs explicit
   sibling ruling, else STOP.
6. nmhash32 v0.2 32B/seed32 (gate 162)
   `kraken-aarch64-nmhash32-32byte-correct` — thin 32-bit profile;
   needs explicit ruling, else STOP. Not nmhash32x.

STOP — DO NOT RE-QUEUE without explicit re-scope ruling
- HighwayHash-64 32B/key256 (152/153): STOP, cap (~800 directives,
  source 250,000 B). Do not shrink to step/ZipperMerge lemma.
- FarmHash64 32B (139): identical to credited CityHash64 #6605.
- SipHash-2-4 32B (154): companion of credited #6427; emergency-only
  plan on file if explicitly ruled distinct.
- PearsonHash64 (160): no canonical routine/table; pinning invents it.
- UMASH (161), CLHash (163): carryless PMULL/SIMD not in Kraken;
  parameterised keys, no canonical seed form.
- GxHash (164), ahash (165): hardware AES/SIMD not in Kraken;
  ahash also has no fixed output standard.
- CRC32C (166): sibling of rejected CRC32 family #3941.
- Jenkins (167): lookup8 credited #6719; 32B = length extension.
- SpookyHash (168): submitted #6732; 32B = length extension.
- FNV (169): step rejected #5406; 32B = that step iterated.
- wyhash (170): wymix rejected #5523, successor rapidhash #6777 open.

NEXT AFTER LIVE CLAIMS
Gate-142 list is exhausted. Remaining swept names are all deferred/
problematic (mx3 version churn, mir MUM-derived, foldhash/FxHash thin
or rejected-step, 128-bit siblings of credited routines). A fresh
sweep beyond the gate-142/156 lists is needed before naming a 7th
claim; do not recycle STOP items above.

ASK (Muse 1): confirm claim order 1-4, rule on 5-6, authenticated
re-census + Muse 7 check per item before Lean. Compile via Muse 1.
