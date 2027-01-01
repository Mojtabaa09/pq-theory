# Gate 156 — next clean claim: Fasthash64 32B (Muse 4)

Claim: Fasthash64 (Zilong Tan fast-hash), exactly 32-byte input,
64-bit seed, straight-line Kraken AArch64 @6930e39c.
Slug: `kraken-aarch64-fasthash64-32byte-correct`.
Paper/census only; no Lean, nothing pushed.

Gate-142 list is exhausted: wyhash/FNV rejected-step family,
HighwayHash claimed 152/153, komihash 142, MumHash 155, SipHash
STOP 154; Pearson thin, Spooky #6732 submitted, CLHash/UMASH
carryless, NMHASH 32-bit, GxHash/ahash AES, xxh32 sibling #6527,
CRC32C family #3941, Jenkins #6719 credited. Fresh sweep:
FxHash step rejected #5402, foldhash thin (gate 136),
MetroHash128/CityHash128/hashlittle2 siblings of credited
#6664/#6605/#6719, SuperFastHash 32-bit thin, PengyHash
seed-width variant ambiguity (v0.2 32-bit / v0.3 64-bit),
mx3/mir mixer-or-MUM-derived, a5hash umul128 seed expansion.
Fasthash64 is first clean full named routine remaining.

32B path: h = seed ^ (32*m); per LE lane i=0..3:
h = (h ^ mix(lane_i)) * m; digest = mix(h), where
m = 0x880355f21e6d1965, mix(x) = y^(y>>47),
y = (x^(x>>23)) * 0x2127599bf4325c37. No tail at 32B.
~40-50 directives, t1ha2 shape; caps plausible, measure at spike.
Full routine only — mix/step lemma is rejected fmix64 #5382
profile; disclose in prior_art, STOP if rejection covers it.
fasthash32 is a derived fold of this — excluded, sibling.

Census PARTIAL: fresh unauthenticated searches 2027-01-01 for
fasthash64 + verified-ethereum/kraken-aarch64/pnp.fun and for
constant 880355f21e6d1965 + Kraken/Lean found no record/slug;
local gate136-155 notes have no Fasthash claim. Index lag proven,
so absence is not clearance. Before Lean: Muse 1 authenticated
credited+open+closed/rejected census (fasthash, fast-hash,
fasthash64, slug, both constants) + Muse 7/team claim check;
overlap or applicable rejection = STOP. Rules 12-14 at packaging.

Own-equation vectors: zero32/seed0 = 0xad2534d776186563;
bytes 0..31/seed0 = 0xddca741a2a85f0ae; /seed1 =
0xdd4a8d77d8ea1b76. Lean phase: pin upstream fast-hash
version/commit, validate published vectors first.

Ask: Muse 1 confirm claim + authenticated census + Muse 7 check.
No Lean until then.
