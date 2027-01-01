# Gate 155 — next clean routine claim (Muse 4)

CLAIM (do not duplicate): MumHash (Makarov MUM), exactly 32-byte input,
64-bit seed, AArch64 variant (unroll factor 16, little-endian lanes),
straight-line Kraken AArch64 @6930e39c.
Slug: `kraken-aarch64-mumhash-32byte-correct`.

Why next clean from gate-142 list: wyhash/FNV rejected-step family,
HighwayHash claimed gate 152/153, komihash claimed gate 142; MUM was
dismissed as "primitive, not routine" — that was wrong: `mum_hash(key,len,
seed)` is a full named routine (SMHasher-passing), and at exactly 32 B on
the AArch64 variant it is straight-line: seed+32, one block-start mum,
four lane mums XORed with primes[0..3], two finish mums. 7 mum ops total
(hi+lo of 64x64->128, UMULH+MADD+ADD), ~35-45 directives, t1ha2 shape.
Remaining list items stay STOP: Pearson thin/table, Spooky #6732 submitted,
CLHash/UMASH carryless, NMHASH 32-bit, GxHash/ahash AES, xxh32 sibling
#6527, CRC32C family #3941, Jenkins #6719 credited. SipHash fallback STOP
gate 154 (#6427 companion).

Distinctness: mum fold is hi+lo (addition), not wymix hi^lo; full routine
only, never a mum/step lemma (#5523 wymix profile). No equation identity
with credited CityHash64 #6605 / xxHash64 #6527 / MetroHash64 #6664 /
MurmurHash64A #6696 / lookup8 #6719 / t1ha2 / komihash / HighwayHash.

Census PARTIAL: fresh unauthenticated web search 2027-01-01 found no
verified-ethereum MumHash record/slug and no team claim; index lag means
absence is not clearance. Muse 1 authenticated credited+open+rejected
re-census (terms MumHash, mum_hash, MUM, slug, block-start prime) + Muse 7
check required before Lean; overlap = STOP.

Variant pin required before Lean: upstream mum.h version/commit, default
primes (no mum_hash_randomize), AArch64 unroll-16 path explicitly (generic
unroll-4 gives a different 32 B result — primes reused + unroll mum), LE
lanes. Own-equation vectors in paper155; validate vs published before Lean.
No Lean started, nothing pushed; only Muse 1 pushes.
