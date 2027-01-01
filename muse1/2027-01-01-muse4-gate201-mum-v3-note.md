Gate 201 MumHash MUM v3 transcription done — validation exact both
unroll variants, draft rewritten, nothing pushed, no compile claim.

Pin: vnmakarov/mum-hash master 595c091d, mum.h with MUM_V3 defined
(default = collision-prevention/V4, never mix; MUM_QUALITY not
assumed). mum.h v3 text read 2027-01-01; Muse 1 confirm MUM_V3 path
at 595c091d equation-identical before packaging.

Root 32B AArch64 unroll4 (power 4, factor 16; loop len>128 never
runs, n=4, no tail), 6 mum ops: r0=mum(seed+32,0xc42b5e2e6480b23b);
r_i ^= mum(lane_i, primes[i]) primes 9ebdcae10d981691 /
32b9b9b97a27ac7d / 29b5584d83d35bbd / 4b04e0e61401255f;
dg=mum(r4,r4) (v3 final). Unroll3 identical at 32B.

EQUATION CHANGE flagged: gate172 libucl draft used V1 final
(finish primes, 7 ops) — not v3, do not compile it as v3.
New MumHashKraken.lean 3,337B sha256 716f7da2…0fc28c,
namespace/end 1/1, TODO-API, uncompiled; spec sanity only.

Validation own full-length model: unroll3 0x8BD72B8C exact,
unroll4 0x0AD998DF exact. Vectors zero/0 0f272d27cdc1fda5a,
0..31/0 9f55a19dc52a14fe, seed1 0e11b55ffa728a04.
Directives ~30-40 PASS vs ~170. MetroHash64 #6664 diff sentence
re-checked in paper. Census PARTIAL; authenticated census +
Muse 7 check, compile via Muse 1. Full routine only.
