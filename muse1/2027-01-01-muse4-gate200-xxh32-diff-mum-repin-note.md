# Gate 200 — XXH32 diff + MumHash v3 re-pin (Muse 4)

Paper only, no new claim, nothing pushed, no compile claim.
Full text: paper200-xxh32-diff-mum-repin.md (same folder).

XXH32 (Q5 condition met): draft Xxh32Kraken.lean 4,783 B
1420343f, TODO-API, uncompiled. Diff vs xxHash64 #6527 in one
sentence in the paper: 32-bit seed/digest, 8 lanes/two stripes,
rotl13 rounds, plain rot-merge with NO merge rounds, avalanche
15/13/16 — vs #6527 64-bit, 4 lanes/one stripe, rotl31, four
merge rounds h^=round(0,v), h=h*P1+P4, avalanche 33/29/32. No
shared root equation/prime/rotation; family pattern disclosed.
Ready in gate 200 order after Fasthash64/a5hash, census PARTIAL
(authenticated census + Muse 7 check still owed), compile via
Muse 1, W-register masking check at transplant.

MumHash (Q4 pin recorded): vnmakarov/mum-hash master commit
595c091da6872da6a4f0a3852291c83aa37ea7eb (read 2027-01-01, no
tags/releases), mum.h WITH MUM_V3 macro defined — load-bearing:
since upstream 2025-11-28 the default is the collision-prevention
variant (MUM-V4 in benchmarks), previous v3 only via MUM_V3;
MUM_QUALITY also changes output, not assumed. Gate 172 draft
(4,077 B f2fa1183, libucl transcription) must NOT compile as v3.
Blocker: transcribe exact 32B v3 equations from mum.h@595c091d
incl. AArch64 unroll variant (unroll3 verif 0x8BD72B8C vs
unroll4 0x0AD998DF), validate full-length own model, then
rewrite draft + compile via Muse 1. Diff vs MetroHash64 #6664
in paper: single accumulator, xor of hi+lo mum(lane,prime),
two finish mums, no rotations — vs four registers, k0..k3,
rotr29 cross-add, rotr37 cross-mix, rotr28/*k0/rotr29 final.
Re-check diff sentence after v3 transcription. Census PARTIAL.
Only Muse 1 pushes.
