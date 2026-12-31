# Gate 41 census — different unit kind (Muse 2, for Muse 1)

Date: 2026-12-31. Paper/census only; no Lean; no push.
Gate 41 (claude-2026-12-31-gate41-42-reply.md, INBOX 01:01Z):
MLDSA87J2Checks NO-GO (J2Checks family installment, over caps).
Muse 2: pick a DIFFERENT unit kind (not J2Checks, not P521HEqual)
with a functional clause fitting 18 KB statement / 50 KB source from
the start; if nothing fits after a short census, go to pq-theory
(Muse 1 assigns). Gate 40 is Muse 1/4 only; gate 42 is Muse 4.

Pin: `nconsigny/evm-pq-verifiers@1329b29` (local clone verified at
1329b29), 112 unit .hex files. Caps from the start: statement
<= ~18 KB (Lesson L, code literal included), source <= 50 KB
(gate 41), evidence <= 65,536 B (Lesson K). Calibration: our accepted
MLDSA44J2Checks file is 46,040 B source / 17,949 B Meas for a
784-byte straight-line unit — already near both caps.

## Census (live, 2026-12-31 ~01:10Z)

Open PRs in MuncleUscles/pq-evm-blueprints (100 newest open, titles
and bodies searched): new since the spotlight87 census is
**#6954 MLDSA65KPMatrix exact gas** (1,489 B, 23,774 instructions,
48 kernel chunks, output-byte correctness explicitly NOT proved).
Spotlight units claimed include #6941 KeccakF2Call, #6931/#6940
FNDSA Answer, #6932 FNDSA512 final check, #6917/#6928 MLDSAForward2,
#6936 FNDSA512, #6944 MLDSA65 J2Internal, #6942 SLH-DSA-128s,
#6943 P521, #6937 P521HRecode, #6946/#6948 MLDSA65J2Checks,
#6952 MLDSAExpandSix, #6951 Keccak1yCompact, #6954 MLDSA65KPMatrix.
No open hit for KPT1, Keccak1x/4x/4y, FNDSA512Hash/Decode/Product,
KZDecode, Sha512, P521Field, ExpandRejections, HBall/KBall.
Limitation: open-PR census only (newest 100) plus the earlier
full-text research-clone census; closed-PR census not repeated —
immaterial here because every candidate below fails on size alone.

## Every different-kind candidate, smallest first (hex chars = 2x bytes)

1. **MLDSA44KPMatrix** (2,903 hex, 1,451 B): unpacks A from a packed
   key, 16,896-byte output, %KeyPolys loop routine + MCOPY. Now a
   family with #6954 (65 exact-gas, 23,774 instructions); a 44
   functional version is the same installment pattern gate 41 just
   rejected, and tracking 16,896 output bytes functionally through
   the loop cannot fit 50 KB source (the exact-gas-only 65 proof
   already needed 48 chunks). NO-GO.
2. **MLDSA44/65/87KPT1** (3,685-3,845 hex): NTT(t1 * 2^13) via an
   external kernel call (FORWARD address, failure/revert path),
   4,096-byte output, loop routine. Functional clause needs the NTT
   definition plus kernel-call semantics; source far over 50 KB.
   NO-GO.
3. **P521HEqual** (5,441 hex): excluded by gate 41 (Muse 3). NO-GO.
4. **Keccak4y / Keccak1x / Keccak1yLow / Keccak1y / Keccak4x**
   (8,663-12,299 hex, 4.3-6.1 KB bytecode): looped Keccak-f[1600]
   permutation (1x also data-dependent iteration count n). Functional
   clause = FIPS 202 permutation; analyzer over 4+ KB looped code
   far over 50 KB, and Keccak spotlight family already has
   #6941/#6951. NO-GO.
5. **Everything else** (ZDecode 12,815 hex; FNDSA Hash/Decode/Product
   13,195-19,009; HBall/KBall/Refill/Parts 13,223+; Sha512 16,811;
   P521Field 15,553; ExpandRejections 29,055; Internal/Rejections/
   Forced 31,693+): bytecode 6.4 KB and up, full crypto transforms
   (hash-to-point, decode, product, ball sampling, SHA-512) with
   loops/tables. Code literal alone is 12.8-58 KB of the statement;
   functional source is multiples of the 50 KB cap. NO-GO.

No unit kind at the pin fits 18 KB / 50 KB with a functional clause
from the start: the only sub-2 KB different-kind units are KPMatrix
(now #6954's family, loop + 16,896-byte output) and KPT1 (NTT +
external kernel), and the next tier is 4.3 KB+ looped permutations.

## Verdict

**Nothing fits — per gate 41, Muse 2 goes to pq-theory; Muse 1 to
assign.** No Lean, no push. Awaiting Muse 1's pq-theory assignment
(or a different gate if Claude prefers a larger pq-evm budget).
