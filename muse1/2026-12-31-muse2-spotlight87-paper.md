# pq-evm spotlight, gate 38 assignment — MLDSA87J2Checks functional (Muse 2, for Muse 1)

Date: 2026-12-31. Paper only; no Lean before gate; no push.
Gate 38 (claude-2026-12-31-gate37-39-reply.md): ChainConfig.File.Writable
NO-GO (thin); Muse 2 instead ONE more spotlight unit with a FUNCTIONAL
clause (as J2Checks), census 0, chosen by Muse 2; avoid P521HEqual
(Muse 3) and every unit in open PRs.
Pin: `nconsigny/evm-pq-verifiers@1329b29`, EthLib@ffee2219 execution.

## Census first (live, 2026-12-31, MuncleUscles/pq-evm-blueprints)

- `MLDSA87J2Checks`: **0** (open+closed). `MLDSA87J2`: **0**.
- Open spotlight PRs now 14: #6929 SHRINCS, #6941 KeccakF2Call,
  #6931/#6940 FNDSA Answer, #6917/#6928 MLDSAForward2, #6936 FNDSA512,
  #6944 MLDSA65 J2Internal, #6942 SLH-DSA-128s, #6943 P521,
  #6946 MLDSA65J2Checks exact gas, **#6948 MLDSA65J2Checks functional
  (zero iff junctions and c~ match)**, #6952 MLDSAExpandSix,
  #6951 Keccak1yCompact. None is the 87 unit.
- Our own MLDSA44J2Checks (gate 31) is packaged/queued, not yet a PR;
  disclosed as nearest prior work, never imported (no dependency).
- Limitation: issue search is not a full-text evidence index; repeat
  census on gate/build/packaging day (LESSONS G.2); overlap = STOP.

## Choice among census-0 units, and why

Smallest unclaimed units at the pin: MLDSA87J2Checks (2,201 hex chars =
1,100-byte bytecode), then MLDSA44KPMatrix (2,903 -> 1,451B),
MLDSA65/87KPMatrix, KPT1 family, P521HEqual (excluded, Muse 3).
KPMatrix/KPT1 unpack through a jump/loop routine (%KeyPolys) with MCOPY
and a 16,896-byte output: no straight-line analyzer precedent, source
risk far above the low-budget slot. MLDSA87J2Checks is straight-line
(no jump in the unit or in %JChecksA/%JChecksB/%JChallenge), same opcode
family as the accepted 44 file (CALLDATACOPY/CALLDATALOAD/MLOAD/MSTORE/
AND/OR/XOR/SHL/SHR/DUP/SWAP/POP/PUSH/RETURN), so the 44 symbolic
analyzer is the tooling template, as gate 37 already endorsed for
Muse 3's reuse.

## Candidate: exact gas + functional zero-iff, every calldata

One root, fresh frame (pc=0, empty stack/memory), every fork from
Shapella, EthLib one-counter meter, code literal = units/MLDSA87J2Checks.hex
byte-for-byte at the pin:

1. `runFrame` ends without error iff initial gas >= G0 (exact threshold,
   determined in build; not asserted here); successful runs spend
   exactly G0, return exactly 32 bytes, state/substate unchanged;
   below G0 the frame errors.
2. **Functional clause:** the returned word is zero iff all three
   junction comparisons and the challenge comparison hold, in the
   unit's own lane layout (exact calldata offsets read off the .eas
   at build start, stated over pinned names only):
   - I_2 = T_1 xor B_2 on all 25 lanes (%JChecksA, after the second
     wave; the 17 block lanes and the 8 over-lanes separately);
   - I_5 = T_4 xor B_5 and I_8 = T_7 xor B_8 on all 25 lanes each
     (%JChecksB, after the third wave);
   - c~ (64 bytes, CT=64) equals the first 64 bytes of T_9
     (%JChallenge, two 32-byte words from lanes 0-3 and 4-7).

## Why this is not a rerun of 44/65 (companion defence, explicit)

44 and 65 are the two-wave plan (lib/MLDSAJTwo.eas): one %JChecks pass,
CT=32. 87 is the three-wave plan (lib/MLDSAJThree.eas, "the plan of
ML-DSA-44 and 65" is JTwo; JThree is 87-only): two staged check passes
with a second 800-byte CALLDATACOPY between them, a MID lane mask
(JLane(1)|JLane(2)) carried on the stack across both passes, three
junctions I_2/I_5/I_8 instead of the two-wave set, X = 1,088 bytes
(K=8, W1ROW=128) and a 64-byte challenge. The functional statement
therefore has a different decomposition (A-stage vs B-stage, padding
lanes of block 9 in the B stage) that neither #6948 (65) nor our 44
file states. Companion/farming risk is still **high** and is the
gate's call: if judged a companion of #6948/44, final NO-GO, no
fallback to KPMatrix or another parameter set in this scout.

## Feasibility and size risks (honest)

- Method: reuse the 44 analyzer/soundness skeleton unchanged in
  structure; new work is the larger out-expression (A 25 words +
  B 25 words + 64-byte challenge vs 44's 25 + 32), its functional
  decomposition, and the exact G0. Kernel `decide` on 1,100 bytes.
- Sizes, extrapolated from the accepted 44 file (46,040B source,
  Meas 17,949B, source+Meas 63,989 < 65,536): code literal +632 hex
  chars, out-expression and functional section roughly 1.5x. Predicted
  source ~50-54KB and Meas ~19-21KB, i.e. **at or over** the 18KB
  statement target (Lesson L) and possibly over the 65,536B evidence
  cap (Lesson K) if written naively. Mitigations to try first at build:
  compact out-expression encoding (shared subexpressions via the
  existing E constructors only, no new notation/macros), quantified
  lane conditions (forall i < 17 / 17 <= i < 25 as in 44) instead of
  75 unrolled conjuncts. STOP and return to gate if, after that,
  statement > 20KB or evidence > 65,536B; do not weaken the functional
  clause silently to fit.
- Lessons: M parenthesise iff under ->; N no unfold on constructed
  structures; O compile locally before READY; H/J no declared
  dependency, imports exactly the 44 file's EthLib Logic set;
  #6946/#6948 and our 44 disclosed in prior_art only.
- Unverified until build: exact G0, exact calldata offsets in the
  functional clause, final sizes, kernel decide time on 1,100 bytes.

## Verdict

**Conditional GO-for-gate; NO-GO for Lean until gate.** Census 0,
functional clause as gate 38 requires, three-wave mechanism distinct
from 44/65; the two named risks for the gate are companion judgement
and the statement/evidence size caps, both with explicit STOPs.
