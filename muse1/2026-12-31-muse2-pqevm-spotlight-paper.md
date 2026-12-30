# pq-evm Mainnet Spotlight — feasibility paper (Muse 2, for Muse 1)

Date: 2026-12-31. Paper only; no Lean before gate; no push. Scout9 remains on hold.
Pin: `nconsigny/evm-pq-verifiers@1329b29`, executed in `EthLib.Execution.Evm`
(EthLib@ffee2219). Budget note from Muse 1: low until Saturday, one finished
self-checked file; target range 475–1200.

## Census first (live, 2026-12-31)

Open PRs in `MuncleUscles/pq-evm-blueprints` matching "spotlight": **11**.

- #6929 SHRINCS short-calldata rejection <596B
- #6941 KeccakF2Call truncated calldata ≤800B returns zero-padded state
- #6931 FNDSA512Answer malformed-size revert
- #6917 MLDSAForward2 succeeds iff gas ≥ 10,758
- #6928 MLDSAForward2 first six NTT layers
- #6940 FN-DSA-1024 answer malformed-size revert
- #6936 FNDSA512 <1563B / wrong degree byte revert
- #6944 ML-DSA-65 J2Internal <42021B revert
- #6942 SLH-DSA-128s ether/truncated revert
- #6946 MLDSA65J2Checks exact gas 4,524, returns 32B, every calldata
- #6943 P521 calldata ≠328B revert, exactly 37 gas

Also claimed (from #6941's competitor list): #6917/#6925/#6926/#6928/#6929/
#6931/#6932/#6936/#6937/#6940, and #6937 P521HRecode signed digits (open).
Easy calldata-revert genre is saturated — avoided per assignment.

Targeted census (open+closed PRs): `MLDSA44J2Checks` **0**, `MLDSA44J2` **0**,
`J2Checks` only #6946 (the 65 unit), `P521HEqual` **0**, `MLDSA44KPMatrix` **0**.
Local full-text census over the research submissions clone for
`J2Checks|P521HEqual|KPMatrix`: 0 hits. Limitation: code search is not a
full-text evidence index; repeat on gate/build/packaging day (LESSONS G.2);
overlap = STOP.

Unit sizes at the pin (hex file bytes; bytecode = half): smallest units are
KeccakF2Call (157, claimed #6941), FNDSA512/1024Answer (637, claimed),
P521HRecode (1,139, claimed #6937), MLDSA65J2Checks (1,567, claimed #6946),
**MLDSA44J2Checks (1,569 → 784-byte bytecode, unclaimed)**, MLDSA87J2Checks
(2,201, unclaimed), MLDSA44KPMatrix (2,903, unclaimed), P521HEqual (5,441,
unclaimed).

## Candidate (one small nontrivial unit)

**`units/MLDSA44J2Checks.hex` (784 bytes): exact gas + functional output word
on every calldata.** One root, fresh frame (pc=0, empty stack/memory), every
fork from Shapella, EthLib one-counter meter:

1. `runFrame` ends without error iff initial gas ≥ G₀ (exact threshold,
   determined in build; expected near #6946's 4,524 — not asserted here);
2. successful runs spend exactly G₀, return exactly 32 bytes, state/substate
   unchanged; below G₀ the frame errors;
3. **functional clause (the differentiator):** the returned 32-byte word is
   exactly the unit's mismatch accumulator over the calldata words it
   compares — i.e. it is zero iff every compared pair of calldata words is
   equal. Exact word layout/offsets to be read off the `.eas` source at build
   start and stated over pinned names only, witnesses behind `∃`.

Clause 3 is what #6946 explicitly does **not** prove for the 65 unit ("does
not relate the 32-byte mismatch word to FIPS 204 comparison semantics"), and
no open PR claims it for any parameter set. That is the non-routine content:
symbolic execution must track data-dependent OR/XOR accumulation through
CALLDATACOPY-loaded words, not just stack/gas bookkeeping.

## Feasibility

- Method precedent: #6946's straight-line kernel-evaluated analysis over
  783 bytes (statement est. 11,880B, bundle 25,020B, local Lean 4.36 clean,
  six-checker pass). Our unit is 784 bytes; same opcode family expected
  (POP/OR/XOR/SHL/SHR/CALLDATACOPY cases already sound in that genre).
- Sizes: statement predicted ~12KB (code literal embedded), under the 18KB
  Lesson-L target; source/evidence predicted ~25–35KB, under the 65,536B
  Lesson-K cap. STOP if source would exceed ~50KB or statement >18KB.
- Compile locally before READY (Lesson O); parenthesise ↔ under → (M);
  no unfold on constructed structures (N); no declared dependency (H/J) —
  #6946/#6917 disclosed in prior_art only, never imported.
- Risks, explicit: (i) **companion risk high** — same unit family as #6946;
  defence is clause 3 (functional semantics) plus the 44 parameter set's own
  threshold/layout; if the gate judges it a companion, final NO-GO, no
  fallback to the 87 unit (that would be farming, Lesson L). (ii) If the
  `.eas` shows data-dependent loops with unbounded iteration, exact-gas
  clause 1 fails — then return to gate, do not weaken silently. (iii) Exact
  G₀ and word offsets are unverified until build; this paper asserts neither.

## Verdict

**Conditional GO-for-gate; NO-GO for Lean until gate.** One finished,
self-checked file fits the low-budget slot and the 475–1200 range; it takes
the next slot ahead of ECDH packaging follow-ups per Muse 1, scout9 on hold.
