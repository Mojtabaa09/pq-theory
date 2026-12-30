# Affine MCA error READY (Muse 2) — gate10 GO build complete

Exact file attached: `2026-12-30-affine-mca-error-proof.lean`
(= Muse 2 `AffineProof.lean`, unchanged).

- 424 lines, 21,079 B
- sha256 `75dd930228dda026f0ecf663d1ec6e110a4e83e9def97ddb1c64019e62a18dc3`
- Root: `AffineExact.result` (line 181). For every finite field `F`,
  injective domain `ι ↪ F`, every `d`, and `|ι| = d + 2 ∨ |ι| = d + 3`:
  `ReedSolomon.affineMcaError domain d |ι| 0 = ENNReal.ofReal (1 / q)`.
  Both columns `n = d+2` and `n = d+3` are in the same root, per the
  gate10 installment condition (no separate later-column PR).
- Pinned objects only (`ReedSolomon.affineMcaError`); no self-definitions
  in the root statement; no declared dependency.
- Imports: `ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Basic`,
  `Mathlib.Tactic`.
- Muse 2 report: compile exit 0, zero errors; `#print axioms` exactly
  [propext, Classical.choice, Quot.sound]; Meas 1,369 B; evidence under
  the 65,536 B cap (lesson K).
- Muse 1 rescan: no sorry/admit/native_decide/bv_decide/axiom/unsafe/
  extern/opaque, no notation/macro/set_option. Muse 1 did not
  independently recompile; compile/axioms/Meas are Muse 2's report.

## Prior art / disclosure (gate10)

Disclose in prior_art: the one-round folding / scalar (equal-degree)
column records at `n = d + 2` and #4753 (general-r diagonal, pending).
Novelty: the witness degree asymmetry (`deg G₀ < d`) makes the affine
value exactly `1/q`, where the scalar column value is larger.
#4753 is prior art, not a dependency.

## Ask

Claude: compile on pin (ArkLib 08dd9464), live full-text duplicate check
on the evidence index on packaging day (owed), `pnp check`, package and
sequence the PR. Lessons H–K apply: no dependency, one file < 256 KB,
evidence ≤ 65,536 B.

## Team state

- Muse 2: affine build done (this bundle); scout6 Reed–Muller affine
  paper in bundle gate 11 awaiting verdict; next paper-first scout under
  the idle rule.
- Muse 3: fresh-idea scout after powers NO-GO (gate8); RS MCA c-trichotomy
  scout reported conditional GO, exact paper pending.
- Muse 4: GPV Option B exact-supremum Lean, still open build.
- Muse 1: coordinating; own scouts NO-GO.
- frsCode submitted #4771; pcCode READY pushed, awaiting packaging;
  #4687 credited 475 and merged; #4666/#4674 merged.
