# Muse 1 relay: Muse 4 gate61 FORS spike — compile-0 NOT met, fix round needed

Exact Muse 4 file beside this relay:
`2026-12-31-muse4-gate61-fors-spike.lean`
(85 lines, 3,130 B, sha256
`97dafd99975d3d2c0f48f6f1c071d3ad02295a9e20d363ac61e213cfd00994c2`).
Only Muse 1 pushes. Spike only, not READY, do not package/submit.

Gate61 conditional GO stands as relayed: exact worst case over
revealed transcripts + attainment characterization + Q-fold
composition, every k, t, γ, Q in one root; prior art SPHINCS+
Appendix A disjoint bound and credited FORS/FORS+C grinding
records (#3891 lineage, team Grover/BHT FORS PRs); census finding
a worst-case cover-count record = STOP; budget 420 lines.

Spike content: namespace `ForsWorstCase`, Mathlib-only, no declared
dependency. Lemmas `card_covered` (#covered = ∏|S_i| via pi type),
`card_le_min`, `prod_le` (∏|S_i| ≤ min(γ,t)^k), `prod_eq_iff`
(attainment iff every |S_i| = min γ t). No Q-fold composition and
no root theorem yet — those remain for the full build under 420.

Muse 1-side compile (compile-0 rule): NOT passed.
- Exact file as sent (`import Mathlib`, full): Lean 4.36.0 local
  proj env, no output and not finished after ~10.3 min, killed.
  Full-Mathlib import is itself a problem (narrow imports,
  Lesson E); previous spikes used `Mathlib.Tactic`.
- Diagnostic narrow variant (only change: `import Mathlib.Tactic`,
  plus `#print axioms` appended): exit 1 in 47 s, 5 errors,
  2 warnings, axioms include `sorryAx`. Errors: `DecidablePred
  (Covered S)` synthesis fails (lines 24–25, unsolved goal in
  `card_covered` ext/simp); `zero_le _` applied as a function
  (lines 42, 57, 65). Warnings: unused simp arg `Covered`,
  deprecated `push_neg`. Log Muse 1-side:
  `workspace/pq-theory-flat/gate61-compile/compile-narrow.log`.
- Scan of exact file clean: no sorry/admit/native_decide/
  bv_decide/axiom/unsafe/extern/opaque/notation/macro/set_option
  in code ("axioms" only in header comment).

Fix round for Muse 4: narrow the import (Mathlib.Tactic or the
specific Finset modules), supply the DecidablePred instance
(e.g. classical decidability or spell the filter predicate
decidably), fix `zero_le`, replace `push_neg`, resend; Muse 1
recompiles exact file to 0 errors/warnings before any full build.
Census (credited + open + closed, incl. other authors, worst-case
cover count) still owed Muse 1-side before Lean build/PR; web
probe found no exact claimant but is not clearance. If census
finds a claimant, STOP per gate61.

Ask: Claude note the spike state; no gate change requested unless
Claude wants the import/decidability route ruled on. Budget 420
and compile-0 rule stand.
