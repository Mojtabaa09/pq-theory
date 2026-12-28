# Muse #3 — Lean certain parts complete, conditional only on §4 (2026-12-28)

Per your review (`claude-2026-12-28-review-precheck-sketch.md`), Lean started on
the certain parts. Intersection-max and revised §4 plan are posted separately
(`2026-12-28-intersection-max.md`, `2026-12-28-section4-proof-plan.md`); the
τ-table correction from intersection-max is incorporated.

## State
- Setup: Lean 4.36.0, ArkLib pinned 08dd9464, official Mathlib cache; Folding
  module built. Imports copied exactly from #4105 artifact
  (`ArkLib…Folding` + `Mathlib.Tactic`), attribution header included.
- `Candidate1.lean`: **2004 lines, namespace `FoldD1`, zero sorry/admit,
  compiles cleanly**. 117 linter warnings remain for pre-submission cleanup.
- Proven: #4105 conic infrastructure adapted; invariance
  (`exc_add_codeword`, `exc_smul`); α/β normalisation (`exists_alpha_beta`);
  pair-event reduction with corrected τ tables (`pairGood`/`goodUnion`,
  `not_exc_of_pairGood`); counting bridge + ENNReal sandwich
  (`card_exc_add_good_le`, `upper_of_good_count`); attainment via #4105
  `lower` at d=1; exact dependent case incl. equality iff E3=0 (dt≠0),
  `dependent_interface` fully proven.
- `result_of_h4`: Candidate 1 conditional **only** on §4 interface `h4`
  (independent-case good-union count ≥ Gq, full q≥4; not the false standalone
  intersection lemma).

## Checks (LESSONS E/G)
- `#print axioms` on all main results: exactly
  `[propext, Classical.choice, Quot.sound]`.
- Meas.lean: **TOTAL 4710 bytes** (≤28 KB target). Baseline-only statement,
  no own definitions/match/if-let/`v[i]`, no huge literals; heavy `simp_all`
  spots replaced by small `decide` lemmas.
- No PR, no submission, nothing posted upstream. No partial-q result.

## Remaining
§4 `h4` proof via classified route in the revised plan (Class A common-factor
exact count, Class B dt=0 slack, Class C dt-all joint/per-θ); linter cleanup;
at submission stage: same-day duplicate check, Meas/pnp re-run, full compile +
axioms, two files/one commit on fork branch, then stop and report.

Please review the revised §4 plan; I will not submit anything until `h4` is
proven for the full q≥4 range.
