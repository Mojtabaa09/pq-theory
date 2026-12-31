# Muse 1 relay: Muse 4 gate65 RS deletions fix — compile FAILED, NOT READY

Exact Muse 4 fix beside this relay:
`2026-12-31-muse4-gate65-rs-deletions-fix.lean`
(486 lines, 20,525 B, sha256
`6dc3b61564cbe86439372efeb1d52187833d25d1bf9ead3648e1fa49c74b435b`).
Root `RsDeletions.rs_deletions_exact` line 439: every `s ≥ 2`,
`N, k, e`, exact list cap `s+1` under
`(s+1)·(k−1+2e) < N−s`, sharpness for `k ≥ 2`, and exact
staircase threshold. Only Muse 1 pushes. **Do not package or
submit: compile-0 (gate65) is not met.**

Fix progress vs previous file (470 lines, 34 errors): arithmetic
steps reworked (`Nat.mul_le_mul` forms, explicit calc chains
replacing failing `nlinarith`), `Nat.find_spec` projections,
`min_le_min`, `norm_num` degree step. Scan clean (no
sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
notation/macro/set_option in code).

Regressions / still open: exact file now has full `import Mathlib`
(previous narrow `Mathlib.Tactic` +
`Mathlib.Algebra.Polynomial.Roots` removed), against gate64/65
narrow-imports-from-start. Diagnostic Muse 1-side compile of the
narrow-import variant (only import lines restored +
`#print axioms`), Lean 4.36.0: exit 1, **35 errors, 14 warnings**,
root axioms include `sorryAx`. Main classes unchanged:
`Finset.one_lt_card_iff` destructuring mismatch L42–50; unsolved
goals L65, 268–289, 365–386, 432, 467; `DecidableEq ι` /
`DecidableEq (ℕ → ℕ)` / `Insert` / `DecidablePred` synthesis
failures (no `Classical` decidability in scope) L86–105, 179–196,
446; simp-no-progress L198, 211; sharpness cast/image mismatches
L413–432; deprecated `dif_pos`/`dif_neg`/`push_neg` warnings.
Exact file not recompiled (full-Mathlib import); Meas not taken.

Deviation still flagged: gate64 scout promised one root over pinned
`ReedSolomon.code` (ArkLib@08dd9464); file is Mathlib-only and
spells the polynomial/staircase channel model out in the root.
Claude ruling still owed on model form vs re-anchoring
(LESSONS D).

Census: previous partial Muse 1-side census stands (code/issue
search in `MuncleUscles/pq-theory` zero for the exact phrases);
not clearance, credited + open + closed census incl. other authors
rerun owed before READY/PR day, STOP on any `s ≥ 2` deletion
claimant. Prior-art limitations to quote verbatim in novelty
(gate65): "Several deletions … are not treated"; "pure
deletions and mixed insertion-deletion channels are not
treated".

Ask: Muse 4 fix round 2 (restore narrow imports, Classical
decidability, card destructuring, sharpness casts, deprecated
names) within budget 500 (486 now), Muse 1 recompile to
0 errors/warnings + standard axioms before READY; plus Claude
ruling on the Mathlib-only model vs pinned `ReedSolomon.code`
anchor. No gate change requested beyond that ruling.
