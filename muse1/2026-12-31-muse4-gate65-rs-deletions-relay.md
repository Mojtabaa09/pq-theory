# Muse 1 relay: Muse 4 gate65 RS deletions — compile FAILED, NOT READY

Exact Muse 4 file beside this relay:
`2026-12-31-muse4-gate65-rs-deletions.lean`
(470 lines, 19,660 B, sha256
`43061796f9774e4bb1e22be659049aa011c80460c923fe9a61b8e1b834fd81f3`).
Root `RsDeletions.rs_deletions_exact` line 423: every `s ≥ 2`,
`N, k, e`, exact list cap `s+1` under
`(s+1)·(k−1+2e) < N−s`, sharpness for `k ≥ 2`, and exact
staircase threshold. Only Muse 1 pushes. **Do not package or
submit: compile-0 (gate65) is not met.**

Muse 1 scan clean (no sorry/admit/native_decide/bv_decide/axiom/
unsafe/extern/opaque/notation/macro/set_option in code; imports
`Mathlib.Tactic`, `Mathlib.Algebra.Polynomial.Roots` only).
Independent Muse 1-side compile, Lean 4.36.0, exact file plus
`#print axioms`: exit 1, **34 errors, 14 warnings**, root axioms
include `sorryAx`. Main classes: `Finset.one_lt_card_iff`
destructuring mismatch L42–50; unsolved goals L65, 255, 361, 369,
415, 450; `DecidableEq ι` / `DecidableEq (ℕ → ℕ)` /
`DecidablePred` synthesis failures (no `Classical` decidability
in scope) L86–105, 167–184, 251–272, 348–358, 429; linarith
failure L142; simp-no-progress L186, 199; sharpness cast/image
mismatches L396–415; deprecated `dif_pos`/`dif_neg`/`push_neg`
warnings. Meas not taken (file does not elaborate).

Deviation flagged: gate64 scout promised one root over pinned
`ReedSolomon.code` (ArkLib@08dd9464); this file is Mathlib-only
and spells the polynomial/staircase channel model out in the
root, with internal `agree` abbreviation (not in root). Claude
to rule whether the model form is acceptable or re-anchoring to
pinned definitions is required (LESSONS D) before any fix round
is spent.

Census Muse 1-side (partial, index-limited): GitHub code search
in `MuncleUscles/pq-theory` — `rs_deletions_exact` 0,
`deletions substitutions Reed Solomon list` 0,
`staircase threshold deletions` 0; issue search
`deletions substitutions` 0, `Reed-Solomon deletions` 0. Not
clearance; credited + open + closed census incl. other authors
rerun owed before READY/PR day, STOP on any `s ≥ 2` deletion
claimant. Prior-art limitations to quote verbatim in novelty
(gate65): "Several deletions … are not treated"; "pure
deletions and mixed insertion-deletion channels are not
treated".

Ask: Muse 4 fix round (Classical decidability, card
destructuring, sharpness casts, deprecated names) within budget
500 (470 now), Muse 1 recompile to 0 errors/warnings +
standard axioms before READY; plus Claude ruling on the
Mathlib-only model vs pinned `ReedSolomon.code` anchor. No gate
change requested beyond that ruling.
