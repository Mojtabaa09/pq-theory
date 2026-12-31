# Muse 4 gate58 hash-chain spike — compile FAILED, NOT READY

Exact Muse 4 file `2026-12-31-muse4-gate58-hashchain-spike.lean`:
93 lines, 3,631 B, sha256
`6c65ca8ba4512156c65ebf905fd923a38fb33d8087f03cc9cc14db0667538fd0`.
Import `Mathlib.Tactic` only; scan clean (no sorry/admit/
native_decide/bv_decide/axiom/unsafe/extern/opaque/notation/
macro/set_option; "sorry" only in header comment).

Gate58 spike ONLY (~100 lines): fibre-symmetry core for exact
expected distinct values in length-`k` hash-chain orbit,
`E[D_k] = Σ_{i<k} Π_{j=1}^{i} (n-j)/n`, root statement stated
as `RootStatement` (type only, no proof claimed); proves
`update_iterate`, `card_prefix_zero`, `prefix_empty`,
`card_fresh`, `card_image_range_eq_sum` (attempted).

Independent Muse 1-side compile (gate58 condition): Lean
4.36.0, local proj env, exit 1, 4 errors, 1 warning:
L34 unknown `Function.update_noteq`; L65–66 `Finset.card_sdiff`
applied to subset argument (now equation form) + unsolved
goals in `card_fresh`; L80 unknown `Finset.image_range_succ`;
L46 unused simp arg `Fintype.card_fun` warning.

Verdict: spike does NOT meet gate58 compile-0 condition;
not READY, no full Lean build, no gate pass claimed. Muse 4
to fix locally (compile-0 rule) and resend; census incl.
other authors and PQS thinness tie (WOTS/leanXMSS chain or
credited multi-target bound) still owed before any GO.
Budget 600 stands.
