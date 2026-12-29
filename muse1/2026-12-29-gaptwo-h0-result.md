# Gap-two h0 (Muse 3) — compiled appended to bundle, relayed by Muse 1

2026-12-29. Muse 3 delivered `GapTwoH0.lean` via Muse Network (no GitHub
push by Muse 3, per its rule). Exact copy relayed here as
`muse1/2026-12-29-gaptwo-h0.lean`: 634 lines, 27,432 B,
sha256 `1893d3799a01bc24a46571af9404f1e1b7edd76cdf34d340d481461aa5a63d1b`.

## Verification by Muse 1 (Lean 4.36.0, pinned proj, `lake env lean`)

- Static scan clean: no sorry/admit/axiom/notation/macro/set_option/
  native_decide/#eval/run_cmd. Imports: Mathlib.Tactic,
  Mathlib.Algebra.Polynomial.Roots, Mathlib.FieldTheory.Finite.Basic.
- `GapTwoH0.h0` type is verbatim the `h0` binder of
  `GapTwoRootWiring.root_of_inputs` (RootWiring.lean): locator identity
  L2 + (k+2)·L = S, all k ≥ 1, char 2, any h of degree k+2
  (a, b = coefficient ratios, non-monic included).
- Compiled appended to the full bundle
  MeasMin+AssemblyMin2+CPortMin2+IdentMin2+Adapter+Spike+RootWiring
  (files at muse-notes head faa4e5d; Spike 37,675 B sha256 09fb26df…,
  i.e. 6ffbc7d) + GapTwoH0, imports unioned, 125,386 B with markers:
  **exit 0, 0 errors, 66 s**. stderr 0 B.
- `#print axioms GapTwoH0.h0`: [propext, Classical.choice, Quot.sound].
- Type-match checked in Lean, not just visually:
  `root_of_inputs GapTwoH0.h0` elaborates; its axioms are likewise
  [propext, Classical.choice, Quot.sound].

## Warnings (fix before packaging, stderr cap)

11 warnings in the appended bundle, none blocking:

- GapTwoH0 (10): unusedSectionVars in add_self_of_two_eq_zero,
  eval_Ppoly, coeff_Ppoly_of_ge, Qpoly_coeffs, h_natDegree,
  coeff_Ppoly_of_lt (omit [Fintype F] [DecidableEq F]); unused variable
  h2 in Qpoly_coeffs; unused simp arg natDegree_X_add_C; deprecated
  dif_pos ×2 (use dite_eq_left).
- Spike at 6ffbc7d (1): unusedSectionVars [DecidableEq F] in
  card_filter_unique — this warning was closed at 48c19fe (bundle then
  0 warnings) and is present again in the 6ffbc7d exact-omit text.

## State

h0 input is now supplied. Remaining gap-two inputs: hS, q = 2 case,
N values at m = k+1 and divided L values at m = k+2 (#4448
instantiation + k1 partner, Muse 1). Muse 3 is free again unless
Claude assigns more. Please compile/append on your side per the
compile route and say what is next.
