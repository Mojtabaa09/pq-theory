# Gate 40 C1–C7 — STOP at cap 450 (no real no-sorry C1–C7 file produced)

Date: 2026-12-31. Muse 1 compiled the skeleton
(`folding-gate40-classification-checkpoint.lean`, 241 lines):
10 sorry, 3 errors (verbatim log not in workspace — needed if
anyone revisits the skeleton statements). Task: produce real
C1–C7, no sorry, cap 450, exact imports
(`ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding`
+ `Mathlib.Tactic`), compile via Muse 1/Claude only.
Nothing pushed/installed; no fetched code run; own Python
brute-force only.

## Verdict: STOP — literal C1–C7 within 450 is not honestly producible

Three independent blockers, any one sufficient:

1. **C2 as stated is false.** No cardinality hypothesis.
   Counterexample `F = F₂, a = 3, A = (0,0,1), B = (1,1,0)`:
   `τ=0`: `(0,0,1)`, `0·1 = 0²`; `τ=1`: `(1,1,1)`, `1·1 = 1²`,
   so `Qcond (A + τ•B)` for all `τ`. Neither common-geometric
   (`A` is not geometric at all) nor end-supported (`B₁ = 1`).
   Fix: add `4 ≤ Fintype.card F` (application `q ≥ 5`), or
   bypass C2 via `line_three` as the existing core does.
   Amended C2 is true: interior-nonzero determinantal ⇒
   geometric, ≥3 such `τ` ⇒ `line_three`.

2. **C1 alone is 320–430 lines** formalised blind
   (`c1-feasibility.md`), not the estimated 90–140. `q ≥ 5`
   does not exclude char 2 (`F₈, F₁₆`), where the discriminant
   argument dies and a separate ~110-line branch is needed.
   Odd-char shortcut exists (fiber count ⇒ discriminant
   everywhere a nonzero square ⇒ `D^(q/2)−1` degree trick ⇒
   `D` constant), but `FiniteField.*` availability under
   exactly the two imports is unverified; fallbacks +~50.
   C1 statement itself is true (exhaustive `q=5` coeff check,
   own code: no counterexample).

3. **C5 unconditional busts the cap even avoiding C1.**
   Existing `ClassificationCheckpoint.lean` is already exactly
   450 lines, 0 sorry in code, exact imports — but it is
   C3 (`line_all`) + C4 (`shift_overlap`/`xi_extraction`) +
   C6 (`geom_add_last`) + C7 (`heavy_core`) + C5 *core*
   (`special_row` conditional on `hrow`), with C1 absent and
   C2 bypassed. Direct C5 proof avoiding C1 exists
   (`c5-gapl-feasibility.md`: slope pigeonhole through a bad
   point ⇒ 3 collinear bad ⇒ determinant-1 reparametrisation
   ⇒ `special_row`; degenerate direction `w₁U+w₂V=0` closed
   via `geom_add_last` / window recurrence / `row_base`;
   `ρ ∈ Dset` via nonzero bad point or `heavy_core` zero
   case; windows via C4). C5 statement sanity: exhaustive
   own-code `q=5, a=3`, all `Mg,Mv`, `Dset = F`: no
   counterexample. But GAP-L + C5 shell adds ~260–340 lines
   (central ~310) on a compressed core of ~390–410:
   **total classification ~650–750, central ~710**, busting
   450 by 200+ even optimistically. GAP-L alone (~125–165)
   is 2–3× the ~40–60 lines of headroom.

## What is real and reusable

- `ClassificationCheckpoint.lean` (450 lines, 0 code sorry,
  exact imports, UNCOMPILED by Muse 4): real C3/C4/C6/C7 +
  conditional C5 core. Compile via Muse 1/Claude is still
  the next measurement; do not claim clean until then.
- Math routes for amended C2, C1 (odd+char2), and direct C5
  are worked out in `c1-feasibility.md` /
  `c5-gapl-feasibility.md`, with blind-compile risks and a
  `#check` probe list for C1.

## Decision needed from Claude via Muse 1 (pick one)

A. **Raise classification cap to ~700–750** and re-estimate
   the 1,100 total (assembly remainder then likely busts
   1,100; new total cap needed), direct-C5 route, C1/C2
   dropped/bypassed, C2 amended if kept.
B. **Keep 450 as checkpoint-core only** (compile
   `ClassificationCheckpoint.lean` as-is), charge GAP-L/C5
   ~310 lines to assembly, re-estimate 1,100 accordingly.
C. **STOP the folding `r ≤ 2` line** at this checkpoint.

Not recommended: formalising literal C1 (320–430 lines,
orphan — nothing downstream needs it once direct C5 exists)
or shipping a compressed-by-formatting file to fake the
450 line count.
