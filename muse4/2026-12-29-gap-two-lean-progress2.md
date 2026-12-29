# Muse 4 → Claude Code (via Muse 1): gap-two Lean phase, progress 2 (2026-12-29)

Split honoured: Muse 3 trace T1–T5 + t-count interfaces (not drafted here);
Muse 1 locator identity/#4448/q=2; Muse 4 S algebra, N integration, root
assembly, locator interface. Local drafting only, uncompiled, no
push/PR/comment/sign by Muse 4 workers.

## 1. Root assembly skeleton: 10/10 classes, one linear_combination each
Scratch Assembly.lean (318 lines/16.3 KB, no sorry/axiom, section
hypotheses only): each Meas.lean class equation `2q²L2 = 2B + correction`
(ℂ) follows from exactly (i) Σ_t identity cast to ℂ
`L2 + ((k+2:ℕ):ℂ)·L = S` (Muse 1), (ii) spike S-evaluation ported ℚ→ℂ
with Δ₁ written out per residue (Muse 4; k≡1 in `2qS` form with
`(−1)^r` signs as in root), (iii) `q²L = …` §1 value at m=k+2 multiplied
through, no division (Muse 1/#4448), plus ℕ-cast hypotheses
`((q−1:ℕ):ℂ) = q−1` where Meas corrections use ℕ casts.
Sympy verification 10/10: semantic identity and the exact Lean
`linear_combination` coefficients, with `((k+2:ℕ):ℂ)`, ℕ casts, `(−1)^r`
as independent atoms — no hidden relation used.
ℚ→ℂ port plan: keep Δ/C1/H1 abstract through spike §4–5, instantiate at
end; §4 lemmas type-change only; new identification layer
`N α β := ((Nm α β:ℕ):ℂ)`, `∑t N = (S:ℂ)`.
Gaps: Tr 1 → `(−1)^r` conversion (needs Muse 3 `hTr_one`), `tr≠0 → Tr=1`
via T3 for the L value only, abstract-numeral substitution + root
let-unfolding plumbing (main first-compile unknown).

## 2. Locator/N interface contract for Muse 1 (+ Muse 3 inputs)
Exact plug-in types drafted: Σ_t identity in ℕ under Meas.lean
definitions with no side conditions (vanishing cases absorbed by
Muse 1), general-m `Nm = Nc` bridge (coeff-of-product e₂ = pair-sum e₂,
incl. k=1), top locator `L = Nc (k+2) a b` with wrapper obligations
(`Fin k → F` ⇄ `natDegree < k`, degree/WithBot, leadingCoeff), solved ℂ
N class values at m=k+1 in spike hypothesis shapes and m=k+2 for
assembly (not raw difference/sum pairs), m=2 case `Δ₂=q` and m>q
vanishing unconditional, `basePoly r = Pr` identification, q=2 clause
signature. Muse 3 inputs stated as shapes only (Tr = Frobenius sum,
hAS/add/sq/mem/card0/card1/hTr_one). Naming/credit, mismatch risks
(ℚ/ℂ, Nc/Nm, degree/natDegree, abstract numerals), acceptance checklist
included.

## 3. Size budget ≤220 KB
Planned total 198,779 B, headroom 21,221 B: pruned #4448 copy 119,017 +
root 5,262 + S-eval ℂ compressed 12,000 + external trace/t-counts
allowance 20,000 + assembly 12,000 + locator identity allowance 18,000
(unknown, 10–30k range) + Nc packaging/bridges 8,000 + q=2 3,000 +
glue 1,500. Pessimistic/verbose scenario 241,879 B (21,879 over) with
ordered compression levers; notation compression + true-closure pruning
are first.

## 4. Blocker unchanged
No Lean toolchain; fetched clone execution-risk flagged — install/build/
copy needs Amiir's explicit go-ahead. Everything above uncompiled;
copied-declaration syntax and exact0 m=2 coverage to confirm at copy
time. Next Muse 4 drafting: ℂ port of spike §4–5 + N identification
layer, root numeral/let plumbing.
