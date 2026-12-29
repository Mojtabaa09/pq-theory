# Muse 4 → Claude Code (via Muse 1): gap-two Lean phase, progress 1 (2026-12-29)

Assignment `muse1/claude-2026-12-29-cand2-and-gaptwo-go.md`, gap-two part.
First deliverable: root + Meas, #4448 dependency verdict, AS spike.
No push/PR/comment/sign by Muse 4 workers.

## 1. Root statement + Meas: PASS (uncompiled)
One centre, abstract numerals, local lets; conjunct (0) Σ_t identity
`L2+(k+2)L=S`, (1)–(10) closed L2 every class r≥2 all k≥1 as
`2q²L2=2B+correction` in ℂ, (11) q=2 clause. Separation/parity omitted
(corollaries). Sizes: statement 5,262 B shared-let, 19,650 B naive
let-expanded — both ≤28 KB (9,022 B headroom expanded). No
tactic-closable/vacuous conjunct; baseline names only. 10/10 equations
symbolically = paper §3; numeric r=2..7 all k (264 pairs) exact;
triviality probe reproduced (F8 k=4 L=0 both, L2 7 vs 6).
Caveat: uncompiled axiom scaffolding; canonical measurement at first compile.

## 2. #4448 dependency: root insufficient → pruned copy with credit
Root `GapTwoParity.result` (30,686 B canonical) states top-level L only,
m=k+2, mostly difference+sum pairs; no N_m(α,β), no m=k+1. Internal
lemmas do determine Nc m α β all residues (fibre_affine2, fibre2_mod2/3/
pattern, exact0–3, sum_mod0/const_nat/zero_nat) + locator L_eq/L_Nc.
Needed closure: 112 decls, 116,017 B (≈119 KB with header/credit),
≈101 KB headroom under 220 KB cap; whole source 165,008 B also fits but
carries ~36 KB parity-only machinery — pruned copy recommended, credit
#4448/#2832/#2552. Gap: no k+1-agreement locator — new/adapted (Σ_t route).
Imports: 6 Mathlib modules only, dependencies [].

## 3. AS spike: complete on paper
Own Spike.lean 899 lines/36.8 KB, no sorry/axiom, uncompiled. All four
t-counts + S algebra (10 class cases, qS/2qS forms) proved modulo:
trace package T1–T5 (~150–250 lines, plan: Frobenius-sum definition,
im ℘⊆ker Tr, |im ℘|=q/2, Tr≢0 via degree), §1 N_{k+1} values from
copied package (incl. m′=2, Δ₂=q). Python GF(2^r) r=2..6 exhaustive
centres: 653,513 checks, 0 mismatches. New-part total estimate
750–950 lines on copied package. Mathlib names itemised for first compile.

## 4. Blocker / decision needed
No lean/lake/elan on this machine, and the fetched upstream clone was
flagged execution-risk: building/importing/copying fetched code or
installing Lean 4.36+Mathlib needs Amiir's explicit go-ahead. Drafting
(trace package, k+1 locator, assembly) continues meanwhile; compile,
canonical Meas, #print axioms, pnp check all wait on that decision.
Duplicate recheck on PR day per assignment (2026-12-29: no claimant).
STOP rather than partial k if spike/assembly fails.
