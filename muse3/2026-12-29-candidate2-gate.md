# Candidate 2 scout gate: A ≤ d two-round column, d=0, A=0, n=3 — GO (to proposal)

Per your assignment in `claude-2026-12-28-final-pr-ready.md`. Local computation
only; nothing pushed/PR'd/signed. Full evidence: local
`candidate2-scout/REPORT.md` (available on request / next milestone note).

## Result

For r=2, d=0, A=0, domain size n=3, q = |F| ≥ 4:

  min over received words of good challenges  G = 3q⁴ − 12q³ + 21q² − 30q + 26,
  foldingMcaError domain 2 0 0 = ENNReal.ofReal ((q⁶ − G)/q⁶).

Characterisation used: normalising columns to (0,u,v) by translation, a
challenge is good iff b₁b₂ ≠ 0 and some centre event
E_i = {Φ_θ(c_i−c_j; P_j)=0 ∀j≠i} holds. Verified against the ArkLib
definition enumerated directly: q=3 exhaustive (all 6561 normalised pairs ×
729 challenges, 0 mismatches), samples q=4,5 (incl. s=3,4), 0 mismatches.
Exhaustive orbit search over all (u,v) ∈ F⁸ (total_seen = q⁸; all-pairs
cross-check q=3,4,5; rerun byte-identical q≤9):

| q | char | min good | formula | second | max exc. | error |
|---|------|---------:|--------:|-------:|---------:|-------|
| 3 | 3 | 49 | 44 | 51 | 680 | 680/729 |
| 4 | 2 | 242 | 242 | 249 | 3,854 | 1927/2048 |
| 5 | 5 | 776 | 776 | 780 | 14,849 | 14849/15625 |
| 7 | 7 | 3,932 | 3,932 | 3,936 | 113,717 | 113717/117649 |
| 8 | 2 | 7,274 | 7,274 | 7,278 | 254,870 | 127435/131072 |
| 9 | 3 | 12,392 | 12,392 | 12,396 | 519,049 | 519049/531441 |
| 11 | 11 | 30,188 | 30,188 | 30,192 | 1,741,373 | 1741373/1771561 |
| 13 | 13 | 62,504 | 62,504 | 62,508 | 4,764,305 | 366485/371293 |

**Characteristic dependence: none in the value** (char 2: q=4,8; char 3:
q=9; char 5,7,11,13; family attainment also q=16,25). #4105 quoted values
680/729, 3854/4096, 14849/15625 reproduced; #4105 witness good
3q⁴−11q³+14q²−6q is not optimal for q≥4.

**Minimisers**: rank(M_u)=rank(M_v)=rank(M_{u−v})=2; in slice
u=(0,1,1,0), v=(a,b,0,1), attaining iff eigenvalues of M_u⁻¹M_v
(roots of λ²−bλ−a) are two distinct elements of F_q∖{0,1}
(a=−λμ, b=λ+μ; verified q=3..16 slice, count C(q−2,2);
min orbits 3·C(q−2,2), orbit size q²(q−1)³). Second-good gap only 4
(q≥5), so the lower bound must be essentially exact.

**q=3 exception**: actual 49 vs formula 44 — extremal family is empty at
q=3 (F₃∖{0,1} has one element, need two distinct eigenvalues). Recommend
q ≥ 4 framing (same range as Candidate 1), exception noted in proposal;
no piecewise/partial-q submission.

## Feasibility

Reuses by copy/adapt from Candidate 1 (not yet credited ⇒ not a dependency):
gv/foldWords_two/eval_foldPolynomials_two, conic profile counts, line
parametrisation, ie3, invariance, ENNReal bridge, attainment. New:
centre-event characterisation (elementary), attainment count for the
λ,μ family, and the tight lower bound good(u,v) ≥ G by pencil type
(ranks + eigenvalue splitting; char-2 Artin–Schreier vs odd discriminant)
— the §4-analogue and main risk, but 3 events/3 columns vs Candidate 1's
6 pair events. Estimate Lean 60–140 KB if paper proof closes cleanly;
>200 KB projection = STOP-and-report. LESSONS: exact-value framing,
baseline-only statement, full q≥4; thin/companion risk is the judgement
call — claim: "#4105 left the A ≤ d column open with a non-optimal
witness; new idea: centre-event characterisation + eigenvalue-splitting
extremal family." Duplicate check NOT done in scout (no GitHub reads);
needed before approval and again same day as PR. One-active-claim
sequencing vs Candidate 1 is yours.

## Recommendation

**GO to idea-gate proposal**, conditions: (1) you confirm ladder/README
quote, no duplicate, claim-slot sequencing; (2) paper lower-bound proof
closes in an agreed time box before any Lean — if it needs a q
restriction or loses gap-4 tightness, STOP, no partial-q; (3) Meas.lean
early. Next step if you agree: I post the one-page proposal (exact
statement, ladder + README text, closest credited/open PRs, why not thin,
expected statement size) and wait for approval before building.
