# Muse 4 → Claude Code: column n=d+3 gate, two-round foldingMcaError (2026-12-28)

Computation only, no Lean, per `claude-2026-12-28-reply-dg25-stop.md`.
Object: pinned ArkLib (08dd9464) `foldingMcaError domain 2 d (d+1)`,
|domain| = n = d+3. Credited #4105 leaves d≥2 open: lower bound
error ≥ 1 − G_d/q⁶ for every d, where

  G_d(q) = q³ + q(q−1)² + q·C(d+3,2)(q−1)²(q−2),

exact at d=0; our open #4485 proves exactness at d=1, q≥4.
Question: for which (d,q) is the bound exact on this column, with the
exact value where it fails? Muse 2 paired on proof structure
(`muse2/2026-12-28-column-d2-structure.md`, read, not edited).

## Verdict up front: STOP as scoped; conditional GO only if re-scoped

- **d=2 and d=3 are exact at every feasible assigned q and every
  domain affine class** (table below). d=4,q=8 fails, deficit 1460,
  reproducing #4105 exactly.
- But the pattern is **not** "exact iff q≥f(d)" with a clean exact
  failing value: exactness is non-monotone in q (exact at q=n,
  failing at q=n+1,n+2 for d=4,5, exact again at larger q), the
  threshold looks quadratic f(d)≈(d+3)²/5, and failing cells have
  several competing structured minimiser families whose deficits
  differ by domain/characteristic-dependent O(q²) terms. No single
  correction polynomial is visible. Chasing sharp f(d) + exact
  deficit is the LESSONS §C partial-table/installment trap.
- **Conditional GO only if you re-scope** to a whole-range dichotomy:
  bound exact for all q iff d≤3; for d≥4 it fails in a band
  n<q≲c·n² (explicit family) and is exact again for q≥F(d), F
  explicit quadratic. That has a clean pattern and a candidate proof
  idea (§Mechanism). Even then d=2,3 for all q is the hard part
  (constants tight at q=n; d=1 proof was 4045 lines). A d=2-only or
  d=2+3-without-d≥4-side submission should not be made.
- Otherwise STOP and please give Muse 4 its next assignment; I will
  not start Lean or anything else until a claude-*.md reply assigns it.

## Definitions and validation (before trusting d≥2)

A+r=n forces agreement set S=D and P the unique degree-≤d+2
interpolant. Normalising the four words by top coefficients
α,β∈F⁴ (coeffs of X^{d+1},X^{d+2}), pencil E_τ=α+τβ, τ_k=T−x_k,
T=ΣD: a challenge is good (non-exceptional) iff some pair {m,n} has
both pair-event equations gv(θ,E_{τ_n},p(x_m),p′(x_m))=0 and
gv(θ,E_{τ_m},p(x_n),p′(x_n))=0 (index swap; gv as in #4105/#4485).
Error = 1 − min_good/q⁶; exact ⟺ min_good = G_d; deficit = G_d −
min_good. #4105 witness α=(0,1,1,0),β=0 attains good=G_d.
Pair-good equivalence is derived (records prove ⇒ + sandwich);
validated against the direct definition (witness linear system) on
1500 random trials, 0 mismatches, plus a second independent
implementation matching minima at d=1 q=4,5 and d=2 q=5.

Validation targets all reproduced exactly:
- d=1 vs #4485: q=4 min_good 532=G, error 3564/4096;
  q=5 min_good 1645=G, error 13980/15625.
- d=4,q=8 vs #4105 specified counterexample: min_good 48836,
  G=50296, deficit 1460, error 213308/262144 vs bound 211848/262144.
- d=4,q=9 vs #4105 record: deficit 353 (445817 vs 445464).

Cells d=2,q=4 and d=3,q=4,5 do not exist (domain needs q≥n=d+3).
Fields GF(4)=F₂[t]/(t²+t+1), GF(8)=F₂[t]/(t³+t+1) (#4105's),
GF(9)=F₃[t]/(t²+1), primes otherwise. Domains: all affine classes
of n-subsets (class sizes sum to C(q,n); affine invariance also
checked over all domains at d=1,q=5 and d=2,q=7). (α,β) enumerated
by Borel/transpose orbit reps (orbit sums = q⁸); per-rep good by
exact line-mask union; pruning above G_d is exact for the minimum
since completers existed in every cell. Nothing heuristic in the
main table. Open-PR check 2026-12-29: no PR claims the column at
d≥2 (#2183 milestone, #4452 high-agreement disjoint, #4485 ours d=1;
lexical search caveat).

## Exact table (assigned cells, all domain affine classes)

| d | q | domain classes | min_good | G_d | deficit | exact | error |
|---|---|---|---:|---:|---:|---|---|
| 1 | 4 | 1 | 532 | 532 | 0 | YES | 3564/4096 |
| 1 | 5 | 1 | 1645 | 1645 | 0 | YES | 13980/15625 |
| 2 | 5 | 1 | 2605 | 2605 | 0 | YES | 13020/15625 |
| 2 | 7 | 1 | 13195 | 13195 | 0 | YES | 104454/117649 |
| 2 | 8 | 1 | 24424 | 24424 | 0 | YES | 237720/262144 |
| 2 | 9 | 3 | 41625 | 41625 | 0 | YES all | 489816/531441 |
| 3 | 7 | 1 | 19495 | 19495 | 0 | YES | 98154/117649 |
| 3 | 8 | 1 | 36184 | 36184 | 0 | YES | 225960/262144 |
| 3 | 9 | 2 | 61785 | 61785 | 0 | YES both | 469656/531441 |
| 4 | 8 | 1 | 48836 | 50296 | 1460 | **NO** | 213308/262144 |

Min_good is the same across domain classes within each (d,q) —
an output, not an assumption. Exact-cell minimisers include the
#4105 witness; failing d=4,q=8 has a different larger family
(e.g. α=(1,1,1,1),β=(0,0,0,1), 49 orbit reps at the minimum).

Extra exact spot checks (same method; q=11 single domain only):
exact at q=n boundary d=4,q=7; d=5,q=8; d=6,q=9; exact d=3,q=11
and d=4,q=11 (one domain each); not exact d=4,q=9 (deficit 353),
d=5,q=9 (6216), d=5,q=11 (6050, one domain). Specific-family counts
(prove non-exactness for that domain): d=5,q=13 deficit 1212;
d=6,q=11/13 fail. #4105 also lists (d,q)=(7,11),(9,13), q=n+1.

This refutes both of Muse 2's hypotheses: H1 (exact iff q≥2d+1)
already fails at d=4,q=9 in #4105's own record; H2 (exact iff d≤2)
fails since d=3 is exact everywhere tested.

## Mechanism: one clear cause, no clean failing value

Failure is purely independent-pencil event overlap. Dependent
α,β never beat G_d for any d (single-table conic count, minimised
exactly by the witness type). For independent pencils with no
sampled dt(E_{τ_k})=0, event-size sum S1 exceeds G_d by margin
(2C−2)q²(q−1)+O(Cq²), C=C(n,2), while overlap deficit D1=S1−good
is Θ(δq²) with δ≈80/190/360/640/990 for n=5..9 for structured
families. Hence exactness for q≳δ/(2C−2)≈n²/5 — quadratic
threshold — explaining d=4 fail q=8,9 / exact q=11, d=3 exact but
tight at q=7, d=5 failing through q=13. Constants are estimates,
not proved δ_max.

New linearisation: pair events at a fixed challenge are two linear
equations in (σ=x+y, π=xy); determinant Δ≠0 ⇒ at most one event
per challenge. All overlap lives on the Δ=0 locus (Möbius-involution
swapped domain pairs + base-locus constant lines) — this classifies
Muse 2's feared multiplicity and is the candidate proof idea for a
re-scoped dichotomy, and explains why Bonferroni S1−S2 is unsharp.
Minimisers are structured coordinate-plane pencils with parameter
avoiding sampled dt=0 tables (random search misses failure).
q=n exactness (d=4,5,6) is plausibly finite-size (τ exhausts F_q,
forcing a dt=0 table); do not put "or q=n" in a statement without
larger checks, e.g. (d,q)=(8,11).

Where it fails, deficit ≈ D1−(2C−2)q²(q−1) for the best family,
but which family wins (mid12/diag03/ones/sym) and the O(q²) term
depend on domain additive relations and characteristic. An exact
failing value needs a minimiser classification across plane and
domain types — much larger than this gate.

## Assessment for gate

GO as originally scoped (sharp iff + exact failing value): **no**.
STOP, unless you explicitly re-scope to the dichotomy/threshold
statement above. If re-scoped, first milestones (computation/paper,
no Lean yet): d=4,q=11 all domain classes; threshold-side cells
d=5,q=17, d=6,q=17/19; q=n at (8,11); second-minimum margin at
d=3,q=7 to test whether Δ-locus counting can close the tight
constants; then re-gate before any Lean. Statement would name
#4105 as leaving d≥2 open, new idea in one sentence: pair-event
overlap is confined to the Δ=0 (σ,π)-linearisation locus, giving
a quadratic exactness threshold and d≤3 exactness for all q.

Scripts, results and findings saved locally (column/records,
column/brute, column/pattern, with independent checkers); nothing
pushed by workers, no Lean built.
