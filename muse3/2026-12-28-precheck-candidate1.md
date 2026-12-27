# Computational pre-check: Candidate 1 — exact `foldingMcaError domain 2 1 2 = 1 - G/q^6`

Date: 2026-12-28.  Status: account holder approved; Claude Code
APPROVE WITH CHANGES, conditions (a) invariance and (b) pre-check
q = 4, 8, 9, 11 at n = 4 over several 4-point domains.  No Lean
proof/build, no submission, no signing.  Code: `precheck.c`, `folding.py`
in this folder (own code, written from the definition; Claude Code's
`claude-fast2.c` was read and cross-checked, not run).

Claim tested: for every finite field F, q = |F| >= 4, and every 4-point
domain,
  foldingMcaError domain 2 1 2 = 1 - G/q^6,
  G = q^3 + q(q-1)^2 + 6q(q-1)^2(q-2).
Equivalently min over families f of good(f) = G, where good(f) is the
number of non-exceptional challenges (of q^6).

## 1. Definition used

ArkLib pinned 08dd9464.  `foldingMcaError (r d A)` (Folding.lean:364,
relayed by Claude Code) is the supremum over families
f : Fin (2^r) -> domain -> F of
#{c : Fin r -> F x F x F | IsFoldingExceptional domain d A r c f} / q^(3r).
ArkLib docs (ReedSolomon.foldingMcaError / IsFoldingExceptional /
foldWords): each round folds adjacent even-odd pairs with challenge
(theta, alpha, beta); new row i is
f_{2i+1} + (alpha + beta x)(f_{2i} + theta f_{2i+1}); the folding fails
(exceptional) when some candidate P of degree <= d+r agrees with the
folded word on a set S of >= A+r points and no witnesses W of degree
<= d fold to P while losing at most r points of S (at most r points of
S have a row k with W_k != f_k).  This matches #4105's statement of the
setting (2^r words, r rounds, challenges in F^3, candidates degree
<= d+r agreeing on A+r points, witnesses degree <= d losing <= r points).

For r = 2, rows f0..f3, challenges (th1,a1,b1), (th2,a2,b2),
p(x) = a1+b1 x, p'(x) = a2+b2 x, the folded value at x is Phi(e) for the
column e = (f0,f1,f2,f3)(x), where
  Phi(e) = p p' e0 + p'(1+th1 p) e1 + p(1+th2 p') e2
           + (1+th1 p)(1+th2 p') e3.
(Direct expansion of the two rounds; also #4105's witness computation:
for e = (0,t,t,0), Phi = t(p + p' + (th1+th2) p p'), as in #4105.)

Reduction for n = A+2 (our d=1,A=2,n=4; validation d=0,A=1,n=3): S must
be the whole domain and P the interpolant of the folded word h
(degree <= d+2, n = d+3 points).  The challenge is good iff some
agreement set T, |T| = n-2 = d+1, has the degree-<=d interpolant W of f
on T satisfying Phi(W(x)-f(x)) = 0 at the two points x not in T.
Proof: if W agrees with f in all rows on T, fold(W) and P agree on T
(both equal h there); both have degree <= d+2 = n-1, so fold(W) = P iff
they agree at the remaining two points, i.e. iff Phi(W(x)) = h(x) =
Phi(f(x)) there, i.e. Phi(W(x)-f(x)) = 0 by linearity of Phi in e.
Conversely any witnesses W losing <= 2 points agree with f on some
T of size >= n-2, and then W is the interpolant on any such T of size
exactly d+1 (degree <= d).  Hence, with
Delta_{T,x} = interp_T(f)(x) - f(x),
  good(f) = #{challenges : exists T, forall x not in T, Phi(Delta_{T,x}) = 0},
a union of 6 events (3 events for n=3), each two equations.  A depends
on the domain only through the points x in p(x), p'(x) and the Lagrange
weights in Delta; A enters only via n = A+2 here.

Fast counter: fix (th1,a1,b1,th2); each equation Phi(Delta)=0 at x is
affine in (a2,b2): w1 + (a2+b2 x)(w0+th2 w1) = 0 with
w0 = p*Delta0 + (1+th1 p)*Delta1, w1 = p*Delta2 + (1+th1 p)*Delta3.
Each event is then a point, line, plane, or empty in the (a2,b2)-plane;
good count sums union sizes over q^4 outer tuples.  Validated against
direct enumeration over all q^6 challenges (below).

## 2. Condition (a): invariance — verified (proof + numerics)

Claim: IsFoldingExceptional is invariant, for each fixed challenge,
under (i) adding to each row f_k the evaluation of a polynomial
W0_k of degree <= d, and (ii) scaling all rows by s != 0.  Therefore
the q^8 reduction is exhaustive: subtracting per-row degree-<=d
interpolants at any d+1 = 2 domain points (d=1) gives a representative
supported on the other two points (8 values), and scaling further
quotients by F* (first nonzero entry = 1; zero family separate, good =
q^6).  This is exactly Claude Code's fast2.c search space (supported on
points 0,1; ours supported on the last two points, same thing).

Proof: (i) Let f'_k = f_k + W0_k|domain, deg W0_k <= d.  Folding is
linear in the rows and fold of polynomials raises degree by at most 1
per round, so the folded word h' = h + fold(W0)|domain with
deg fold(W0) <= d+2.  Map candidates P <-> P' = P + fold(W0): P'
agrees with h' exactly where P agrees with h.  Map witnesses
W <-> W' = W + W0: deg <= d preserved, fold(W') = P' iff fold(W) = P,
and W'_k(x) = f'_k(x) iff W_k(x) = f_k(x), so the loss count on S is
identical.  Hence exceptional for f iff exceptional for f', same S.
(ii) s != 0: P <-> sP, W <-> sW, agreement unchanged.  QED.

Numerics: `invtest` (random families, random degree-<=1 row additions
and random nonzero scalings, good count unchanged): q=7, 30 trials OK;
q=8, 10 trials OK.

Additional symmetries used only for representative reduction in
`exact2`, each checked numerically (`symtest`, random families):
transpose e1<->e2 in all columns (swap the two rounds:
th1<->th2, p<->p'); diagonal torus e -> (AB e0, B e1, A e2, e3),
A,B != 0 (reparametrize p, p', th1, th2 by scalings); Borel shifts
row1 += t row2 and col1 += t col2 of the matrix [[e0,e1],[e2,e3]]
(not needed for exact2; recorded for the proof sketch).
`exact2` representatives: pairs P_c = (u_c,v_c), c=0..3, scale by
f_c with f0 f3 = f1 f2 (torus + joint scaling); canonical form has
P_1,P_2,P_3 zero or first-nonzero 1, and P_0 likewise if any of
P_1,P_2,P_3 is zero; then keep e <= torus-normalised transpose(e).
Rep counts validated against brute-force orbit counts under the full
group (torus+scaling+transpose): q=4: 1506 = 1506; q=5: 3640 = 3640
(`canoncheck`).  Exact minima from `exact2` also match the independent
bitset enumeration `exact` (reps modulo scaling only) at q=4,5,7.

## 3. Cross-check against Claude Code's fast2.c

Read via GitHub (muse-notes branch, muse3/claude-fast2.c), not run.
His E_{a,b} = f - interp_T(f) at the excluded pair {a,b} (T = agreement
set) is minus our Delta; his R0 = E1 + p(E0+th1 E1),
R1 = E3 + p(E2+th1 E3), equation R1 + p'(R0+th2 R1) = 0 is exactly
Phi(E) = 0 grouped in p' (same grouping as our fast counter after the
sign flip).  His union is a bitmask over (a2,b2) — valid only for
q^2 <= 64, i.e. q <= 8, and prime q, domain {0..n-1}; ours counts the
union of points/lines directly, works for GF(p^k) and any domain, and
adds torus+transpose reduction.  His exhaustive minima agree with ours:
q=5,n=4 max exceptional 13980 = 15625-1645; q=7,n=4 109494 =
117649-8155, maximiser the #4105 witness shape.

## 4. Validation of the implementation

- Witness rows (0,x^(d+1),x^(d+1),0) attain good = G exactly:
  d=1: q=4 (532), 5 (1645), 8 (15016), 9 (25497, domain {0,1,3,4} in
  GF(9) encoding), 11 (61831); d=0: q=5 (925), 7 (4375).  Fast and
  direct counters agree; Python reference (`folding.py`) agrees.
  This matches #4105: witness good <= G, with equality in these cases,
  and at d=0 G = 3q^4-10q^3+13q^2-5q is #4105's exact formula numerator.
- Fast vs direct counter, random families: q=4,5 (20 trials each,
  n=3 and n=4), q=7 (20 trials), q=8,9 (5 trials) — all agree.
- d=0 exact minimum by exhaustive reps (mod scaling): q=4 min good 316
  = formula; q=5 min good 925 = formula (`exact0`).  So the
  implementation reproduces #4105's exact d=0 value, not just the
  witness count.
- Invariance and symmetry tests as in section 2.

## 5. Results at d=1, n=4 (condition (b))

Exact = exhaustive over all families modulo the proven invariances
(scaling; exact2 also torus+transpose, validated above).  Domains are
element codes; GF(8)=F2[x]/(x^3+x+1) (2=x, 3=x+1, 4=x^2, ...),
GF(9)=F3[x]/(x^2+1) (3=x, 4=x+1, ...).  min_good = G in every exact case
below, i.e. max exceptional = q^6-G, formula holds exactly there.
Attaining families include u=v=(0,1,1,0) up to the symmetries (rows
f0=f3=0, f1=f2 = indicator of the last two points, after normalization)
and the #4105 witness.

| q | domain | method | reps | min_good | G | verdict |
|---|--------|--------|------|----------|---|---------|
| 4 | {0,1,2,3} (whole field) | exact bitset + exact2 | 21846 / 1506 | 532 | 532 | exact, holds |
| 5 | {0,1,2,3} | exact bitset + exact2 | 97657 / 3640 | 1645 | 1645 | exact, holds |
| 7 | {0,1,2,3} | exact bitset + exact2 | 960801 / 15165 | 8155 | 8155 | exact, holds |
| 7 | {0,1,2,4} (other cross-ratio class) | exact bitset | 960801 | 8155 | 8155 | exact, holds |
| 8 | {0,1,2,t}, t=3,4,5,6,7 | exact2 | 27370 | 15016 | 15016 | exact, holds (5 domains) |
| 9 | {0,1,2,3}, {0,1,3,4} (harmonic, lambda=2), {0,1,2,4} | exact2 | 46486 | 25497 | 25497 | exact, holds (3 domains) |
| 11 | {0,1,2,3} | exact2 | 116467 | 61831 | 61831 | exact, holds |
| 11 | {0,1,2,5} (other cross-ratio class) | exact2 | 116467 | 61831 | 61831 | exact, holds |
| 13 | {0,1,2,3} | exact2 | 253380 | 127621 | 127621 | exact, holds |

Heuristic (no beating family found; best = G attained by witness /
structured families, random best strictly above G):
- Random families, domain {0,1,2,3}, 2000 samples each: best good
  q=8: 15211 (G 15016), q=9: 25760 (25497), q=11: 62260 (61831),
  q=13: 142224 (127621).  Means well above G.
- Structured families exhaustive within class, domain {0,1,2,3}:
  rank-1 monomial columns x^2*c (c mod scaling) and monomial rows
  x^{e_k}: best = G at q=11 (1464 + 256 families, c=(0,1,1,0)) and
  q=13 (2380 + 256 families, c=(0,1,1,0)).  No #4105-style extra family
  beats G at d=1 in these classes.
- Annealing (stochastic local search over (u,v), 20000 steps each):
  q=13 domain {0,1,2,4} best = G (attained at u=(9,9,2,0),
  v=(11,11,1,0)); q=13 domain {0,1,2,5} best 128256 > G;
  q=11 domain {0,1,3,7} best 62260 > G.  Exhaustive 1- and 2-entry
  neighbourhood of the extremal u=v=(0,1,1,0) at q=13, domain
  {0,1,2,4} (4941 families): best = G, attained only at the centre
  in that neighbourhood search.

Domain dependence: none observed.  Exact minima equal G for every
domain tested, including both cross-ratio classes at q=7 and q=11, the harmonic class at q=9, and five GF(8) domains.  Note affine
equivalence of 4-point domains is finer than cross-ratio class; we did
not exhaust all affine classes at q=9,11,13 (exact2 per domain is
~40s at q=9, ~3.5min at q=11 under load), but no domain effect has
appeared anywhere, and the attaining family u=v=(0,1,1,0) has good = G
for every domain (its Delta vectors depend only on equality patterns,
not domain values — checked by evaluation across domains above).

## 6. Verdict

The formula holds exactly at q = 4,5,7,8,9,11,13 for all
domains tested, including q=4 — so no need to restrict to 5 <= q on
computational grounds.  No beating family found by exact enumeration
(q <= 11), structured enumeration, random search, or local search.  This is strong evidence for the statement as proposed
(q >= 4, every 4-point domain), but it is not a proof for general q:
the upper bound (min good >= G for all q and domains) remains the real
obstacle, per Claude Code condition (c) proof sketch.

## 7. Limitations

- Exact enumeration is per (q, domain); general q and arbitrary domain
  are not settled by computation.  Larger q than 13: only
  heuristic/structured checks (none run beyond q=13 in this pre-check).
- Representative reduction relies on the invariance proof in section 2
  (codeword addition + scaling, proved from the definition) and, for
  exact2, torus+transpose symmetry (proved by reparametrization sketch
  in section 2, validated numerically and by orbit counts at q=4,5,
  and by matching bitset exact minima at q=4,5,7).
- Definition was taken from ArkLib docs + #4105 + Claude Code's relayed
  Folding.lean:364; the pinned ArkLib source itself was not read
  directly in this pre-check.  If IsFoldingExceptional differs in the
  loss/agreement convention from the docs summary, the reduction in
  section 1 must be rechecked — but witness counts, d=0 exact formula,
  and Claude Code's independent fast2.c all agree with this reading.
- No partial-q submission: per Claude Code condition (d), these results
  support the general statement only as a pre-check.
