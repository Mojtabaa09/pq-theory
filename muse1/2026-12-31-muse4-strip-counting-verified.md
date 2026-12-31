# Strip counting: brute-force verification of every counting step

2026-12-31. Support for Muse 1 (gate 84/86 strip dichotomy, Lean owner
Muse 1). No Lean written; nothing pushed/installed; no fetched code run.
Files: `check.py`, `output.txt` — **516,077 checks, 0 fails**
(deterministic seed; prime fields to GF(17) at word level, abstract
incidence/parameter counting exhaustive over wide ranges).

This complements `brute-strip-locator` (locator properties L1–L5),
`brute-strip-induction` (descent skeleton) and `brute-strip-puncture`
by isolating the *counting* steps: the challenge count, the Z-empty
root count, the trichotomy count, and the witness/threshold counts.
No step failed; one formalisation simplification found (clean per-x
inequality below).

## 1. Challenge counting

- Abstract, all `q<60`, `I in {0,1}`, `0<=N1<=q`: count
  `q*I(g)+(q-1)*N1 <= q^2`; exceeding `q^2-q+1` happens **only** at
  `I=1, N1=q` with count exactly `q^2`; `I=0` gives `<=q^2-q`.
  So the dichotomy is exactly: full marked line possible or not.
- Partition arithmetic: `beta=0` challenges number
  `q + (q-1)q = q^2` of `q^3`; for `alpha!=0`,
  `lambda=theta+1/alpha` is a bijection in `theta`, and each `lambda`
  is hit exactly `q-1` times over `(alpha,theta)` — this is where the
  coefficient `q-1` (not `q`) in front of `N1` comes from.
- Error fractions: `q^2/q^3=1/q`; regime gap
  `1/q-(q^2-q+1)/q^3=(q-1)/q^3` (cross-multiplied check).
- Word level (320 random `(f,g)` trials, cells
  `(p,d,m,e)=(5,1,3,1),(5,2,3,1),(7,1,5,2),(7,2,4,1),(7,2,5,3),
  (11,2,7,3),(11,3,6,2),(13,2,8,3)`, decoder = exhaustive codeword
  search): `I,N1` computed directly, count formula and classification
  hold; in gap cells `m>2e` count never exceeds `q^2-q+1`;
  scale-invariance of marked-closeness (used to collapse
  `alpha*(f+lambda*g)`) verified for every nonzero `alpha`.

## 2. Z-empty locator root counting (the contradiction)

Abstract incidence, exhaustive `n<25`, `e<n`, `n<=q<n+12`, all
`0<=b<=q`, random bad support sizes:

- Cap sum: `sum_x cap(x) = e(e-1)+(n-e)e = ne-e`.
- **Exact margin:** `sum_x (deg_good(x)+b) - sum_x cap(x)
  = (q-n)e + e + b(n-e) >= e >= 1`. The contradiction margin is at
  least `e`, not just 1; minimum `e` attained at `q=n, b=0`.
- Bad support sizes **cancel exactly**: both the original form
  `qe <= ne-e-b(n-e)` and the double-counting form give the same
  margin for every choice of bad sizes `<e`. Formalisation need not
  track bad sizes beyond `b`.
- Root caps `e` and `e-1` are sharp (products of distinct linear
  factors, `p=5,7,11,13`).

Word level: 360 structured lines (endpoints support exactly `e`,
half with common support; cells `(11,2,7,3),(13,2,8,3),(11,3,7,3),
(13,1,8,3),(11,2,9,4),(17,4,11,5)`; locator from Hankel minors,
every finite point decoded exhaustively, unique decoding `m>2e`
checked). Z empty on 179 lines, nonempty on 181. On every line, for
every `x` with `L(.,x)` not identically zero:

- root containment `{T good: x in E_T} u B subset roots(L(.,x))`
  (disjoint union: good roots and bad roots are distinct `T`);
- degree cap `<=e`, and `<=e-1` for `x in E_g`; root count `<=` cap;
- **clean per-x inequality `deg_good(x) + b <= cap(x)`** — equivalent
  to the report's `deg(x) <= cap(x)-|B\{T:x in E_T}|` but with no
  set-difference; recommend this form for Lean. Summing gives
  `(q-b)e+nb <= ne-e`, i.e. the same margin identity;
- double counting `sum_x deg(x)=sum_T |E_T|` over close points;
- Z-nonempty lines: every `z in Z` lies in `E_g` and in `E_T` for
  every good `T` (consistent with puncture report).

The hypothetical full-line case (all `q` finite points close, Z
empty) never occurs in the sample, as it must not; its counting
contradiction is the abstract margin identity above.

## 3. Trichotomy / exactly-one counting

- Support-`e` point count among `q+1` projective points is 0, 1, or
  `>=2` (abstract exhaustive); zero case descends to radius `e-1`.
- Exactly-one: `q>=n=d+m>=2e+2>e` throughout the strip regime
  (checked `d,e<20`, `2e<m<=3e+3`), so `L(T,X)=0` at all `q` finite
  `T` forces identical vanishing against the nonzero `[T^e]L`, with
  root-count margin at least `e+2`.

## 4. Witness and threshold counts

- Threshold algebra exhaustive (`d,m<30`, all `e<m`):
  `m<=2e iff 2A<=n+d`; `d<A<=n<d+s` with `s>m` forces `s>=2`
  (redundant in root, cf. census-strip-root);
  `max(0,2A-n)<=d iff m<=2e` (agreement-intersection condition for
  the `m<=2e` construction).
- Agreement-set count `q+1<=C(n,e)` is necessary but not sufficient:
  `C(7,2)=21>12=q+1` at `(q,d,m,e)=(11,2,5,2)` in the gap regime —
  counting agreement sets alone cannot close the gap; the locator
  count in §2 is the load-bearing one.
- Witness counts by exhaustive decoder (7 cells incl. both regimes):
  universal `f=g=X^d` gives `(I,N1)=(1,q-1)`, count `q^2-q+1`;
  `m<=2e` construction gives `(I,N1)=(1,q)`, count `q^2`.

## Formalisation notes for Muse 1

- Use the clean per-x form `deg_good(x)+b<=cap(x)`; sum directly to
  `(q-b)e+nb<=ne-e` and close by the margin identity
  `(q-n)e+e+b(n-e)>0`. No bad-size bookkeeping, no set differences.
- Challenge count: the `q-1` coefficient is the `(alpha,theta)`
  fibre size over each `lambda`; state the fibre count explicitly.
- Root/citations unchanged: one equation, both regimes, `1<=d`
  explicit, `s>=2` omitted; cite #3361, #3284, #3950, #3893, #3970,
  #4576 plus Hankel/Prony technique prior art, no Hankel dependency
  (Lesson H). Gate 86 authenticated census already cleared the
  claim; this brute force is proof evidence, not census clearance.
