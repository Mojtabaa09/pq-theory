# Strip gap 2e<m<3e: brute force + proof progress

2026-12-31. Support for Muse 1. No Lean written; nothing
pushed/installed; no fetched code run. Files: `check.py`, `search.c`
(own C), `output.txt` (all checks passed: 1,690 checks, 0 fails;
exact searches inside).

Setting (from `brute-strip/REPORT.md`, `brute-strip-witness/REPORT.md`):
`t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`, `e=n-A`, `0<=e<m`,
`s>m`. Exact error `1/q` if `m<=2e`, else `(q^2-q+1)/q^3` conjectured.
Remaining proof gap was `e>=3`, `2e<m<3e` (e<=2 and m>=3e closed in
brute-strip-witness). Counterexample would be `g` and every
`f+lambda*g` marked-close (agree on >=A points with a degree-exactly-d
polynomial), giving count `q^2` instead of `q^2-q+1`.

## Verdict: no counterexample; gap narrowed, not fully closed

- **Exact:** `e=3,m=7,d=1,n=8` over GF(8) (domain=all points),
  GF(9) (domain=8 of 9 points; all such domains affine-equivalent),
  GF(11) (domain={0,...,7} only): every syndrome line
  `alpha+T*beta` with `alpha,beta` and all `alpha+T*beta`
  `<=3`-sparse has `|supp(alpha) union supp(beta)|<=3`
  (joint agreement), and there are **0 marked solutions**
  (no leads `u,v!=0` with `u+T*v+delta(T)!=0` for all `T`, where
  `delta(T)=L(alpha)+T*L(beta)-L(alpha+T*beta)`,
  `L(sigma)=sum c_x phi(x)`, `phi` = coeff of `X^d` in
  `omega(X)/(X-x)`). Pairs searched: 425,885,769 / 932,019,841 /
  3,466,972,161; lines all-T-in-S: 14,093,632 / 28,821,312 /
  97,113,280; lines with union>e: **0** in each field.
  Note syndrome lines alone are plentiful; the marked/lead
  condition and union<=e are what kill them.
- **Heuristic:** population search (structured marked codeword +
  e errors, mutation/selection) in gap cells
  `(q,d,m,e)=(11,2,8,3),(13,1,8,3),(11,1,9,4),(13,1,11,5)`:
  best exceptional count exactly `q^2-q+1` in each cell
  (111/157/111/157), no counterexample. Absence is not proof.
- **Proof progress:** puncture reduction to core `m=2e+1`;
  locator polynomial `L(T,X)` with `deg_T<=e`; a new
  `N(T,z)` counting argument giving, in the core case with all
  error supports of size exactly `e`,
  `(d+1)(t+1)<=d*e` where `t=|E_f cap E_g|`; this plus pair-average
  intersection **closes `d=1`, core, all-supports-e**. Remaining:
  `d>=2`, or some (not all) supports `<e`. Do not start Lean yet.

## Reductions

Assume `g` and every `w_T=f+T*g` (`T in F_q`) marked-close, `m>2e`.
Unique close marked codewords `P_T,P_g` (distance `m>2e`), error
supports `E_T,E_g`, `|E_T|<=e`, agreement sets `T_T` complements.
If `|E_f union E_g|<=e` then `f,g` agree with `P_f,P_g` on a common
set of size `>=A`, so `P_T=P_f+T*P_g` by uniqueness and its leading
coefficient is affine in `T` with nonzero slope `lead(P_g)`,
vanishing somewhere — contradiction. Hence a counterexample needs
`|E_f union E_g|>e` for every pair of line points used as endpoints.

- **Induction on e:** if every line point has support `<=e-1`, it is
  a counterexample at radius `e-1` (agreement `A+1`), `m>2(e-1)`.
  Base `e<=2` closed in brute-strip-witness. So a minimal
  counterexample has some point of support exactly `e` — but not
  necessarily all points; this is one remaining case below.
- **Puncture to core m=2e+1:** if `m>2e+1`, puncture a point
  `x0 in T_f cap T_g` (nonempty: size `>=n-2e>d>=1`). New parameters
  `n-1,d,m-1,A-1`, same `e`, line still marked-close at radius `e`.
  Iterate to `m=2e+1`. Caveat: supports can drop below `e` after
  puncturing, so the all-supports-e argument below does not
  automatically transfer; see Remaining gap.

## Locator polynomial

Syndromes `alpha,beta in F^{m-1}`, `sigma_T=alpha+T*beta`,
moments `s_j(T)=sum_x mu_T(x)x^j`, `mu_T(x)=c_x+T*d_x` supported on
`U=E_f union E_g` (`c,d` error-syndrome coefficients of `f,g`).
Hankel matrix `M_T=(s_{i+j}(T))_{0<=i<e,0<=j<=e}` (needs
`m-1>=2e-1`, true since `m>2e`); its signed `e x e` minors give
locator coefficients `l_j(T)`, polynomials in `T` of degree `<=e`.
`L(T,X)=sum_j l_j(T)X^j`. If `|E_T|=e` then
`L(T,X)=l_e(T)prod_{x in E_T}(X-x)` with `l_e(T)!=0`; if
`|E_T|<e` then `L(T,X)=0`. In particular, if `|E_f|=e` and
`x notin E_f`, then `L(T,x)` is not identically zero (value at
`T=0` nonzero), so `deg_E(x):=#{T:x in E_T}<=e`. Similarly from
`T=infinity` if `|E_g|=e` and `x notin E_g`.

## N(T,z) counting argument (all supports = e)

Assume now `|E_T|=e` for all `T` and `|E_g|=e` (so also `|E_f|=e`).
Write `r=|U|`, `t=|E_f cap E_g|`, so `r=2e-t`, and
`nu_T(x)=mu_T(x)L(T,x)` for `x in U`.

Moments vanish: for `V` of degree `<=m-e-2`,
`sum_{x in U} nu_T(x)V(x)=0`. Indeed `L(T,X)V(X)` has degree
`<=m-2`, pairing it with `sigma_T` gives the left side via `U`,
and gives `sum_{y in E_T}e_y L(T,y)V(y)=0` via `E_T`.

Hence `N(T,z):=sum_{x in U}nu_T(x)prod_{y in U,y!=x}(z-y)`
satisfies `deg_z N<=r-m+e` (Laurent expansion of
`sum nu_T(x)/(z-x)=N(T,z)/prod_U(z-x)` vanishes to order `m-e`),
and `deg_T N<=e+1` (`mu` affine, `L` coefficients degree `<=e`).
Moreover `N(0,z)=0` (`nu_0(x)=c_xL(0,x)=0` on `U`: `L(0,x)=0` on
`E_f`, `c_x=0` on `E_g\E_f`) and the `T^{e+1}` coefficient is `0`
(same argument at infinity with `E_g`). So `N(T,z)=T*N_1(T,z)`,
`deg_T N_1<=e-1`. Exceptional `T` with `N(T,.)=0` in `z` number
at most `e` (`T=0` plus roots of a nonzero coefficient of `N_1`;
`N_1` is not bivariate-zero when `E_f!=E_g`, since for
`x` in the symmetric difference `nu_T(x)` is not identically zero;
if `E_f=E_g` then `r=e`, joint agreement, already excluded).

For non-exceptional `T`, every `x in U cap E_T` is a root of
`N(T,z)` (there `nu_T(x)=0`), so
`|U cap E_T|<=r-m+e`, i.e. `|E_T\U|>=m-r=:s>=1`
(`r<=2e<m`). Summing over `T` and bounding
`deg_E(x)<=e` for `x notin U` (locator, above):

```
(q-e)*s <= sum_{x notin U}deg_E(x) = sum_T|E_T\U| <= (n-r)*e.
```

Core case `m=2e+1`: `s=t+1`, `n-r=d+s`, `q>=n=d+2e+1`, giving

```
(d+1)(t+1) <= d*e,   i.e.   t <= de/(d+1)-1.        (*)
```

(Algebra checked exactly in `check.py`.) In particular
`t<e` is forced quantitatively; e.g. `d=1`: `t<=e/2-1`.

**d=1, core, all supports e: closed.** Apply (*) to every pair of
distinct finite line points `S,T` (endpoints `w_S,w_T`, infinity
point `g`; same argument): `|E_S cap E_T|<=e/2-1` for all pairs.
But `sum_x deg_E(x)=qe` and convexity gives average pair
intersection `>= e(qe/n-1)/(q-1)` with `n=2e+2`, `q>=n`, which is
`>e/2-1` for all `e>=3` (checked exactly in `check.py`; the bound
is increasing in `q`, minimum at `q=n`). Contradiction.

## Remaining gap (exact)

Still open: `e>=3`, `2e<m<3e`, in core form `m=2e+1`, with either
`d>=2` (where (*) only restricts `t<=de/(d+1)-1`, compatible with
pair-average intersection), or some line point of support `<e`
while another has support `=e` (minimal-e case; puncturing to core
can create this). Brute force finds no counterexample in the exact
`e=3` cells above or heuristically at `e=4,5`, and the value
`q^2-q+1` is attained by `f=g=X^d`, but the dichotomy is **not yet
proved** in the remaining region. A proof presumably needs the
`N(T,z)` argument with support `<e` endpoints (degree drops in
`L(T,X)` should help: if `|E_g|<e` then `deg_T L<=e-1` and
`deg_E(x)<=e-1` outside `U`), or a stronger count for `d>=2`
(e.g. applying `N(T,z)` to triples of endpoints, or bounding
exceptional `T` below `e` using `E_T` containing the symmetric
difference at exceptional `T!=0`).

## Recommendation

Paper-first, do not start Lean yet: (1) close the remaining
`d>=2` / support-`<e` step above, or find a counterexample there
(which would change the value); (2) authenticated
credited+open+closed all-author census at gate time incl. PR
titles with exact formula words and body check of #3970/#4576
(census-strip: PARTIAL, no STOP claimant); overlap = STOP.
Root must state the full dichotomy in one statement, `1<=d`
explicit, cite #3361 (open cell + `1/q` upper bound), #3284,
bridge/columns, #3970. Fallback if the gap step fails: exact
`1/q` for `m<=2e`, exact `(q^2-q+1)/q^3` for `m>=3e` or `e<=2`
(and now `d=1,m=2e+1`, all supports `e`), open in between —
weaker, likely thin, probably STOP as a root.
