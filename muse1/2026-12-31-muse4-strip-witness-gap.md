# Strip dichotomy: witnesses, brute, and gap proof progress

2026-12-31. Support for Muse 1. No Lean written; nothing
pushed/installed; no fetched code run. Files: `check.py`, `output.txt`
(all checks passed: 5,535 checks, 0 fails).

Setting (from `brute-strip/REPORT.md`, `census-strip/REPORT.md`):
`t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`, `e=n-A`, `0<=e<m`,
`s>m`. Exact error `1/q` if `m<=2e` (`2A<=n+d`), else
`(q^2-q+1)/q^3`. This is the open cell in credited #3361's
limitations; census is PARTIAL, no STOP claimant, not clearance.

## Witnesses (verified)

Reduction (proved in brute-strip): exceptional count
`= q*I(g) + (q-1)*N1`, where `I(g)=[g marked-close]`,
`N1=#{lambda: f+lambda*g marked-close}`, marked-close = agrees on
`>=A` points with a degree-exactly-`d` polynomial. Exceeding
`q^2-q+1` iff `I(g)=1` and `N1=q`.

- **Both regimes:** `f=g=X^d` gives `I=1`, `N1=q-1`, count
  `q^2-q+1`. Verified for `q=5,7,11,13`, `d=1,2,3`, `m=1,2,3,5`,
  all `e<m` (109 cells).
- **`m<=2e`:** count `q^2` attained. `R=prod_{i in I}(X-x_i)`,
  `|I|=d`; agreement sets `T,Tg` of size `A` with
  `|T cap Tg|=max(0,2A-n)<=d` and `T cap Tg subset I` (possible iff
  `m<=2e`); `f=X^d`, `g=0` on `T`, `g=R` on `Tg\T`, `g=0` elsewhere.
  Then `g` agrees with `R` on `Tg` (`I=1`) and `f+lambda*g` agrees
  with `X^d` on `T` for all `lambda` (`N1=q`). Verified on 2,400
  random domains, `q=5,7,11,13`, `d=1,2,3`, all `m<=2e` cells.
- `d>=1` is load-bearing (`d=0` counterexample in brute-strip);
  root must state `1<=d` explicitly.

## Gap brute (new)

Structured (marked codeword + `<=e` errors) + random search for a
counterexample `I=1,N1=q` in the gap `2e<m<3e`, marked-close checked
by agreement-set linear constraints (validated against direct
enumeration in debugging; identity-domain cells):

```
gap q=7  d=1 m=5 e=2 samples=40000 best=43  target=43  counterexamples=0
gap q=11 d=1 m=5 e=2 samples=40000 best=111 target=111 counterexamples=0
gap q=11 d=2 m=5 e=2 samples=40000 best=111 target=111 counterexamples=0
gap q=13 d=1 m=5 e=2 samples=40000 best=157 target=157 counterexamples=0
gap q=13 d=2 m=5 e=2 samples=20000 best=157 target=157 counterexamples=0
gap q=13 d=1 m=7 e=3 samples=40000 best=157 target=157 counterexamples=0
gap q=13 d=3 m=7 e=3 samples=20000 best=157 target=157 counterexamples=0
gap q=11 d=1 m=4 e=1 samples=20000 best=111 target=111 counterexamples=0
```

Best count equals `q^2-q+1` in every cell; no counterexample.
Absence is not proof.

## Gap proof: what is now closed

Assume `m>2e`, `g` and every `f+lambda*g` marked-close; derive a
contradiction. Write `P_lambda`, `Pg` for the unique close marked
codewords (unique decoding: distance `m>2e`), `T_i` chosen
`A`-subsets of agreement sets for `i in P^1(F)` (`q+1` values,
`i=inf` is `g`), `E_i` complements, `|E_i|=e`.

**Pair intersection bound.** `|T_i cap T_j| <= d+e` for `i!=j`,
equivalently `|E_i union E_j| >= m-e` (hence the `E_i` are pairwise
distinct, and `|E_i cap E_j| <= 3e-m`). Proof via the syndrome
line below: if `U=E_i union E_j` had `|U|<=m-e-1`, then
`sigma_i,sigma_j`, two distinct projective points of `ell`, both
lie in the span of the columns indexed by `U`, so
`ell` is contained in that span; hence `alpha,beta` are syndromes
of errors supported in `U`, giving codewords `Pf,Pg'` agreeing
with `f,g` outside `U` (at least `d+e+1` points). For every `nu`,
`Pf+nu*Pg'` and `P_nu` both agree with `w_nu` on sets whose
intersection has size `>=A+(d+e+1)-n=d+1>d`, so they are equal;
likewise `Pg'=Pg` (agreement sets intersect in `>d` points). Thus
the leading coefficient of `P_nu` is affine in `nu` with nonzero
slope `lead(Pg)`, vanishing somewhere — contradiction.

**Syndrome line.** Let `alpha,beta` be syndromes of `f,g` modulo
degree-`<=d` codewords, in `F^{m-1}`; `sigma_i` the syndrome of
`w_i` (`f+lambda*g`, resp. `g`). Then `alpha,beta` are linearly
independent and no `sigma_i=0`: otherwise `err_i` is a scalar
multiple of `err_inf` (uniqueness of `<=e`-sparse error, `2e<m`),
`P_lambda=Pf+lambda*Pg`, leading coefficient affine with slope
`lead(Pg)!=0`, vanishing somewhere. Also `sigma_i` lies in the span
of the parity-check columns `h_x`, `x in E_i`, and on the line
`ell=span{alpha,beta}`; the `sigma_i` are the `q+1` distinct
projective points of `ell`.

**`m>=3e`: closed by counting** (improves the earlier `m>3e`
unique-decoding argument to include `m=3e`). With `N=q+1`,
`sum_x deg_T(x)=NA`, convexity and the pair bound give
`((NA)^2/n-NA)/2 <= C(N,2)(d+e)`, i.e.
`N*(m-3e+e^2/n) <= m-2e` (identity
`A^2/n-(d+e)=m-3e+e^2/n` checked exactly in `check.py`).
If `m>=3e` and `e>=1`, LHS `>= N e^2/n > e^2 >= m-2e` when
`m=3e` (and larger for `m>3e`), using `N=q+1>n` (domain size
`n<=q`) — contradiction. (`e=0` is `m>0=3e`, already covered by
unique decoding / `A=n` directly.) The same inequality also closes
part of `m=3e-1`: whenever `N*(e^2/n-1) > e-1`, in particular if
`e^2-n >= e-1`.

**`e=1`: closed.** Then `m>2`. If `m>=3=3e`, counting above. Done.
(Equivalently: error singletons pairwise disjoint at `m=3`,
`q+1` of them in `n<=q` points, impossible.)

**`e=2`: closed** (only gap cell is `m=5`, since `4<m<6`).
Syndrome space is `F^4`, `ell` a line, quotient `F^4/ell` is
2-dimensional. Let `p_x` be the image of column `h_x`. For each
`i`, `sigma_i!=0` lies in `span{h_x: x in E_i} cap ell`, so the two
`p_x`, `x in E_i`, are linearly dependent in `F^2`: same direction
in `P^1`, or one is zero. The `E_i` are `q+1` distinct pairs.
Parametrise `p_x=[U1(x):U2(x)]` where `U1,U2` are a basis of
`W={U: deg U<=3, U vanishes on ell}` (dimension 2; `h_x` is, up to
scale and basis change, `(1,x,x^2,x^3)`). Let
`Z={x: p_x=0}` = common roots of `U1,U2` in the domain; `|Z|<=2`
(3 common roots would force `U1,U2` proportional).
- `|Z|=0`: each direction class is contained in the roots of
  `U1-tU2`, a nonzero polynomial of degree `<=3`, so class size
  `<=3`; monochromatic pairs `<= sum C(n_c,2) <= sum n_c = n <= q`,
  but `q+1` pairs are needed — contradiction.
- `|Z|=1`: factor out `(X-x0)`; remaining quadratics give class
  size `<=2` outside `Z`, monochromatic pairs `<=(n-1)/2`. Pairs
  involving `x0`: at most one, for if `E_i={x0,y}`, `y notin Z`,
  then `err_i=a*delta_{x0}+b*delta_y` with `sigma_i in ell` forces
  `b=0` (mod `ell`), so `sigma_i` is the fixed projective point
  `[h_{x0}]` of `ell`, attained by exactly one `i`. Total
  `<=(n+1)/2 < q+1` (`n=d+5>=6`, `q>=n`) — contradiction.
- `|Z|=2`: factor out the quadratic vanishing on `Z`; remaining
  linears give class size `<=1` outside `Z`, no monochromatic
  pairs. Pairs involving `Z`: `E_i=Z` at most once (distinct
  pairs), plus at most one `{x,y}`, `y notin Z`, per `x in Z` by
  the same fixed-direction argument: total `<=3<q+1` —
  contradiction.

## Remaining gap (exact)

Still open: **`e>=3` and `2e<m<3e`**, subject to the counting
inequality `N*(m-3e+e^2/n) <= m-2e` (so in practice
`m <= 3e - e^2/n` up to the stated slack; smallest cells
`e=3,m=7,8`; `e=4,m=9,10,11`; ...). There the quotient
`F^{m-1}/ell` has dimension `m-3>=4`, dependent `e`-sets of the
projected rational curve are plentiful a priori (one determinant
condition), and neither unique decoding, pair counting, nor the
`e=2` fibre argument closes it. A proof presumably needs a
polynomial-method / correlated-agreement argument at agreement
`A>(n+d)/2` using all `q+1` values of `lambda` and the marked
(leading-coefficient) condition, or an induction reducing to
`e=2` that we did not find. Brute force (above and brute-strip)
finds no counterexample, and the value is attained by `f=g=X^d`,
but **the dichotomy is not yet proved in this region**.

## Recommendation

Paper-first, do not start Lean yet: (1) proof of the remaining
`e>=3, 2e<m<3e` step, or a counterexample there (which would
change the value); (2) authenticated credited+open+closed
all-author census at gate time incl. PR titles with exact formula
words and body check of #3970/#4576 (census-strip: PARTIAL, no
STOP claimant); overlap = STOP. Root must state the full
dichotomy in one statement, `1<=d` explicit, cite #3361 (open
cell + `1/q` upper bound), #3284, bridge/columns, #3970.
Fallback if the gap step fails: exact `1/q` for `m<=2e`, exact
`(q^2-q+1)/q^3` for `m>=3e` or `e<=2`, open in between — weaker,
likely thin, probably STOP as a root. Thin risk remains medium:
reduction, witnesses, counting and `e=2` fibre argument are
elementary; novelty rests on closing the named #3361 cell with
the exact threshold, and on how hard the remaining step is.
