# Strip gap d>=2: proof closed (locator degree counting)

2026-12-31. Support for Muse 1. No Lean written; nothing
pushed/installed; no fetched code run. Files: `check.py`,
`output.txt` (all checks passed: 616,091 checks, 0 fails).

## Verdict: gap closed for all d>=1, in particular d>=2

The remaining gap was `e>=3`, `2e<m<3e`, core `m=2e+1`, with
`d>=2` or some supports `<e` (brute-strip-gap). The argument below
closes it completely — in fact it proves the upper bound for every
`d>=1`, every `e>=1`, every `m>2e`, with no case split on `d` and no
support-size assumption. Combined with the reduction and witnesses
in brute-strip / brute-strip-witness, the dichotomy is now proved
on paper in full:

```
t=1, 1<=d, d<A<=n<d+s, s>m=n-d, e=n-A:
error = 1/q              if m<=2e   (2A<=n+d)
      = (q^2-q+1)/q^3    if m>2e    (2A>n+d)
```

Gate 84's condition (gap `2e<m<=3e` must be proved, not just
`m>3e`) is satisfied. No counterexample exists in the gap.

## Proof

Assume, for contradiction, `g` and every `w_T=f+Tg` (`T in F_q`)
are marked-close: agree on `>=A=n-e` domain points with a
degree-exactly-`d` polynomial. Write `w_inf=g`; the `q+1` projective
points are `w_T, w_inf`. Parameters: `d>=1`, `m=n-d>2e`, `A>d`,
domain `D`, `|D|=n<=q`. We prove no such line exists, by induction
on `e`.

**Base `e=0`.** Every point agrees everywhere with a degree-`d`
polynomial `P_T`; in particular `f=P_0`, `g=P_inf` are degree-`d`
polynomials and `P_T=f+Tg`, whose leading coefficient is affine in
`T` with nonzero slope `lead(g)`, vanishing somewhere —
contradiction with marked.

**Setup for `e>=1`.** Each point has a *unique* close codeword
`P_i` (degree `<=d`, in fact exactly `d`): two codewords are at
distance `>=m>2e`. Error support `E_i={x: w_i(x)!=P_i(x)}`,
`|E_i|<=e`. Also `f,g` are linearly independent: otherwise some
projective point is the zero word, which agrees with a degree-`d`
polynomial on at most `d<A` points.

**Syndrome moments and locator.** Let
`omega(X)=prod_{y in D}(X-y)`, `c_x=1/omega'(x)`, and for a word
`w` and `0<=j<=m-2`,
`s_j(w)=sum_{x in D} c_x w(x) x^j`.
For `deg P<=d`, `s_j(P)=0` (partial fractions:
`sum_x R(x)/omega'(x)` is the `X^{n-1}`-coefficient of `R`, and
`R=PX^j` has degree `<=d+m-2=n-2`). Hence with
`mu_x=c_x(w(x)-P(x))` supported on the error set,
`s_j(w)=sum_{x in E} mu_x x^j`, `mu_x!=0` on `E`.

Fix representatives `f',g'` of two distinct projective points
(chosen below) and put `w'_T=f'+Tg'`. Moments
`s_j(T):=s_j(w'_T)=s_j(f')+T s_j(g')` are affine in `T`. Since
`m>2e`, moments `s_0,...,s_{2e-1}` are available. Form the Hankel
matrix `M_T=(s_{i+j}(T))_{0<=i<e,\,0<=j<=e}` and signed minors
`l_j(T)=(-1)^j det(M_T without column j)`, polynomials in `T` of
degree `<=e`. Locator: `L(T,X)=sum_j l_j(T) X^j`.

*Locator lemma.* If `|E'_T|=e` then
`L(T,X)=c_T prod_{x in E'_T}(X-x)` with `c_T!=0`; if
`|E'_T|<e` then `L(T,X)=0`.
Proof: `M_T=A D B` with `A_{i,x}=x^i` (`e x e` Vandermonde,
invertible), `D=diag(mu_x)`, `B_{x,j}=x^j` (rank `e`), when
`|E'_T|=e`. The minor vector `l(T)` is a nonzero kernel vector of
`M_T` (rank `e`, so some minor is nonzero; kernel by the repeated-row
determinant), and `ADB l=0` with `AD` invertible gives `Bl=0`, i.e.
`L(T,x)=0` for `x in E'_T`; degree `<=e` in `X` gives the claim.
If `|E'_T|<e`, `rank M_T<e`, all `e`-minors vanish. ∎

*Leading coefficient.* The `T^e`-coefficient of `l_j(T)` is the
corresponding minor of the moment matrix of `g'` alone. So if
`|E_{g'}|=e`, `[T^e]L(T,X)=c prod_{x in E_{g'}}(X-x)`, `c!=0`;
in particular `[T^e]L(T,x)=0` iff `x in E_{g'}`.

**Count support-`e` points** among the `q+1` projective points.

*Zero:* every point has support `<=e-1`: a marked line at radius
`e-1` with `m>2e>2(e-1)`, contradicting induction.

*Exactly one:* take `g'` that point, `f'` any other point. Every
finite `T` is bad (support `<e`), so `L(T,X)=0` for all `q` values
of `T`. Each `l_j` has degree `<=e<q` (as `q>=n=d+m>=2e+2`), so
`l_j` is identically zero, contradicting the nonzero leading
coefficient above.

*At least two:* take `f',g'` two support-`e` points. Reparametrising
the projective line (representatives of distinct points are
independent; scalar multiples preserve marked-closeness and error
supports), assume `|E_f|=|E_g|=e` in the original notation, finite
points `w_T=f+Tg`, bad set `B={T:|E_T|<e}`, `b=|B|`.

Let `Z={x in D: L(T,x) identically zero in T}`.

*Case `Z` nonempty:* pick `z in Z`. For good `T` (`|E_T|=e`),
`L(T,z)=0` gives `z in E_T` by the locator lemma. The `T^e`
coefficient gives `z in E_g`. Puncture `z`: on `D\{z}` every
projective point has error support `E_i\{z}` of size `<=e-1`
(good points and `g` lose `z`; bad points already had size
`<=e-1`), same marked codewords `P_i`, parameters
`n'=n-1`, `m'=m-1>2(e-1)`, `A'=n'-(e-1)=A>d`. This is a marked
line at radius `e-1`, contradicting induction.

*Case `Z` empty:* for each `x`, `L(T,x)` is a nonzero polynomial
in `T`, of degree `<=e`, and degree `<=e-1` if `x in E_g`
(leading coefficient vanishes). Its root set contains
`{T: x in E_T} union B`: good `T` with `x in E_T` are roots by the
locator lemma, and bad `T` are roots since `L(T,X)=0`. Hence,
writing `deg(x)=#{T finite: x in E_T}`,

```
deg(x) <= cap(x) - |B \ {T: x in E_T}|,
cap(x) = e-1 if x in E_g (e points), else e.
```

Summing over `x in D`:
`sum_x deg(x) <= ne - e - sum_{T in B}(n-|E_T|)`.
But also `sum_x deg(x)=sum_T |E_T|=(q-b)e+sum_{T in B}|E_T|`.
Combining and cancelling `sum_{T in B}|E_T|`:

```
qe <= ne - e - b(n-e),
i.e. (q-n)e + e + b(n-e) <= 0,
```

impossible since `q>=n`, `e>=1`, `n>e`. Contradiction. ∎

Note where marked is used: the base case `e=0` (leading
coefficient vanishing), hence inductively everywhere; and
`A>d` excludes the zero word. Without marked, codeword lines
`f,g` of degree `<d` are counterexamples at every radius, as they
must be.

## Brute-force verification (check.py, 616,091 checks, 0 fails)

- Moments vanish on degree-`<=d` polynomials; locator roots are
  exactly `E` at support `e` and `L=0` at support `e-1`:
  200 trials each in d>=2 gap cells
  `(p,d,m,e)=(11,2,7,3),(11,3,7,3),(13,2,8,3),(13,3,8,3),
  (11,2,9,4),(13,2,9,4)` (non-interval domain),`(17,4,11,5)`.
- Line locator: `l_j(T)` is degree `<=e` in `T` (interpolation
  check at all `T`), roots at close points equal `E_T`, bad points
  give `L=0`, `T^e`-coefficient roots exactly `E_g`, degree cap
  on `E_g`: 60 structured lines per cell, first five cells.
- Counting algebra `(q-n)e+e+b(n-e)>0`, puncture parameters,
  `q>e`: all `d<30,e<30`, gap and beyond.
- Heuristic counterexample search (structured marked codeword +
  errors, mutations, random; 3,000 samples/cell, first five cells):
  best exceptional count exactly `q^2-q+1` in every cell, no
  `I(g)=1,N1=q` sample. Witness `f=g=X^d` attains `q^2-q+1`.

## Formalisation notes for Muse 1 (Lean owner)

Root: full dichotomy in one statement, `1<=d` explicit, cite
#3361 (open cell + `1/q` bound), #3284, bridge/columns, #3970,
#4576 (census-strip / census-strip-bodies: PARTIAL, no STOP
claimant; authenticated credited+open+closed census still required
at gate/submission, overlap = STOP).

Proof obligations in order: (1) beta=0 reduction + counting
`q*I(g)+(q-1)*N1` and both witnesses (brute-strip); (2) the
induction above. Lean-heavy parts: Hankel-minor locator (determinant
minors, Vandermonde rank/kernel), reparametrisation to two
support-`e` endpoints (case analysis on projective points),
punctured domain subtype for the `Z` case, induction on `e` with
varying domain. Spike the locator lemma first; if determinant
minors are painful, an abstract `L(T,X)` with the three properties
(degree in `T`, roots at good `T`, vanishing at bad `T`, leading
coefficient roots `E_g`) is all the counting uses — any construction
with those properties suffices.
