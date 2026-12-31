# Brute strip: t=1, d<A<=n<d+s, s>=2 (equalDegree open cell)

Support work for Muse 1. No Lean written, nothing pushed/installed, no
fetched code run (credited strip record read as text only).
Files: `check.py` (own Python/numpy), `output.txt` (full run, all passed).

## Verdict: exact dichotomy, threshold 2A = n+d

This is the cell explicitly left open in the limitations of credited
`t5-equal-degree-mca-error-strip-exact` (#3361): *"It does not determine
... t = 1 with d < A <= n < d + s when s >= 2"*, with credited upper bound
`1/q` there (for `1<=d`, `1<=s`, `n<d+s`).

Write `m = n-d >= 1`, `e = n-A` (so `0 <= e < m`), `s > m`. For `d >= 1`
the brute force, reduction and constructions below give, in every tested
cell with no exception:

```
max exceptional count = q^2        if m <= 2e   (equivalently 2A <= n+d)
                      = q^2-q+1    if m >  2e   (equivalently 2A >  n+d)
error = 1/q                        if 2A <= n+d
      = (q^2-q+1)/q^3              if 2A >  n+d
      = 1/q - 1/q^2 + 1/q^3        (second case)
```

In particular the value is **independent of s** (as long as `s>m`, i.e.
inside the strip) and independent of `d` except through `m,e` and the
domain class; no tested domain class changed the maximum. Examples:
`A=n` (`e=0`, `m>=1`): always `(q^2-q+1)/q^3 < 1/q`.
`A=d+1` (`e=m-1`): `1/q` for `m>=2`, `(q^2-q+1)/q^3` for `m=1`.
Boundary `m=2e` (e.g. `m=4,e=2`): `1/q` exactly, attaining the credited
upper bound. Just past it `m=2e+1` (e.g. `m=5,e=2`; `m=3,e=1`):
`(q^2-q+1)/q^3`, strictly below `1/q`.

**`d>=1` is load-bearing.** For `d=0` (also formally `d<A<=n<d+s`) the
credited `1/q` upper bound does not apply (it needs `1<=d`), and indeed
`f=0, g=1, A>=2` gives exceptional count `q^2+(q-1)^2 > q^2`
(error `>1/q`), verified in `check.py`. Any root must state `1<=d`
(or treat `d=0` separately; not done here).

## Reduction (exact; this is the main simplification)

For `d>=1`, `s>m`: a challenge is exceptional **iff `beta=0` and
`w = g+alpha*(f+theta*g)` agrees on `>=A` points with some polynomial
`P` of degree exactly `d`** ("marked-close").

Proof sketch. Witnesses: `F0,G0` deg `<d`, `H=F0+theta*G0`,
`P=G0+(alpha+beta*X)H`, loss `<=s` iff `G0=g` and `H=f+theta*g` on some
set `S`, `|S|>=n-s` (take `|S|=max(n-s,0)`; note `n-s<d<A`).
- `beta!=0`: given candidate `P` agreeing with `y` on `>=A` points, pick
  `S` inside the agreement set, `|S|=max(n-s,0)<=d-1`. Need `H` deg `<d`
  with leading coefficient `H_{d-1}=p_d/beta` (forced by the `X^d`
  coefficient of the identity) and `H=f+theta*g` on `S`: `|S|+1<=d`
  conditions, independent (a deg-`<d` polynomial vanishing on `S` with
  zero leading coefficient is `0` when `|S|=d-1`, and the functionals are
  independent in general). Then `G0=P-(alpha+beta*X)H` automatically
  equals `g` on `S`. So every candidate is explained: not exceptional.
  (If `s>=n`, `S` empty, same argument: any witness has loss `<=n<=s`.)
- `beta=0`: identity `P=G0+alpha*H` with `G0,H` deg `<d` forces
  `deg P<d` for any witness. So a candidate of degree exactly `d` is
  unexplained. A candidate of degree `<d` is explained: pick `S` inside
  its agreement set as above, interpolate `H=f+theta*g` on `S`
  (`|S|<d`), set `G0=P-alpha*H`, which equals `g` on `S`.

Counting `beta=0` challenges: `alpha=0` gives `w=g` for all `q` values of
`theta`. For `alpha!=0`, `w=alpha*(f+lambda*g)` with
`lambda=theta+1/alpha` running over all of `F`, and marked-closeness is
scale-invariant. Hence with `I(g)=[g marked-close]` and
`N1=#{lambda: f+lambda*g marked-close}`,

```
exceptional count = q*I(g) + (q-1)*N1  <= q^2,
```

recovering the credited `1/q` upper bound. Exceeding `q^2-q+1` is
possible only as `I(g)=1, N1=q` (count `q^2`): if `I(g)=0` the count is
`<=q(q-1)=q^2-q`. So the whole question is: **can `g` and every
`f+lambda*g` simultaneously be marked-close?** Answer: yes iff `m<=2e`
(brute + construction below; upper proof obligation discussed below).

Shifting `f,g` by degree-`<d` polynomials preserves marked-closeness, so
only the top-`m` interpolant coefficients `(a,b)` matter; the count is
invariant under `g`-scaling, `f->f+c*g`, `f`-scaling (orbit reps in
`check.py`, validated against all `(a,b)` in one cell) and under affine
domain maps.

## Attainment (both regimes, explicit)

- **All cells:** `f=g=X^d` gives `I(g)=1`, `N1=q-1` (`f+lambda*g=
  (1+lambda)X^d`; at `lambda=-1` the zero word agrees with no degree-`d`
  polynomial on `A>d` points). Count `q^2-q+1`. So the second value is
  attained everywhere, and is a lower bound in the first regime.
- **`m<=2e`:** count `q^2` attained. Construction: let
  `R=prod_{i in I}(X-x_i)` for a `d`-subset `I` of the domain (so
  `deg R=d`), choose agreement sets `T,Tg` of size `A` with
  `|T cap Tg|=max(0,2A-n)<=d` and `T cap Tg subset I` (possible iff
  `2A-n<=d`, i.e. `m<=2e`). Set `f=X^d` everywhere; `g=0` on `T`,
  `g=R` on `Tg\T`, `g=0` elsewhere. Then `g` agrees with `R` on `Tg`
  (`I(g)=1`), and `f+lambda*g` agrees with `X^d` on `T` for every
  `lambda` (`N1=q`). Verified in `check.py` on random domains incl.
  `q=11,13`, GF9 (420 witness/construction verifications total).

## Upper bound in the `m>2e` regime: what is proved / open

Need: `I(g)=1` and `N1=q` impossible when `m>2e`. Brute force says
impossible in all tested cells (below), including the critical
`m=2e+1` cells (`m=3,e=1`; `m=5,e=2` at `q=7`). Proof status:

- **Unique decoding:** deg-`<=d` codewords have distance `m>2e`, so each
  marked-close word has a *unique* codeword within `e` errors; write
  `P_lambda` for `f+lambda*g`, `Pg'` for `g`, `Pf=P_0`.
- **`m>3e`: proved.** `R_lambda=P_lambda-(Pf+lambda*Pg')` is a codeword
  vanishing on `T_lambda \ (E_f cup E_g)`, at least `n-3e>d` points
  (`T_lambda` agreement set size `A`, `E_f,E_g` error supports of
  `f,g` vs `Pf,Pg'`, size `<=e` each), so `R_lambda=0`,
  `P_lambda=Pf+lambda*Pg'`, and its degree-`d` coefficient
  `p_d(Pf)+lambda*p_d(Pg')` with `p_d(Pg')!=0` vanishes for some
  `lambda` — contradiction with marked.
- **Agreement sets are distinct (all `m>2e`):** if `T_lambda=T_mu=T`
  for `lambda!=mu`, then `g` agrees with `Q=(P_lambda-P_mu)/(lambda-mu)`
  on `T` and with `Pg'` on `Tg`, `|T cap Tg|>=n-2e>d`, so `Q=Pg'`;
  uniqueness then gives `P_nu=P_lambda+(nu-lambda)Pg'` for all `nu`,
  coefficient vanishing somewhere — contradiction. Similarly
  `Tg!=T_lambda` for all `lambda`. So the `q+1` agreement sets
  `T_lambda, Tg` are pairwise distinct `A`-subsets; in particular
  `q+1<=C(n,e)` is necessary. This alone does not close
  `2e<m<=3e` (e.g. `m=5,e=2,n>=6`: `C(n,2)>=15>q` possible).
- **Gap `2e<m<=3e`:** no elementary proof found here; this is the real
  proof obligation for a Lean root. Equivalent forms: a line
  `{f+lambda*g}` plus its point at infinity `g` all lying within `e`
  errors of marked codewords, with `e<m/2`; in syndrome space
  `F^{m-1}`, a line `{u+lambda*v}` plus `v` covered by `e`-column spans
  of the Reed–Solomon parity-check (rational normal curve) columns, no
  such span containing two line points. A polynomial-method /
  Hankel-rank / finite-geometry argument is presumably needed; if that
  step turns out routine, thin risk rises (below), if it needs a real
  argument, that is the new step. **Do not start Lean until Muse 1 /
  Claude has a proof of this step on paper** — brute force is not a proof
  and the value in this regime is exactly where the content is.

## Brute coverage (`check.py` / `output.txt`, all passed)

- Direct-definition validation of the reduction: 67,536 challenge trials
  (`q=3,5`, `d=1,2`, `m=1,2,3`, all `e<m`, `s=m+1,m+3,n+2` — confirming
  `s`-independence), 0 mismatches; 672 full exceptional counts match
  `q*I(g)+(q-1)*N1`.
- Canonical orbit reps vs all `(a,b)`: max equal at `q=5,d=2,m=3,e=1`.
- Exhaustive maximum over orbit reps and all affine domain classes:
  78 cells — `F3,F5` (`d=1,2,3`, all `m` with `n<=q`, all `e<m`),
  `F7` (`d=1,2,3`, `m<=4`, all `e`; plus critical `m=5,e=2` at
  `d=1,2` and `m=5,e=3`), GF4/GF8/GF9 selected cells incl. `d=4`,
  and `F11` interval-domain spot cells (`m=4,e=1,2`; `d=5,m=3,e=1`;
  `d=7,m=4,e=1`, `n=11`). 32 cells max `q^2`, 46 cells max `q^2-q+1`,
  **all matching the formula, no exception**. Argmax in `m>2e` cells
  always has `I=True, N1=q-1`; in `m<=2e` cells `I=True, N1=q`.
- Constructions verified as above (420 checks, random domains,
  `q=5,7,11,13`, GF9); `d=0` counterexample verified.
- Not covered exhaustively: `q>=11` with `m>=5` in the gap regime
  `2e<m<=3e` (orbit reps too many); formula there rests on the
  construction (lower bound) + pattern + `q=7,m=5,e=2` exhaustive.
  Heuristic search (not in `check.py`, run separately): 60,000 structured
  samples per cell (marked codeword + `<=e` errors, plus pure random)
  at `q=11,13` gap cells `(d,m,e)=(1,5,2),(2,5,2),(1,7,3),(6,5,2),
  (6,7,3)` and `(3,4,1),(1,4,1)`: best count exactly `q^2-q+1` in
  every cell, no `I=1,N1=q` sample. Absence is not proof.

## Overlap / thin assessment

- **Overlap:** this is the named open cell of credited #3361, so by
  construction disjoint from the strip record's exact values
  (`n<d` exact `1/q`; `n<d+s` exact for `A<=d` or `t>=2`; `s=0` cliff;
  `n=d+1,s=1` boundary — note `n=d+1` is `m=1,e=0`, value here
  `(q^2-q+1)/q^3` at `s>=2`, vs credited boundary value at `s=1`:
  different `s`, no conflict). It is also disjoint from #3284
  high-agreement regime (`s+d<n` fails here since `s>m=n-d`) and from
  the bridge+columns equal-degree values (those are `s=1`; here
  `s>=m+1>=2`). Cite #3361 as prior art (upper bound `1/q` + open
  cell), #3284, bridge/columns as neighbours. Live credited+open+closed
  census (all authors) still required before any gate/submission;
  overlap = STOP. This report is numerics + reduction, not clearance.
- **Thin risk: medium.** The `beta=0` reduction and both constructions
  are elementary; if the `2e<m<=3e` upper step also collapses to a
  routine unique-decoding argument, the root is a clean exact
  dichotomy closing a named limitation — still exact value + threshold
  + witnesses in one root, but proof-short. If the gap step needs
  finite geometry / polynomial method, novelty is stronger but Lean
  cost rises. Either way the root should state the full dichotomy
  (`2A<=n+d` vs `2A>n+d`, all `d>=1`, `d<A<=n<d+s`) in one statement,
  not split by regime, and must exclude or separately handle `d=0`.
- **Recommendation:** paper-first: Muse 1 to attempt the
  `2e<m<=3e` upper proof (syndrome-line form above) and run the live
  census; only then gate Lean (spike first, compile-0, narrow imports).
  If the gap proof fails / a counterexample appears at larger `q`,
  the fallback exact statement is: `1/q` for `2A<=n+d` (construction +
  credited upper bound) and `(q^2-q+1)/q^3` for `m>3e`, with
  `2e<m<=3e` left open — weaker, likely thin, probably STOP as a root.
