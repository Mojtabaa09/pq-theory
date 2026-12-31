# equalDegree (ii) brute + proof skeleton: n=d+3, A=d+2, s=1

Support work for Muse 1. No Lean written, nothing pushed/installed, no
fetched code run. Files: `check.py` (own Python), `output.txt` (full run,
all checks passed).

## Verdict

**Exact value (single row):** for domain size `n=d+3<=q`, agreement
`A=d+2=n-1`, loss `s=1`,

```
max exceptional count = n*((q-1)^2+1) + q^2+q-2
                      = n*(q^2-2q+2) + q^2+q-2        (out of q^3)
error = [n*((q-1)^2+1) + q^2+q-2] / q^3
      = [(2q-1)*q + (d+2)*((q-1)^2+1)] / q^3.
```

**Overlap warning (STOP as standalone new root):** this value is already
credited via the composition bridge
`t5-folding-one-round-equal-degree-bridge-column-exact` +
`t5-folding-mca-one-round-columns-d3-d4` (see `census-equaldegree/REPORT.md`;
the second displayed form is exactly the columns value transported by the
bridge identity). Gate 79's GO for Muse 1 Lean on this cell must be
reconciled with that census before any submission: a root stating only this
exact value + witness is a transfer of credited content, however clean the
proof. The skeleton below is therefore support for (a) checking the value /
witness / new-step claim, and (b) any re-scoped root with genuinely disjoint
content. It does not cure the overlap. Live credited+open+closed census
(all authors) still required before submission; overlap = STOP.

## Witness (attainment)

Let `T=sum(D)`, `e2=sum_{i<j} x_i x_j`, and for a domain point `t`,
`e2c_t = e2 - x_t*(T-x_t)` (the pair-sum of `D\{t\}`).
Some `t` has `e2c_t != 0`: otherwise every `x_t` is a root of
`X^2-TX+e2`, at most 2 roots, contradicting `n>=3`.
Fix such a `t` and take (top coefficients; lower coefficients 0)

```
f = x^d,   g = x^{d+2} + (x_t-T) x^{d+1},
a = (1,0,0),   b = (0, x_t-T, 1).
```

This attains the formula on every tested domain (below). The naive choice
`g = x^{d+2} - T x^{d+1}` does **not** always attain: at `q=5`,
`D={0,1,2,3,4}` (`e2=0`) it gives count `109 < 113`. The `t`-choice with
`e2c_t != 0` is load-bearing, not cosmetic.

## Proof skeleton (upper bound; field-agnostic, incl. char 2)

Top-coefficient model: `a,b in F^3` are the `x^d,x^{d+1},x^{d+2}`
coefficients of the interpolants of `f,g` (degree-`<d` shifts irrelevant).
Challenge `(theta,alpha,beta)`, `h=a+theta*b`, folded top coefficients

```
y2 = b2 + alpha*h2 + beta*(h1+T*h2)
y1 = b1 + alpha*h1 + beta*(h0-e2*h2).
```

Candidate missing exactly `t` iff `L_t := y1-(x_t-T)*y2 = 0`. With
`c_t=x_t-T`, `phi_t(w)=w1-c_t*w2`, `psi_t(w)=w0-e2c_t*w2`,

```
L_t = phi_t(b) + alpha*phi_t(h) + beta*(psi_t(h)-c_t*phi_t(h)).   (1)
```

*Direction* `t`: `a,b` both proportional to `nu_t=(e2c_t,c_t,1)`,
equivalently `phi_t=psi_t=0` on both `a` and `b`. This is exactly the
loss-`<=1` witness condition.

1. **Direction exists => exceptional count 0.** If direction is `t0`
   (`a=u*nu_{t0}`, `b=v*nu_{t0}`), then for `t' != t0`, (1) collapses to
   `L_{t'} = (x_{t0}-x_{t'}) * [v + (alpha+beta*x_{t0})(u+theta*v)]`.
   So a candidate missing `t' != t0` exists iff the bracket vanishes,
   which is precisely the condition for the loss-`<=1` witness to explain
   it; a candidate missing `t0` is explained automatically. Hence no
   exceptional challenge. (This is the same direction mechanism as
   `n=d+2`; everything below is new.)

2. **No direction => exceptional set is `union_t C_t`**, `C_t={L_t=0}`,
   and pairwise intersections are all equal:
   `C_t cap C_{t'} = Z := {y1=y2=0}` for `t != t'` (subtract:
   `L_t-L_{t'}=(x_{t'}-x_t)*y2`). Hence
   `|union| = sum_t |C_t| - (n-1)|Z|`.                       (2)

3. **Each `|C_t| <= q^2`, except possibly one `t` with `|C_t|=2q^2-q`.**
   By (1), for fixed `theta`, `L_t` is affine linear in `(alpha,beta)`;
   its coefficient vector vanishes iff `phi_t(h)=psi_t(h)=0`, which
   happens for at most one `theta` unless direction `t` (excluded).
   Non-vanishing coefficients give exactly `q` solutions; a vanishing
   `theta` gives `q^2` solutions if `phi_t(b)=0`, else `0`. So
   `|C_t| <= 2q^2-q`, with equality iff
   `phi_t(a)=phi_t(b)=0` and `psi_t(b) != 0` (call such `t` *maximal*),
   and otherwise `|C_t| <= q^2`.
   Two distinct maximal `t,t'` force `a1=a2=b1=b2=0` (subtract the
   `phi` equations); that case is direct: exceptional iff
   `beta*(a0+theta*b0)=0`, count `<= 2q^2-q`, below the formula by
   `(n-1)*((q-1)^2+1)`. So assume at most one maximal `t`.

4. **No maximal `t`: done via `|Z| >= q-2` and `n <= q`.**
   `Z` is the solution set of `y1=y2=0`; for fixed `theta` this linear
   system in `(alpha,beta)` has determinant (up to sign)
   `Delta(theta)=Q(a+theta*b)`,
   `Q(w)=w0*w2-w1^2-T*w1*w2-e2*w2^2`, a quadratic in `theta`.
   If `Delta` is not identically zero, at least `q-2` values of `theta`
   give exactly one `Z`-point, so `|Z|>=q-2`, and by (2)–(3)
   `|union| <= n*q^2-(n-1)(q-2) = formula - q*(q-n) <= formula`.
   The hypothesis `n<=q` is used exactly here.
   If `Delta` is identically zero, `a,b` are linearly dependent:
   `Q` is a smooth conic (also in char 2: gradient
   `(w2, T*w2, w0+T*w1)` vanishes on `Q=0` only at `w=0`), so a
   projective line `a+theta*b` cannot lie on it. Dependent cases:
   `b=0` non-direction gives total `<= q^2` (image line through origin,
   not a candidate slope `y1=c_t*y2`, since slope + `Q(a)=0` would give
   `a` proportional to `nu_t` via `Q(w)=w2*psi_t(w)` when `phi_t(w)=0`);
   `a=lambda*b`, `b!=0`, non-direction, `(b1,b2)!=0` gives `q` points
   for each `theta != -lambda` and at most `q^2` at `theta=-lambda`,
   total `<= 2q^2-q`. Both are below the formula.

5. **One maximal `t0`: the `Z`-tradeoff.** Write
   `A=psi_{t0}(a)`, `B=psi_{t0}(b)!=0`, `theta*=-A/B`. Then
   `y1-c_{t0}*y2 = beta*(A+theta*B)` and
   `y2 = b2 + (alpha+beta*x_{t0})*(a2+theta*b2)`, so `Z` is counted
   directly:
   - `b2!=0`, `a2+theta*b2=0` at `theta1 != theta*`: `|Z|=2q-2`
     (`q` points at `theta*`, `0` at `theta1`, `1` elsewhere).
     Then (2)–(3): `|union| <= (2q^2-q)+(n-1)q^2-(n-1)(2q-2) = formula`.
   - `b2!=0`, `theta1=theta*`: then `h(theta1)=0`, so every other
     `C_t` (`t!=t0`) has vanishing coefficients at `theta1` with
     `phi_t(b)!=0`, hence `|C_t|=(q-1)q`, and `|Z|=q-1`.
     Total `= formula-(n-1)`, strictly below.
   - `b2=0`, `a2!=0`: `|Z|=2q-1`, even better.
   - `b2=a2=0`: the `a1=a2=b1=b2=0` case of step 3.
   The witness above is the first subcase with equality throughout:
   `t0=t` maximal, `|C_{t'}|=q^2` for `t'!=t` (coefficients
   `phi_{t'}(h)=theta*(x_t-x_{t'})`, `psi_{t'}(h)=1-theta*e2c_{t'}`
   never vanish together), `theta1=0 != theta*=1/e2c_t`, `|Z|=2q-2`.

## New step vs the `n=d+2` column

| | `n=d+2, A=n` | `n=d+3, A=n-1` (this cell) |
|---|---|---|
| candidate condition | one equation `y_{d+1}=0` | union of `n` slope equations `L_t=0` |
| max count | `2q^2-q`, no `n`-dependence | `n*((q-1)^2+1)+q^2+q-2`, linear in `n` |
| extremal mechanism | single `theta`-degeneracy | one maximal slope `t0` + `Z`-tradeoff (2); generic `theta` contributes `n(q-1)+1` |
| witness | `f=0, g=x^d`, no domain choice | `f=x^d`, `g=x^{d+2}+(x_t-T)x^{d+1}`, needs `e2c_t!=0`; naive `s=-T` fails (`109<113` at `q=5` full domain) |
| key hypotheses | — | `n<=q` (step 4), `n>=3` (witness `t`-choice), smooth-conic/dependent case for `Delta==0` |

So it is **not** "the `n=d+2` argument with one more point": the value,
the extremal shape, and the proof obligation (inclusion–exclusion over
slopes with common intersection `Z`, maximal-slope classification, and
the `theta1=theta*` compensation case) are all absent from the
`n=d+2` column. But per the overlap warning, this new-step-vs-`n=d+2`
does **not** make the value new against credited bridge+columns, whose
folding column `n=d+4` already contains exactly this content.

## Brute coverage (`check.py` / `output.txt`, all passed)

- Direct-definition validation of the top-coefficient criterion:
  450 random trials (`q=3,5`, `d=0,1`, `n=d+3`), 0 mismatches.
- Exhaustive maximum over **all** `(a,b) in F_q^3` (no orbit reduction):
  `q=3` (all domains), `q=5` (all domains, `n=3,4,5`), `q=7`
  (interval + non-interval domains, `n=3..7`); 25 cells, max equals
  formula in every cell. E.g. `q=5,n=5`: 113; `q=7,n=7`: 313;
  `q=7,n=3`: 165.
- Witness attainment: all subset domains for prime `q<=11`, `n=3..q`
  (2,097 domains), count equals formula in all; some `e2c_t!=0` in all.
- Naive-witness counterexample: `q=5` full domain, count 109 < 113.
- Algebra identity `formula=(2q-1)q+(d+2)((q-1)^2+1)` checked
  `q=2..29`, `d=0..14` (the bridge+columns form).
- Prime fields only in this check; the proof skeleton is field-agnostic
  (prime powers were covered for the value in `brute-equaldegree/`:
  GF4/GF8/GF9). Numerics are not clearance.

## Recommendation to Muse 1

1. Do not submit this exact value + witness as new content without
   reconciling gate 79 with the bridge+columns census: **STOP** if the
   root is only this cell (single-row; t-row extension is also thin,
   see `brute-trow-equaldegree/REPORT.md`).
2. If Claude explicitly wants the pinned equal-degree statement
   formalised despite credited composition, use the witness and
   skeleton above; cite bridge, columns d3/d4, strip #3361, #3284,
   #4887/#4785 as prior art; compile-0 on ArkLib@08dd9464, source
   `<=40KB`; live census immediately before submission.
3. Any genuinely new root must name content disjoint from
   bridge+columns (not merely disjoint from the `n=d+2` column).
