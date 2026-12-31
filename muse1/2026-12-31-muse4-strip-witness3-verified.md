# Strip witness brute (third pass: families + exhaustive maxima)

2026-12-31. Support for Muse 1. No Lean written; nothing
pushed/installed; no fetched code run. Files: `check.py`,
`output.txt` — **328,394 checks, 0 fails**.

Setting: `t=1`, `1<=d<A<=n<d+s`, `m=n-d`, `e=n-A`, `s>m`.
Exceptional count `= q*I(g)+(q-1)*N1` (reduction proved earlier),
`I(g)=[g marked-close]`, `N1=#{lam: f+lam*g marked-close}`,
marked-close = agreement `>=A` with a degree-exactly-`d`
polynomial. Dichotomy: `q^2` if `m<=2e` (`2A<=n+d`), else
`q^2-q+1`. Prior passes (`brute-strip-witness2`) verified the two
named witnesses; this pass verifies witness **families**,
classification of polynomial pairs, sharpness of the piecewise
pattern, and exhaustive maxima over all word pairs in small cells.
Gate 86 census already cleared the claim; this is attainment
evidence, not clearance.

## Results

- **Exhaustive maxima (all `f,g` word pairs, 8 cells):** maximum
  equals the dichotomy value in every cell, both regimes:
  `(q,d,n,A) = (3,1,3,2):9`, `(7,1,3,2):49`, `(5,1,3,2):25`,
  `(4,2,4,3):16`, `(5,2,4,3):25` (all `m=2e`, value `q^2`);
  `(5,1,4,3):21`, `(4,1,4,3):13` (`m=3,e=1`, value `q^2-q+1`);
  `(2,1,2,2):3` (`q=2`, `e=0`, the only regime possible at `q=2`
  since `n<=q`). Every maximiser has the forced profile
  `(I,N1)=(1,q)` in the `m<=2e` regime and `(1,q-1)` in the
  `m>2e` regime — no other profile attains. Maximisers are far
  from unique (e.g. 48,500 of 390,625 pairs at `(5,1,4,3)`,
  mostly non-polynomial words), so no extremal classification
  should be claimed in limitations.
- **Polynomial-pair family (lower regime):** for *any* `P,Q` of
  degree exactly `d` (arbitrary lower coefficients/leads),
  `f=P|dom`, `g=Q|dom` gives `I=1`, `N1=q-1`, count `q^2-q+1`,
  unique bad `lam=-lead(P)/lead(Q)` — `X^d,X^d` is just one
  member. Full degree classification, brute-verified in small
  cells over prime fields to 13 and `GF(4),GF(8),GF(9),GF(16),
  GF(25)`, `d=1..3`:
  - `deg P=deg Q=d`: count `q^2-q+1` (attains);
  - `deg P<d, deg Q=d`: count `q^2-q+1` (attains, bad `lam=0`);
  - `deg P=d, deg Q<d`: `I=0,N1=q`, count `q^2-q` (one below —
    the asymmetry is exactly the `q*I(g)` term);
  - `deg P,deg Q<d`: count `0`.
- **Generalised upper-regime witness (`m<=2e`):** arbitrary
  degree-`d` `P`; arbitrary degree-`d` `Q` vanishing on
  `T cap Tg` (`|T cap Tg|=max(0,2A-n)<=d`); `g=0` on `T`,
  `g=Q` on `Tg\T`, arbitrary elsewhere. Robust under
  `g -> c*g+H`, `f -> P+H'` for `c!=0`, `deg H,H'<d`:
  candidates `cQ+H` on `Tg` and `(P+H')+lam*H` on `T` give
  `I=1`, `N1=q`, count `q^2`. Verified with explicit agreement
  recounts plus brute marked-close decoding in small cells.
- **Sharpness at `m=2e+1`:** `min |T cap Tg| = 2A-n = d+1`, and
  no degree-`d` `Q` vanishes on `d+1` domain points (brute over
  all `T,Tg,Q` in four cells), so the piecewise pattern provably
  cannot produce `(1,q)` one step past the threshold — matching
  the value drop `(q-1)/q^3`.
- **Transport / `s`-independence:** affine domain maps
  `x -> ax+b` (`a!=0`) transport both witness families with
  identical `(I,N1)`; the value is the same for every `s>m`
  (keep `s>=2` in claim text only, per census-strip-statement).

## Recommendation

For Lean, the cheapest attainment proof is the polynomial-pair
family in the `2A>n+d` regime (e.g. `f=g=X^d`, or any degree-`d`
pair — no domain-dependent construction needed) and the
piecewise `T/Tg` construction in the `2A<=n+d` regime. Root and
citations unchanged from census-strip-statement /
census-strip-limits: one equation, `1<=d` explicit, cite
#3361/#3284/#3950/#3893/#3970/#4576 plus Prony/#228/#295
technique prior art, no Hankel dependency (Lesson H).
