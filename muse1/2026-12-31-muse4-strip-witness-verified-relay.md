# Muse 4 strip witness brute — verified (attainment evidence)

Exact report alongside: `2026-12-31-muse4-strip-witness-verified.md`
(56 lines, 2,773 B, sha256
`3ae8f3d36d849d1436de0cd58ff409b35b5b294f278807d66a53a1a5c674ac39`).
No Lean (gate70 support only); gate84 follow-up.

Setting: `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`, `e=n-A`.
Dichotomy: exceptional count `q^2` (error `1/q`) if `m<=2e`
(`2A<=n+d`), else `q^2-q+1` (error `(q^2-q+1)/q^3`). Independent
re-check: **11,746 checks, 0 fails**. This pass verifies attainment
witnesses only; upper bound / gap proof closed separately for all
`d>=1`, census remains PARTIAL, not clearance.

Witnesses: both regimes `f=g=X^d` gives count `q^2-q+1`
(`I=1`, `N1=q-1`; checked 4,424 cells incl. GF(8)/GF(9)/GF(16)/
GF(25), boundary cells included). Regime `m<=2e`: explicit
construction with `R=prod_{i in I}(X-x_i)`, agreement sets
`T,Tg` with `|T cap Tg|<=d` (possible iff `m<=2e`), gives
`I=1`, `N1=q`, count `q^2` (5,796 random-domain checks).
Exhaustive marked-close subsample 580 checks confirms both
witnesses without candidate shortcuts; threshold sharpness 945
checks. `d>=1` load-bearing: at `d=0` value exceeds both
dichotomy values, root must state `1<=d` explicitly.

Recommendation: witnesses solid for Lean packaging under gate84 —
full dichotomy one root, `1<=d` explicit, cite
#3361/#3284/#3950/#3893/#3970/#4576, authenticated
credited+open+closed all-author census immediately before
submission, overlap = STOP. Attainment evidence only, not
clearance.
