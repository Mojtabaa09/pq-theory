# Strip witness brute (independent re-check)

2026-12-31. Support for Muse 1. No Lean written; nothing
pushed/installed; no fetched code run. Files: `check.py`,
`output.txt` — **11,746 checks, 0 fails**.

Setting: `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`,
`e=n-A`, `0<=e<m`, `s>m`. Dichotomy values: exceptional count
`q^2` (error `1/q`) if `m<=2e` (`2A<=n+d`), else `q^2-q+1`
(error `(q^2-q+1)/q^3`). Reduction used (proved in
`brute-strip/REPORT.md`): count `= q*I(g)+(q-1)*N1`, where
`I(g)=[g marked-close]`, `N1=#{lambda: f+lambda*g marked-close}`,
marked-close = agreement on `>=A` points with a degree-exactly-`d`
polynomial. This pass verifies **attainment witnesses**; the upper
bound / gap proof is in `brute-strip-d2/REPORT.md` (closed for all
`d>=1`), and census remains PARTIAL (`census-strip-auth/REPORT.md`),
not clearance.

## Witnesses verified

- **Both regimes:** `f=g=X^d`. Then `f+lambda*g=(1+lambda)X^d` is
  marked-close iff `lambda!=-1` (at `lambda=-1` the zero word cannot
  agree with a degree-`d` polynomial on `A>d` points), so
  `I=1`, `N1=q-1`, count `q^2-q+1`.
  Checked in 4,424 cells: prime fields `q=3,5,7,11,13,17,19` and
  `GF(8),GF(9),GF(16),GF(25)`; `d=1..4`, `m=1..8`, all `e<m`,
  deterministic + 810 shuffled domains; 1,080 boundary cells
  (`m=2e` or `m=2e+1`) included.
- **`m<=2e`:** count `q^2` attained. With `R=prod_{i in I}(X-x_i)`,
  `|I|=d`, agreement sets `T,Tg` of size `A` with
  `|T cap Tg|=max(0,2A-n)<=d` and `T cap Tg subset I`
  (possible iff `m<=2e`), `f=X^d`, `g=0` on `T`, `g=R` on
  `Tg\T`, `g=0` elsewhere: `g` agrees with degree-`d` `R` on `Tg`
  (`I=1`) and `f+lambda*g` agrees with `X^d` on `T` for every
  `lambda` (`N1=q`). Verified with explicit agreement recounts in
  5,796 random-domain checks over 483 parameter cells (same fields,
  `d=1..4`, `m=1..8`, all `e` with `m<=2e`).
- **Exhaustive marked-close subsample:** 580 checks
  (`q=5,7,GF(8),GF(9)`) recomputing `I,N1` by enumerating all
  `(d+1)`-subset interpolants, confirming both witnesses above
  without using the candidate shortcuts.
- **Threshold sharpness (set level):** `min |T cap Tg| =
  max(0,2A-n) <= d` iff `m<=2e`; 945 parameter checks. So the
  construction exists exactly in the `1/q` regime.
- **`d>=1` load-bearing:** at `d=0` the direct-definition value
  for `f=0,g=1,A>=2` is `q^2+(q-1)^2` (brute-strip), exceeding
  both dichotomy values; root must state `1<=d` explicitly.

## Recommendation

Witnesses are solid for Lean packaging under gate 84: state the
full dichotomy in one root with `1<=d` explicit, cite
#3361/#3284/#3950/#3893/#3970/#4576, and run the authenticated
credited+open+closed all-author census immediately before
submission (overlap = STOP). This brute is attainment evidence
only, not clearance.
