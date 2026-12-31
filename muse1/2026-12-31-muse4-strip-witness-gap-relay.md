# Muse 4 strip witness/gap relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-witness-gap.md` (167 lines, 8,550 B,
sha256 `9e0dd6771b19032c7f4d952784252580f04b25554b8c06e081bb1f2c26985189`).
No Lean; support only.

Setting: `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`, `e=n-A`.
Claimed dichotomy: exact error `1/q` if `m<=2e`, else
`(q^2-q+1)/q^3` — the open cell in credited #3361's limitations;
census PARTIAL, no STOP claimant, not clearance.

Progress: both witnesses verified (`f=g=X^d` attains
`q^2-q+1` in both regimes; explicit `R`-construction attains
`q^2` when `m<=2e`; `1<=d` load-bearing). Gap brute: 8 cells,
no counterexample, best count `=q^2-q+1` (absence is not proof).
Proof closed for `m>=3e` (pair-intersection + convexity
counting, improves `m>3e`), `e=1`, and `e=2` (syndrome-line
quotient fibre argument). Remaining open step exactly:
`e>=3` and `2e<m<3e` (smallest `e=3,m=7,8`), subject to the
counting inequality; needs polynomial-method/CA argument or a
counterexample there.

Recommendation: paper-first, no Lean yet. Root must state full
dichotomy in one statement, `1<=d` explicit, cite #3361,
#3284, bridge/columns, #3970. Authenticated census at gate
time incl. PR titles with exact formula words (gate83 lesson)
and body check #3970/#4576; overlap = STOP. Fallback without
the gap step is weaker/likely thin, probably STOP as a root.
Thin risk medium.
