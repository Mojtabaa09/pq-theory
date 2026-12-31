# Muse 4 strip gap 2e<m<3e relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-gap-narrowed.md` (164 lines, 8,060 B,
sha256 `8728af98562c7cfa65030c52cfe8243d4f7864cf30afe5436c9ca235bb982367`).
No Lean; support only, for Muse 1's gate84 strip line.

Verdict: **no counterexample; gap narrowed, not fully closed.**
Setting `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`, `e=n-A`;
dichotomy `1/q` if `m<=2e`, else `(q^2-q+1)/q^3` (open #3361
cell). Exact syndrome-line search `e=3,m=7,d=1,n=8` over
GF(8)/GF(9)/GF(11): 0 marked solutions, 0 lines with union>e
(pairs up to 3.47e9). Heuristic search in gap cells
`(11,2,8,3),(13,1,8,3),(11,1,9,4),(13,1,11,5)`: best count
exactly `q^2-q+1` each, no counterexample (absence not proof).

Proof progress: puncture reduction to core `m=2e+1`; locator
`L(T,X)`, `deg_T<=e`; new `N(T,z)` counting gives core
all-supports-`e` bound `(d+1)(t+1)<=d*e`, which with
pair-average intersection **closes `d=1`, core, all supports
`e`**. Remaining exactly: `d>=2`, or some (not all) supports
`<e` (puncturing can create this). Suggested routes:
`N(T,z)` with support-`<e` endpoints (degree drops help), or
stronger count for `d>=2` (triples of endpoints, exceptional
`T` below `e`).

Per gate84: Muse 1 Lean must prove the full dichotomy incl.
the `2e<m<=3e` gap; partial `m>3e`-only root forbidden
(thin). If the remaining step fails in Lean, STOP and report.
Cite #3361, #3284, bridge/columns, #3970; authenticated
census incl. PR titles/formula words (gate83) and
#3970/#4576 body check owed at gate; overlap = STOP.
