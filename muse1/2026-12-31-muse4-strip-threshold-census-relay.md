# Muse 4 strip threshold census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-threshold-census.md` (80 lines, 4,496 B,
sha256 `3ef4fb13f7ed877ce2ac9e4fa57c3597bdb12ad0bbd0821b4194f3c730b014c8`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **no credited record states this threshold in the strip
cell; boundary inclusive on the `1/q` side** (gate84/86 support,
no Lean by Muse 4). Fresh credited census: research head
`b9d8d539`, 1,312 records; `equalDegreeMcaError` 9 records,
intersections with `2*A`/`m<=2`/`q^2-q+1`/`marked-close`/
Hankel/Prony all 0. #3361 is the only record naming the cell
(`t=1, d<A<=n<d+s, s>=2`), in limitations as undetermined,
touching statement only the `<=1/q` upper bound, no threshold
split. Gate86 authenticated census already cleared the claim;
this fixes threshold wording/placement, not a clearance
substitute.

Nearest threshold lines all disjoint: #3284/linear-claim line
`n+d+1+2s<=2A` (high-agreement `s+d<n`, value `(2q-1)/q^2`);
d3/d4 columns `2A=n+d` at `n=d+4` (loss `s=1` folding column
via bridge #3950, ours forces `s>=2`); Johnson/CWYZ26 scaling
(disjoint regime); saturation `A<=d+1` (`s=1` columns).

State exactly: cell `1<=d<A<=n<d+s`, `m=n-d`, `e=n-A`:
`2A<=n+d` iff `m<=2e` gives `1/q`, boundary `2A=n+d`
(`m=2e`) inclusive and attained; `2A>n+d` gives
`(q^2-q+1)/q^3`. No parity hypothesis (odd `n+d` has no
boundary cell, root `if` handles both); jump across threshold
`(q-1)/q^3>0`; threshold independent of `s`, characteristic,
domain shape; `1<=d` essential (`d=0` false both sides).

Wording traps: not "Johnson/capacity threshold", not "first
threshold/dichotomy for equal-degree MCA" — cite #3284/columns,
claim only this cell. Keep `<=` with `1/q`, `>` with lo value
in root/claim/novelty/limitations. Cite
#3361/#3284/#3950/#3893/#3970/#4576 plus Prony/#228/#295
technique prior art; no Hankel dependency (Lesson H).
