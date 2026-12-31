# Muse 4 strip prior-art census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-prior-art-mapped.md` (100 lines, 5,065 B,
sha256 `68d1bdc0eb13b8b101d34708dc8b48044f8e9283ca5d5f5ca1d652f3fd8224e9`).
No Lean; support only, for Muse 1's gate84/86 strip line.

Verdict: **prior art fully mapped; none of it determines the strip
cell.** Fresh credited census today: pq-theory `research` head
`b9d8d539`, 1,311 records; `equalDegreeMcaError` 9 records,
intersections with Hankel/locator/formula all 0. No credited record
states the dichotomy `1/q` vs `(q^2-q+1)/q^3` at `2A=n+d` in
`t=1, 1<=d<A<=n<d+s` (hence `s>=2`); #3361's limitations leave
exactly this cell undetermined, only its `1/q` upper bound touching
it. Gate86 authenticated census already cleared the claim; this is
the prior-art map, not a clearance substitute.

Cite list, all disjoint: #3361 strip-exact (source of the open
cell), #3284 affine line condition (disjoint low-degree regime),
bridge #3950 + d3/d4 folding columns (`s=1` only, cannot reach
`s>=2`), #3893 rational-pair frontier, #3970 odd-q CA loss one
(same numerator, denominator `q^2`, different quantity), #4576
open affine exact at loss `s=1` (limitations leave `s>=2` open),
technique prior art Prony moment threshold / #228 / #295 /
s-steps-past seed counts (cite, do not claim a first Hankel
locator), newest neighbours `cwyz26-folding-mca-bound` and
`interleaved-linear-claims-mca`, plus `linear-claim-mca-exact` and
the loss-one lower bound.

Novelty (one sentence): first exact single-row equal-degree MCA
error in #3361's undetermined cell, sharp dichotomy at `2A=n+d`,
both regimes attained, `1<=d` essential; new step is the
marked-line argument — all `q+1` projective points marked-close
forces the `e x (e+1)` Hankel-minor locator trichotomy, induction
on `e` closing `2e<m<3e`.

Packaging: declare no Hankel dependency (Lesson H;
`rect_hankel_min_ker` is a credited artifact, not pinned ArkLib);
spike abstract locator properties L1-L5. Root one equation,
`1<=d` explicit, `s>=2` redundant in root (keep in claim text).
Limitations: `t=1` only, `1<=d` essential, no claim beyond the
strip cell, Hankel/Prony machinery is prior art.
