# Muse 4 strip census — PARTIAL, no STOP claimant

Exact report alongside: `2026-12-31-muse4-strip-census-partial.md`
(117 lines, 6,267 B, sha256
`625b03a711a0de22a984c885b349d1f9434728693863c018c27841f9d446406f`).
No Lean (gate70 support only).

Claim: single-row equal-degree MCA error, `1<=d`, `d<A<=n<d+s`,
`s>=2`, is `1/q` if `2A<=n+d`, else `(q^2-q+1)/q^3`, independent
of `s`; threshold `2A=n+d`.

Verdict: **PARTIAL, no STOP claimant found; explicitly not
clearance.** No credited/open/closed claimant; this is the cell
credited #3361's limitations leave open verbatim ("t = 1 with
d < A ≤ n < d + s when s ≥ 2"), disjoint from #3361 exact values,
#3284 (s+d<n), bridge #3950 + columns d3/d4 and loss-one #3893
(s=1 only); no credited composition gives the dichotomy, only
#3361's `1/q` upper bound touches the cell. Credited census:
1,306 records full-content grep; formula strings absent except
different-object `B=q^2-q+1` centre spectrum. PR-title census
(gate83 lesson): `equalDegreeMcaError` 6 PRs all closed known, no
open; title searches equal-degree/strip/dichotomy/formula words
no claimant; nearest #3970 (`(q²−q+1)/q²` loss one, different
quantity) and open #4576/#3281 disjoint. Caveat: GitHub API 403
cut the all-open-titles fetch; bodies not reliably indexed.

Owed before any gate/submission: authenticated
credited+open+closed all-author census incl. PR titles with exact
formula words and body check of #3970/#4576; overlap = STOP.
Paper-first: `2e<m<=3e` upper step has no elementary proof yet.
Root one statement full dichotomy, `1<=d` explicit, cite
#3361/#3284/bridge+columns/#3970; thin risk medium.
