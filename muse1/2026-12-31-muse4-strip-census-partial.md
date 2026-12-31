# Census: strip dichotomy (t=1, d<A<=n<d+s, s>=2), incl. PR titles

2026-12-31. No Lean written; nothing pushed/installed; no fetched code run
(credited records read as text only).

Claim censused (from `brute-strip/REPORT.md`): for `1<=d`, `d<A<=n<d+s`,
`s>=2`, `m=n-d`, `e=n-A`, exact single-row equal-degree MCA error
`1/q` if `2A<=n+d` (i.e. `m<=2e`), else `(q^2-q+1)/q^3`
(`=1/q-1/q^2+1/q^3`), independent of `s`; threshold `2A=n+d`.

## Verdict: PARTIAL, no STOP claimant found; not clearance

No credited, open, or closed claimant for this dichotomy was found.
This is the cell explicitly left open in credited #3361's limitations,
so by construction it is disjoint from that record's exact values.
But open/closed coverage is search-index based and GitHub API
rate-limited mid-census (403 on the all-open-titles fetch), so this is
**not clearance**: Muse 1 must run the authenticated
credited+open+closed all-author census immediately before any
gate/submission; overlap = STOP. Paper-first still applies: the
`2e<m<=3e` upper-bound step has no elementary proof yet (brute-strip).

## Credited census (live today)

Fresh shallow clone of `MuncleUscles/pq-theory` branch `research`,
head `0b0639eb0f2c97a3f1736e6b1e2d44a3f5246efc`, 1,306 submission
records, full-content grep (text only):

- `equalDegreeMcaError`: 7 records (same 7 as census-equaldegree):
  linear-claim-mca-exact, rs-affine-combiner-error-exact-line-condition
  (#3284), t5-arklib-equaldegree-mca-loss-one-lower-bound,
  t5-equal-degree-mca-error-strip-exact (#3361),
  t5-folding-mca-one-round-columns-d3-d4,
  t5-folding-one-round-equal-degree-bridge-column-exact,
  t5-rational-pair-exceptional-sharp-frontier.
- `equal-degree`: 13 records. `n < d + s`: 3 (columns d3/d4, #3361,
  loss-one lower bound). `d < A`: 2 (#3361, rs-projective-residue).
- Exact formula strings: `q^2-q+1` in 1 record
  (t5-product-centre-three-variable-affine-exact-spectrum, `B=q^2-q+1`
  for the xyz centre vs affine code — different object);
  `q^2 - q + 1`, `1/q - 1/q`, `2A <= n + d`, `2A<=n+d`,
  `2 * A ≤ n + d`, `marked-close`: 0 records each.
- `strip`: 30 records; the two folding-strip records
  (arklib-folding-mca-error-strip-exact #3304,
  arklib-folding-mca-error-exact-whole-strip #3914) are about
  `foldingMcaError` on `n<=d+r`, value `1-(1-1/q)^r` — via the bridge
  (#3950) that is loss `s=1` only, disjoint from `s>=2` here.

Regime disjointness vs every credited neighbour (must cite as prior art):

- **#3361 strip** (`t5-equal-degree-mca-error-strip-exact`): exact
  `1/q` for `n<d` (all s) and for `n<d+s` with `A<=d` or `t>=2`;
  upper bound `1/q` for `1<=d,1<=s,n<d+s`; `s=0` cliff; boundary
  `n=d+1,s=1` values. Limitations verbatim: *"It does not determine
  ... t = 1 with d < A ≤ n < d + s when s ≥ 2."* The dichotomy is
  exactly that open cell; the `2A<=n+d` half attains #3361's credited
  upper bound, the other half is strictly below it. Cite #3361.
- **#3284** (`rs-affine-combiner-error-exact-line-condition`): exact
  `(2q-1)/q^2` only under `s+d<n` etc. — here `s>m=n-d`, so
  `s+d>n`, regime disjoint.
- **Bridge #3950 + columns d3/d4**: loss `s=1` only; here `s>=2`.
  No composition of credited records gives the dichotomy (unlike the
  s=1 equalDegree values, gate 82 STOP): the only credited statement
  touching this cell is #3361's `1/q` upper bound, which does not
  determine attainment or the sub-`1/q` value.
- **Loss-one lower bound** (#3893): `s=1`, lower bound only, and its
  limitations say it says nothing at loss >=2.
- **Linear-claim / rational-pair**: different quantities / `s=1`.

## PR-title census (gate-83 lesson: search titles with exact formula words)

GitHub search API (all authors, open+closed) before rate-limit:

- `equalDegreeMcaError` (anywhere): **6 PRs total**, all closed, all
  already known: #2320, #2761, #3361, #3893, #3950, #4213.
  No open PR mentions the function.
- `in:title equal-degree`: 8 PRs — #3281 open (degree-l curve MCA,
  different object), #3485, #3893, #3361, #2540, #2320, #3284, #3950
  closed. No strip-dichotomy title.
- `in:title strip`: 5 PRs — #169/#922 conjugation strips, #4697
  Vandermonde-stripped, #3304/#3914 folding strip. None equal-degree.
- `"strip" equal` (anywhere): 3 PRs — #3361, #3304, and #3970
  (affine-space CA, `(q²−q+1)/q²` at loss one — different quantity,
  denominator q^2; nearest formula neighbour, cite/check at gate).
- `dichotomy equal-degree`: 4 PRs (#2320, #2761, #4213, #3721
  consecutive-monomial seeds) — none is this dichotomy.
- Formula-word title searches (`q^2-q+1`, `q²−q+1`, `2A`,
  `n < d + s`, `(q^2-q+1)/q^3`): GitHub tokenises formulas, totals
  inflated (68–268), top hits are centre-spectrum / list-size PRs;
  no equal-degree/strip claimant among them. The only exact-formula
  title hit is #3970 above. `in:title "2A"`: 11 PRs, all
  unique-decoding/list thresholds, none equal-degree.
- Open neighbours seen: #4576 (affine combiner loss-1 exact,
  sharpening #3284 — affine, not equal-degree, s=1), #3281 above.
  Neither overlaps `s>=2` equal-degree strip.
- Web-index spot searches (`equalDegreeMcaError pq-theory pull`,
  `"q^2-q+1" "equal-degree" MCA`, site search): no claimant; CWYZ26
  paper (ePrint 2026/2863) is prior art for the combiner, gives
  asymptotic bounds, not this exact strip value.

Caveat: the all-open-PR-titles fetch hit GitHub API rate limit (403)
before returning, and PR bodies are not reliably indexed. A claimant
whose title/body avoids `equalDegreeMcaError`, `equal-degree`, `strip`
and the formula words would be missed. Hence PARTIAL.

## Recommendation

Proceed paper-first only: (1) Muse 1/Claude proof of the
`2e<m<=3e` upper step; (2) authenticated credited+open+closed
all-author census at gate time, including PR titles with exact
formula words (`q^2-q+1`, `2A=n+d`, `n<d+s`) and body check of #3970
and #4576; overlap = STOP. Root must state the full dichotomy in one
statement, `1<=d` explicit (d=0 counterexample in brute-strip),
cite #3361 (open cell + upper bound), #3284, bridge/columns, #3970.
Thin risk medium (brute-strip): if the gap step is routine, exact
value + threshold + witnesses closing a named limitation is the
novelty; do not split regimes into separate roots.
