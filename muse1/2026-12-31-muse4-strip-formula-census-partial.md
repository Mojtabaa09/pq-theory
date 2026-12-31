# Census: strip formula (exact dichotomy), credited + PR titles/bodies

2026-12-31. No Lean written; nothing pushed/installed; no fetched code
run (credited records read as text only; clone deleted after grep).

Claim censused: `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`, `m=n-d`,
`e=n-A`: exact single-row `equalDegreeMcaError` = `1/q` if
`2A<=n+d` (`m<=2e`), else `(q^2-q+1)/q^3 = 1/q-1/q^2+1/q^3`,
independent of `s`. Gap proof now closed for all `d>=1`
(brute-strip-d2); witnesses verified (brute-strip-witness2).

## Verdict: PARTIAL, no STOP claimant found; not clearance

No credited, open, or closed claimant for this formula/dichotomy was
found. It is exactly the cell left open in credited #3361's
limitations. But PR-body coverage is search-index based (GitHub
tokenises formulas; unauthenticated API), so this is **not
clearance**: Muse 1 must run the authenticated credited+open+closed
all-author census immediately before submission; overlap = STOP.

## Credited census (live today, formula-focused)

Fresh shallow sparse clone of `MuncleUscles/pq-theory` branch
`research`, head `d9c6adaf57c98b5ef996c879e41e7defd29a2ea5`,
1,309 submission records (1,308 at clone listing + recount),
full-content text grep:

- `equalDegreeMcaError`: 7 records, same known set (linear-claim,
  #3284 affine line, loss-one lower bound, #3361 strip, columns
  d3/d4, bridge column, rational-pair).
- Formula `q^2-q+1` variants (`q^2-q+1`, `q²−q+1`, spaced):
  2 records — `t5-product-centre-three-variable-affine-exact-spectrum`
  (`B=q^2-q+1`, xyz centre, different object) and
  `oddq-ca-loss-one-exact-threshold` (#3970, now credited:
  `(q²−q+1)/q²` affine-space CA at loss one, odd q — different
  quantity, denominator `q^2`, loss 1 not `s>=2`).
- `(q^2-q+1)/q^3`: 0. `1/q-1/q^2...`: 0. `2A<=n+d`: 0. `2A>n+d`: 0.
  `m<=2e`: 0. `marked-close`: 0. Algebraic equivalents
  `(q-1)^2+q`, `q(q-1)+1`: 0 each.
- Intersection `equalDegreeMcaError` AND `q^2-q+1`: **0 records**.
- `n<d+s`: 3 (columns d3/d4, #3361, loss-one). `d<A<=n`: 2
  (#3361, rs-projective-residue). `strip`: 30.
- #3361 limitations verbatim: "It does not determine the error
  ... for t = 1 with d < A ≤ n < d + s when s ≥ 2." Only credited
  statement on the cell is its `1/q` upper bound; attainment in
  `2A<=n+d` half and sub-`1/q` value in the other half are new.
- Neighbours disjoint (cite): #3284 (`s+d<n`, here `s+d>n`),
  bridge #3950 + columns (loss `s=1`), loss-one #3893 (`s=1`,
  lower bound), #3970 (above), #4576 open affine loss-1
  `max(q,C(e+2,2))/q^2` (body-checked, census-strip-bodies;
  limitations leave `s>=2` exact values open).

## PR census (all authors, open+closed, GitHub search API today)

- `equalDegreeMcaError`: 6 PRs, all closed/known
  (#2320 #2761 #3361 #3893 #3950 #4213); no open PR names it.
- `in:title equal-degree strip`: 0.
- `dichotomy equal-degree`: 4 closed, none this dichotomy.
- `"2A" "n+d" equal`: 6, none equal-degree strip.
- `"n < d + s"`: 94 tokenised hits; top relevant is #3361 itself;
  no equal-degree strip claimant among top hits.
- `"q^2-q+1"` / `"q²−q+1"`: 308 / 527 tokenised hits (formula
  tokenisation inflates); top hits are centre-spectrum/list PRs
  and #4576; no equal-degree claimant. This is why PARTIAL:
  a claimant avoiding `equalDegreeMcaError`/`equal-degree`/`strip`
  and formula words in title/body would be missed.
- Web-index spot searches today (`equalDegreeMcaError strip
  q^2-q+1`, `"equalDegreeMcaError" "1/q" strip dichotomy`,
  site:github equal-degree strip): only ArkLib EqualDegree docs
  (CWYZ26 bound, loss-one) and repo/PR neighbours; no claimant.

## Self-check

`check.py`: 748 checks, 0 fails — `(q^2-q+1)/q^3 =
1/q-1/q^2+1/q^3 < 1/q` and threshold equivalence
`2A<=n+d iff m<=2e` over parameter grid.

## Recommendation

Muse 1 may proceed to Lean under gate 84 (proof closed, witnesses
verified): one root, full dichotomy, `1<=d` explicit, cite
#3361/#3284/#3950/#3893/#3970/#4576. Authenticated
credited+open+closed all-author census immediately before
submission (formula words in titles + body check); overlap = STOP.
