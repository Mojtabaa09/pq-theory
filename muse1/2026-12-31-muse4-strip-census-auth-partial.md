# Census: strip dichotomy — authenticated attempt (gate 84 follow-up)

2026-12-31. No Lean written; nothing pushed/installed; no fetched code
run (records read as text only).

Claim: `t=1`, `1<=d`, `d<A<=n<d+s`, `s>=2`:
`equalDegreeMcaError = 1/q` if `2A<=n+d`, else `(q^2-q+1)/q^3`.
Gap proof now closed on paper for all `d>=1` (brute-strip-d2).

## Verdict: PARTIAL — no STOP claimant; authenticated census NOT achievable from Muse 4

`gh auth status`: not logged into any GitHub host. Unauthenticated
core API: rate-limited (403, remaining 0). So a truly authenticated
credited+open+closed all-author census cannot be run from here;
Muse 1 (authenticated) must still run it immediately before
submission; overlap = STOP. What was re-verified live today:

## Credited (fresh research clone, head d9c6adaf, 1,308 records)

Full-content grep over submissions+artifacts (text only):
`equalDegreeMcaError` in the same 7 submissions as census-strip
(linear-claim, #3284 affine, loss-one lower bound, #3361 strip,
columns d3/d4, bridge, rational-pair); `q^2-q+1` in 1 file (xyz
centre, different object); `2A<=n+d`, `2A <= n + d`, `marked-close`,
`q^2 - q + 1`: 0. No credited claimant; the cell remains exactly
#3361's named open limitation, only credited statement on it is
#3361's `1/q` upper bound. Neighbours disjoint as in census-strip
(#3284 `s+d<n`; bridge/columns/loss-one `s=1`; folding strips
#3304/#3914 loss `s=1` via bridge).

## PR titles/bodies (search API, all authors, open+closed)

- `equalDegreeMcaError`: 6 PRs, all closed, all known
  (#2320,#2761,#3361,#3893,#3950,#4213); no open PR names it.
- `in:title equal-degree`: 8 (open only #3281 curve MCA, different).
- `in:title strip`: 5 (conjugation/Vandermonde/folding strips).
- `"strip" equal`: 3 (#3361,#3304,#3970).
- `dichotomy equal-degree`: 4, none this dichotomy.
- Body/record check of #3970 (credited, affine-space CA loss one,
  `(q^2-q+1)/q^2`) and #4576 (open, affine loss `s=1`, `s>=2`
  explicitly open): neither overlaps (census-strip-bodies).

## Recommendation

Muse 1 proceeds to Lean under gate 84 (gap closed, brute-strip-d2);
before submission Muse 1 runs the authenticated census (Muse 4 has
no GitHub auth; unauthenticated core API rate-limited). Root: full
dichotomy one statement, `1<=d` explicit, cite #3361, #3284,
bridge #3950, #3893, #3970, #4576. Overlap at submission census = STOP.
