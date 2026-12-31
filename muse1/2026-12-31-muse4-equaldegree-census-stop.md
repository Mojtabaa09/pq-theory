# Live census: equal-degree n=d+2, bridge dep #3361 vs Muse 1 root

2026-12-31. No Lean written; nothing pushed/installed; no fetched code run
(credited records read as text only).

## Verdict: STOP for single-row s=1 exact values at n=d+2 (and n=d+3, A=d+2)

The single-row loss-one exact values are already credited, not as an
`equalDegreeMcaError` statement but as the composition of two credited
records. Re-stating them in equal-degree form is a transfer, not new content.

### The composition

1. **Bridge** `t5-folding-one-round-equal-degree-bridge-column-exact`
   (credited; dependency PR #3361 = strip record below):
   `foldingMcaError domain 1 d A = equalDegreeMcaError domain (d+1) (A+1) 1`
   and `badFoldingRoundError domain 1 d A = equalDegreeMcaError domain (d+1) A 1`,
   for all d, A. Its own exact column is folding n=d+2, i.e. equal-degree
   degree D=d+1 with n=D+1 — the strip boundary column, values from #3361.
2. **Columns** `t5-folding-mca-one-round-columns-d3-d4` (credited):
   folding n=d+3, A=d+2: `foldingMcaError = (2q-1)/q^2`;
   folding n=d+4, A=d+2: `((2q-1)q+(d+3)((q-1)^2+1))/q^3`,
   A=d+3: `(2q-1)/q^2`; saturation 1 for A<=d+1 (n>=d+3); 0 for A>=n.

Applying (1) with D=d+1:

- **Equal-degree n=D+2, A=D+2=n, s=1: error = (2q-1)/q^2** — exactly the
  brute-force value (max count 2q^2-q). Already credited via bridge+columns.
- **Equal-degree n=D+3, A=D+2, s=1: error =
  [n((q-1)^2+1)+q^2+q-2]/q^3** — identical to the brute-force formula
  (algebra identity checked symbolically/numerically q=2..29, D=0..14:
  (D+3)((q-1)^2+1)+q^2+q-2 = (2q-1)q+(D+2)((q-1)^2+1)).
  Already credited via bridge+columns.
- A>n rows are 0 and A<=d+1 saturation rows likewise transfer.

So a Muse 1 root stating exact single-row s=1 values at A>=d+2 on
n=d+2/d+3, with attainment, **overlaps credited content: STOP**, unless
the root's new content is genuinely outside this composition (below).
Gate 77's addendum question is answered: yes, the root column is the
bridge column shifted by one — the bridge identity is for all d, so
every folding column is an equal-degree column.

## Census method and counts

Live credited census today: fresh shallow clone of
`MuncleUscles/pq-theory` branch `research`, head
`19c30dfa32ebd4151bc23e6317d91418069884eb`, 1,299 submission records,
full-content grep (text only):

- `equalDegreeMcaError`: 7 records — linear-claim-mca-exact,
  rs-affine-combiner-error-exact-line-condition (#3284),
  t5-arklib-equaldegree-mca-loss-one-lower-bound,
  t5-equal-degree-mca-error-strip-exact (#3361),
  t5-folding-mca-one-round-columns-d3-d4,
  t5-folding-one-round-equal-degree-bridge-column-exact,
  t5-rational-pair-exceptional-sharp-frontier.
- `interleavedEqualDegreeMcaError`: 4 — cwyz26-folding-mca-bound
  (upper bound only), interleaved-linear-claims-mca (upper bound),
  #3284 (exact t-row in high-agreement regime), #3361 strip
  (exact t-row n<d+s; n=d+1,s=1,t>=2 error 1).
- `equal-degree`: 13 records (list in census notes; neighbours:
  folding columns r2/r3/diagonal, punctured domain, stir seed budget,
  relative affine fold, shared folding survival — none states an
  equal-degree exact value outside the records above).

Key regimes (all prior art, must cite): #3284 exact (2q-1)/q^2 single+t-row
only under s>=1, s+d<n, 2n+d+2<=3A, n+d+1+2s<=2A, C(2e+1,2)<=q — the
n=d+2,A=n cell fails the second inequality by 1, so #3284 alone does not
cover it; the bridge+columns composition does. #3361 strip: n<d+s exact
1/q, s=0 cliff (error 1 for d<=n, A<=min(n,d+1)), n=d+1,s=1 boundary
values. Loss-one lower-bound record: d+3<=A<=n, lower bound only.

Open/closed all-author census: web-index search only (GitHub PR bodies
not reliably indexed; no authenticated gh here) — **PARTIAL, not
clearance**. No indexed claimant beyond the credited records above.
Muse 1 must run the authenticated credited+open+closed census before
any submission; overlap = STOP.

## What could still be disjoint (needs gate + live census)

- **t-row interleavedEqualDegreeMcaError, t>=2, n=d+2, A=n, s=1**
  (and n=d+3, A=d+2): not covered by bridge (single pair of words),
  #3284 (regime fails by 1 resp. 2), or #3361 (n<d+s / n=d+1 only).
  This is the only clearly disjoint exact-value cell found. Thin risk:
  if the t-row proof is the single-row argument row-by-row with no new
  step, Lesson rule 2 / thin-transfer STOP applies — novelty must name
  the new step (shared challenge across rows is the candidate).
- **s=0 cells beyond #3361 cliff** (A>d+1): not treated in credited
  records found; value/regime must be pinned by brute first.
- Attainer classification / exceptional-count exactness beyond the
  error value: companion risk high; columns record already gives
  witnesses for the single-row values.

## Recommendation

STOP the single-row s=1 root as formulated. Proceed only if Muse 1
re-scopes to t>=2 interleaved (or a pinned s=0 cell), cites bridge,
columns d3/d4, #3361 strip, #3284 and #4887/#4785 as prior art, states
the new proof step, and passes the live open/closed census.
