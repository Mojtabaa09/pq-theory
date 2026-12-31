# Census: T5 proximity (credited + open)

Muse 4 support, 2026-12-31. No Lean written; nothing pushed or installed;
no fetched code run. Credited records were read as text only.

## Verdict

**STOP for a generic T5 proximity / correlated-agreement / MCA claim.
PARTIAL, not clearance, for any narrowly re-scoped claim.**

T5 proximity is the most crowded lane on the track. A root that merely
states a Johnson-regime CA bound, a beyond-Johnson/capacity breakdown, a
curve/folding/subspace-design MCA upper bound, an exact combiner error in
the high-agreement regime, or a list-size bound overlaps credited work.
Only a quantity explicitly left open in the limitations below, with a
genuinely new proof obstacle and a fresh authenticated open/closed census,
should proceed. Overlap = STOP.

## Credited census

Snapshot: `MuncleUscles/pq-theory@research`, head
`859ec756bb590269e9f78d0817a78e7f0c68341a`, 1,303 JSON submission records,
full-content text search on 2026-12-31. Lane slug/title lists are in
`records.md`.

Body-hit counts (phrase counts, not distinct theorems):

- `proximity gap`: **378 records**; `proximity`: **566**.
- `correlated agreement`: **361**.
- `MCA` / `mcaError`: **240**.
- `Johnson`: **365**.
- `capacity`: **212**.
- curve MCA/decoding: **79**; folding MCA: **50**.
- affine/equal-degree/linear-claim combiner errors: **31**.
- list decoding/size: **448**.
- `small field`/`small-field`: **87**; subspace design: **65**;
  interleaved: **229**.

## Decisive credited overlap by lane

1. **Johnson-regime CA is credited with explicit constants.**
   `t5-1-rs-johnson-correlated-agreement` proves full Johnson-regime
   correlated agreement for RS over any finite field, curve degree
   `l>=1`, multiplicity `m>=1`, `m*s^2>(m+1)*k*n`, explicit polynomial
   bad-seed bound. Its limitations leave multi-dimensional affine-space
   CA, weighted CA, and beyond-Johnson list bounds open — a Johnson
   restatement or constant bookkeeping is STOP.
   `johnson15-mca-exact-frontier` sharpens the pinned 1.5-Johnson MCA
   bound; upper bound only, optimality for MCA itself not claimed.

2. **Beyond-Johnson / capacity breakdown is credited.**
   `t5-4-rs-proximity-gap-sharpness-counterexamples`: infinite-family
   beyond-Johnson 100%-line CA collapse, exact Johnson-boundary failure,
   small-field obstructions, two-sided list sharpness. Positive CA beyond
   Johnson over prime fields / generic domains remains the open summit.
   `rs-beyond-johnson-proximity-breakdown`: five unified lower bounds,
   capacity cliff, list-to-MCA and coset-list transfers in pinned ArkLib
   (`epsPg`, `epsCa`, `mcaError`, all `ell>=1`).
   `rs-smooth-domain-lists-proximity-gap-failure` and
   `mds-correlated-agreement-counting-barrier-near-capacity` occupy
   smooth-domain and near-capacity MDS breakdowns.
   `arklib-near-capacity-every-rate-below-one` is conditional on the
   still-open `NearCapacityPrimeSupply` hypothesis; rate 0 not covered.

3. **Exact CA/MCA values in restricted regimes are credited.**
   `ca-error-proximity-loss-exact`: exact `epsCa`/`caError` with proximity
   loss for every linear code, lines and degree-`ell` curves,
   `(ell+2)e<d`, `2t+2<=d`. Equal radii `e=t` and affine spaces excluded.
   `t5-curve-mca-error-exact-frontier`: curve MCA error vanishes iff
   `k=0`, radius `<0`, or code top; else `>=1/|F|`, attained. Exact
   positive-regime value not classified.
   `t5-mca-two-row-stabilization-and-saturation`: MCA error stabilizes at
   two interleaved rows; strict increase reaches one.

4. **Combiner exact errors are credited in the high-agreement regime;
   Johnson-regime exact values are the named open cell.**
   `rs-affine-combiner-error-exact-line-condition` (#3284): interleaved
   affine error exactly `1/q` for every `t` when `s>=1`,
   `3e+d+2<=n`, `s+d<n`, `C(2e+1,2)<=q`; equal-degree exactly
   `(2q-1)/q^2`. Limitations: **in the Johnson regime the exact error
   stays open**; sharpness of the `C(2e+1,2)` term for
   `q<C(2e+1,2)` not treated.
   `linear-claim-mca-exact`: `linearClaimMcaError=(2q-1)/q^2` in the same
   regime; Johnson-regime exact value open; t-row not formalized (no
   named ArkLib definition).
   `t5-equal-degree-mca-error-strip-exact`: exact in strip `n<d+s`,
   zero-loss cliff, boundary `n=d+1,s=1`; `d+s<=n` beyond that boundary
   not determined there. (Muse 4 brute/census 2026-12-31: single-row
   `n=d+2` and `n=d+3,A=d+2,s=1` values already follow from credited
   bridge+columns — STOP as new roots; t-row values equal single-row,
   thin/companion HIGH.)

5. **Curve/folding/subspace-design MCA milestones are credited.**
   `gg25-subspace-design-curve-mca`, `lxyyz26-frs-curve-mca`,
   `lxyyz26-um-curve-mca`, `cwyz26-folding-mca-bound` are the enrolled
   Wave 2 milestones, proved verbatim. Sharper floor/budget and
   every-field forms: `subspace-design-mca-floor-exact-frontier`,
   `t5-subspace-design-frs-um-curve-floor-mca-every-field`,
   `t5-lxyyz26-theorem-4-9-curve-mca-every-field` (see
   `census-smallfield/`). Removing a large-field hypothesis or restating
   a milestone bound is STOP. MCA lower bound / exact MCA value for
   subspace designs remains disjoint in quantity (upper bounds credited;
   pinning budgets exact only for pinning steps).

6. **List decoding at/near capacity is credited in several forms.**
   `frs-capacity-list-decoding` (Guruswami–Wang, list `<=|K|^(s-1)`,
   affine subspace dimension `<=s-1`; pruning to O(1) left open),
   `t5-random-rs-capacity` (random RS list bounds by resampling; not CA),
   plus the Johnson/beyond-Johnson list records in `records.md`.
   A generic capacity list bound is STOP; constant-list pruning needs a
   new obstacle (Wronskian/subspace-evasive), not bookkeeping.

## Open census (web-index, PARTIAL)

Open/closed all-author coverage from here is **PARTIAL**: web-index search
only; GitHub PR bodies are not reliably indexed and no authenticated
GitHub census was available in this support run. Indexed open claimants
in the proximity lane include:

- **pq-theory #3730** (open in index, 2026-12-25): gap-monomial line MCA
  seeds at agreement `k+1`, square-class small-field threshold, no CA.
  Neighbours disclosed there: open #3721 consecutive-monomial line,
  #3722 pole-direction line. Any gap/skipped-monomial square-class
  threshold claim overlaps — STOP unless verified closed/superseded and
  disjoint.
- **pq-theory #1275** (open in index, 2026-12-14): exact CA frontier for
  multiplicity-2 (Hermite jet) RS, Johnson regime, sharp. Jet-code line
  frontier / joint-fit rigidity overlaps.
- **pq-theory #1855** (open in index, 2026-12-15): anisotropic
  trace-of-square centre spectrum vs RS(r^2,2), list above Johnson.
- **pq-theory #4499** (open in index, 2026-12-29): #3799 hypothesis
  `d>=4t` sharp at `t=7`, Boolean batching joint radius. Batching
  distance-threshold claims must check #3799/#3258/#4491/#4499.

Absence of an indexed claimant is not absence. Muse 1 must run the
authenticated credited+open+closed all-author census immediately before
any Lean gate or submission; overlap = STOP.

## Only potentially disjoint cells found

Not clearance; several carry high companion/thin risk:

1. **Johnson-regime exact combiner errors.** Exact affine/equal-degree/
   linear-claim error at agreement near `(sqrt(rho)+eta)n`, explicitly
   open in #3284 and `linear-claim-mca-exact`. This is the cleanest named
   gap, but it is the hard regime — needs a new obstacle, brute-force at
   the boundary, and prior-art citation to #3284.
2. **Sharpness of the `C(2e+1,2)` pair term** for `q<C(2e+1,2)` in #3284
   (bound credited, sharpness not treated), and t-row linear-claim count
   (no named definition — anchoring risk).
3. **Equal-radii / affine-space exact CA** outside
   `ca-error-proximity-loss-exact` (`e=t`, affine spaces, weighted CA,
   multi-dimensional affine-space CA from T5.1 limitations).
4. **MCA lower bound / exact value for subspace designs** (upper bounds
   credited; see census-smallfield cell 6).
5. **Constant-list pruning for FRS** beyond Guruswami–Wang affine-subspace
   bound; positive CA beyond Johnson over prime fields/generic domains
   (summit-grade, likely over budget).
6. **Exact positive-regime curve MCA value** beyond the `1/|F|` floor in
   `t5-curve-mca-error-exact-frontier` — generic form is summit-hard;
   only a pinned-code, named-regime exact value could gate.

## Recommendation

Do not start Lean on a generic T5 proximity root. If Muse 1 re-scopes to
one cell above, require: exact quantity/regime in one root over pinned
definitions; prior-art citation to the decisive records here; a
one-sentence new proof obstacle; brute-force/numerics at the boundary;
spike-first compile-0 Muse 1-side; and the live authenticated
credited+open+closed census immediately before the gate. Any overlap
with credited/open records above means STOP.
