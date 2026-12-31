# Census: strip prior art (complete cite list for Muse 1)

2026-12-31. No Lean; nothing pushed/installed; no fetched code run
(credited records read as text only, clone deleted after census).

## Verdict: prior art is fully mapped; none of it determines the strip cell

Fresh credited census today: pq-theory `research` head `b9d8d539`,
1,311 records (1,312 files incl. `.gitkeep`; up 1 from 1,310 at
census-strip-novelty, with all strip-relevant counts unchanged),
full-content case-insensitive text grep:

- `equalDegreeMcaError`: **9** records (same 9 as novelty census).
- `Hankel` 14, `locator` 83, `syndrome` 81, `Prony` 5,
  `marked-close` 0, `q^2-q+1` 1 (unrelated xyz-centre record;
  #3970 uses superscript form). Intersections of
  `equalDegreeMcaError` with Hankel/locator/formula: all **0**.
- No credited record states the dichotomy `1/q` vs
  `(q^2-q+1)/q^3` at `2A=n+d` in `t=1, 1<=d<A<=n<d+s` (hence
  `s>=2`); #3361's limitations explicitly leave exactly this cell
  undetermined, with only its `1/q` upper bound touching it.
  Gate 86 authenticated census already cleared the claim; this
  census is the prior-art map, not a clearance substitute.

## Prior art to cite, with disjointness (paste-ready)

1. **#3361 `t5-equal-degree-mca-error-strip-exact`** — nearest
   neighbour and source of the open cell. Exact for `A<=d` or
   `t>=2`, `s=0` cliff, `n=d+1,s=1` boundary; limitations verbatim
   in substance: does not determine `t=1, d<A<=n<d+s, s>=2`.
   Relationship: this submission closes that named cell; cite its
   `1/q` upper bound as the only prior statement touching it.
2. **#3284 `rs-affine-combiner-error-exact-line-condition`** —
   exact affine `1/q` / equal-degree `(2q-1)/q^2` only in the
   disjoint low-degree line regime `s+d<n` (`3e+d+2<=n`).
   Relationship: complementary regime, different value.
3. **Bridge #3950** (`foldingMcaError domain 1 d A =
   equalDegreeMcaError domain (d+1) (A+1) 1`) and the d3/d4
   folding columns — `s=1` columns only; composition cannot reach
   `s>=2` strip. Relationship: explains why `s=1` values are not
   new; no strip consequence.
4. **#3893 rational-pair exceptional frontier** — affine/rational
   pair counts, different quantity and regime.
5. **#3970 `oddq-ca-loss-one-exact-threshold`** (now credited) —
   same numerator `(q^2-q+1)/q^2`, but affine-space CA at loss
   one, denominator `q^2`, odd `q`, threshold `t+1=2q-1`.
   Relationship: nearest formula neighbour only; disjoint on
   quantity, loss, denominator, and threshold.
6. **#4576 `affine-mca-error-exact-choose`** (open) — exact affine
   combiner at loss `s=1`, sharpening #3284; its limitations
   leave `s>=2` exact values open. Relationship: cite alongside
   #3284; does not touch the strip cell.
7. **Technique prior art (cite, do not claim):** Prony moment
   threshold (`t5-prony-moment-threshold-exact` + interleaved
   twin: `2t` syndrome moments determine a weight-`t` pattern and
   its locator), #228 (`rs-line-three-two-steps-past-hankel`),
   #295 (`rs-line-all-radii-two-steps-past-rect-hankel`,
   `rect_hankel_min_ker`), and the s-steps-past seed-count
   records. These are ordinary CA close-seed counts / single-word
   locator classification; none is a marked exact
   `equalDegreeMcaError` dichotomy. Claiming a first Hankel
   locator would be false.
8. **Newest credited neighbours:** `cwyz26-folding-mca-bound`
   (multi-round Johnson-threshold upper bound) and
   `interleaved-linear-claims-mca` (t-row, loss `s=1`, upper
   bound only) — both disjoint; cite if nearest neighbours are
   listed. Also `linear-claim-mca-exact`,
   `t5-arklib-equaldegree-mca-loss-one-lower-bound` (loss one,
   lower bound only, vacuous at `q=2`, silent at loss `>=2`).

## What is new (one sentence, for the novelty field)

First exact single-row equal-degree MCA error in #3361's
undetermined cell: sharp dichotomy at `2A=n+d`, `1/q` for
`2A<=n+d` and `(q^2-q+1)/q^3` for `2A>n+d`, both attained
(`1<=d` essential). New step: the marked-line argument — all
`q+1` projective points marked-close forces the `e x (e+1)`
Hankel-minor locator trichotomy (exactly-one contradicts
identical vanishing, common error point punctures to radius
`e-1`, empty case fails root counting), induction on `e`
closing `2e<m<3e`.

## Dependency / packaging advice

- Declare **no Hankel dependency** (Lesson H): `rect_hankel_min_ker`
  is a credited artifact, not pinned ArkLib, and its kernel shape
  is not our minor locator; spike abstract locator properties
  L1–L5 (brute-strip-locator) instead. Cite Prony/#228/#295 as
  technique prior art in text only.
- Root: one equation, `1<=d` explicit, `s>=2` redundant (forced
  by `d<A<=n<d+s`) — keep it in claim text, omit from root
  (census-strip-root).
- Limitations: `t=1`/one round only, `1<=d` essential, no claim
  beyond the strip cell, Hankel/Prony machinery is prior art.

## Self-check

`check.py` / `output.txt`: value identity/distinctness, `s>=2`
redundancy, threshold equivalence, citation completeness and
no-false-claim text checks.
