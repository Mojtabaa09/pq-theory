# Census: strip Hankel (technique prior art for the locator proof)

2026-12-31. Support for Muse 1. No Lean written; nothing
pushed/installed; no fetched code run (credited records read as text
only; clone deleted after grep). Self-check: `check.py` /
`output.txt` — 606,361 checks, 0 fails.

Question: is the Hankel-minor locator step of the strip gap proof
(brute-strip-d2, verified brute-strip-locator) already credited, does
any Hankel record overlap the strip dichotomy, and should Muse 1
reuse a credited Hankel lemma in Lean under gates 84/86?

## Verdict: no STOP; Hankel technique is credited prior art — cite it, novelty is elsewhere

No credited or PR claimant combines Hankel/locator/syndrome machinery
with `equalDegreeMcaError` or the strip cell. But syndrome-Hankel
locators on RS lines are heavily credited, so the novelty field must
**not** claim the Hankel locator itself. The new step is: marked
(degree-exactly-`d`) line, all `q+1` projective points close, the
`e x (e+1)` Hankel-minor locator `L(T,X)` of `T`-degree `<=e` with
leading coefficient the endpoint locator, and the
zero/one/many support-`e` counting + puncture induction giving the
exact dichotomy at `2A=n+d` in the cell #3361 left open.

## Credited census (live today)

Fresh shallow sparse clone of `MuncleUscles/pq-theory` branch
`research`, head `d9c6adaf57c98b5ef996c879e41e7defd29a2ea5`, 1,308
submission records, full-content text grep (records containing term):

- `Hankel`: 14. `syndrome`: 81. `locator`: 83.
  `locator polynomial`: 5. `syndrome moment`: 4. `Vandermonde`: 23.
  `Berlekamp`: 11.
- Intersections with `equalDegreeMcaError`: Hankel **0**, locator
  **0**, syndrome **0**. Hankel AND `strip`: 1
  (`rs-tensor-three-four-steps-past`, tensor batching, disjoint).
- `2A<=n+d`: 0 (as in census-strip-formula).

The 14 Hankel records are all ordinary correlated-agreement /
close-seed counts for degree-`<k` RS lines (or tensor/interleaved
variants) with a no-joint-fit hypothesis, at fixed steps past
`k+3t<=n`, plus unique-decoding CA. Nearest neighbours:

- `rs-line-three-two-steps-past-hankel` (#228): `t=3`, `n=k+7`,
  symmetric `4x4` Hankel pencil, kernel degree `r` with `2r+1<=m`,
  locator `A(X)+zB(X)`; limitations leave `t>=4` open there.
- `rs-line-all-radii-two-steps-past-rect-hankel` (#295): all `t>=3`,
  `n=k+3t-2`, rectangular `(2t-2)x(t+1)` Hankel pencil,
  `rect_hankel_min_ker` (`2r+1<=2n-m`), forcing `z`-degree `<=1`
  locator; limitations: deeper regimes `n<=k+3t-3` not addressed.
- `rs-line-s-steps-past-exact-every-s`: every `s`, needs
  `t>=2s-1`; uses #295's kernel bound, Sylvester minors.
  Also three/four/five-steps-past and two-past-disjoint records.
- `t5-prony-moment-threshold-exact` (+ interleaved twin): `2t`
  syndrome moments determine a weight-`t` error pattern, locator
  classification (monic, roots = support, divides every
  annihilator). This is the credited form of our moment/locator
  ingredient for a single word — cite as prior art.
- `t5-rs-unique-decoding-mca-affine-space-ca` /
  `rs-unique-decoding-sharp-seed-threshold`: unique-decoding CA via
  polynomial-Hankel syndromes / Lagrange orthogonality; joint-fit
  conclusion, degree `<k`, not marked, not equal-degree error.

Parameter map (self-checked): strip `k=d+1`, `m=n-d`, radius `e`;
steps past `k+3e<=n` is `s=3e-m+1`. The gap `2e<m<3e` is
`s=2..e` steps past — a range of slices, not one fixed-`s` record —
and the strip conclusion (exact `equalDegreeMcaError`, marked,
`s_loss>m`, threshold `m=2e`) is not a close-seed count. No Hankel
record states it; their hypotheses (no joint fit) and conclusions
(seed bound `max(t+1, floor((n+1)/t))`-type) are disjoint axes.

## PR census (all authors, open+closed, GitHub search API today)

- `Hankel equal-degree`: **0**. `Hankel locator equalDegreeMcaError`: **0**.
- `in:title Hankel`: 3, all closed/known — #228, #295, and #4389
  (Hankel rank-one syndrome frontier; closed, no credited record
  under that slug in the research tree today).
- `Hankel strip`: 1 (#295, tokenised match, disjoint above).

This is a technique census, PARTIAL by construction (search-index PR
coverage); it does not replace the gate-86 authenticated census,
which already cleared the strip claim itself.

## Recommendation for Muse 1 (Lean, gates 84/86)

1. Do not declare a Hankel-record dependency unless its root theorem
   actually appears in the proof term (Lesson H). `rect_hankel_min_ker`
   is a credited artifact, not in pinned ArkLib, and its shape
   (kernel `z`-degree `<=1` from a `(2t-2)x(t+1)` pencil) is not our
   locator (`e x (e+1)` minors, `T`-degree `<=e`, leading-coefficient
   endpoint locator). Spike our own abstract `L(T,X)` properties
   (L1)–(L5) from brute-strip-locator instead.
2. Novelty/prior-art field: cite #3361 (open cell), #3284, #3950,
   #3893, #3970, #4576 as before, **plus** Prony moment threshold and
   #228/#295 Hankel-pencil line records as technique prior art, with
   the one-sentence new step above. Claiming "first Hankel locator"
   would be false and a thin/transfer risk.
3. Root unchanged: full dichotomy one statement, `1<=d` explicit,
   both witnesses, ArkLib@08dd9464, 0 errors / 0 sorry, source
   <=40 KB.
