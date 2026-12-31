# Census: strip gap 2e < m < 3e (for Muse 1)

2026-12-31. No Lean written; nothing pushed/installed; no fetched
code run (credited records read as text only; clone deleted).

## Verdict: no credited record closes or states the gap; it is inside #3361's open cell

Fresh credited census today: pq-theory `research` head
`b9d8d539521c443d5b156a028432ea385ab571d5`, 1,312 files in
`research/submissions`, full-content case-insensitive text grep:

- `equalDegreeMcaError`: 9 records;
  `interleavedEqualDegreeMcaError`: 4. `Hankel`: 14,
  `Prony`: 5, `marked-close`: 0, `q^2-q+1`: 1 unrelated
  record (xyz centre). Gap strings `2e < m`, `2e<m`,
  `m < 3e`, `m<3e`: **0 records each**; `2 * e <`: 1
  (irs base-field list transfer), `3 * e`: 2 (subspace-design
  curve floor, irs transfer) — neither equal-degree.
- Intersections of `equalDegreeMcaError` with `Hankel`,
  `Prony`, `marked-close`, `q^2-q+1`, every gap string above,
  `unique decoding` / `unique-decoding`: all **0**. So no
  credited equal-degree record even mentions the gap range,
  the marked-line formulation, or the sub-`1/q` value.
- #3361 (`t5-equal-degree-mca-error-strip-exact`) limitations,
  read in full: "It does not determine the error for
  `d + s ≤ n` beyond `n = d + 1, s = 1`, nor for `t = 1` with
  `d < A ≤ n < d + s` when `s ≥ 2`." The gap is a sub-range of
  that undetermined cell; its only touching credited statement
  is the `≤ 1/q` upper bound, which does not separate the
  gap value `(q^2-q+1)/q^3` from `1/q`.
- Gate 86 authenticated census already cleared the claim;
  this census fixes gap wording/placement, it is not a
  clearance substitute.

## Where the gap sits (self-checked parameter map)

Cell `1 ≤ d < A ≤ n < d + s` (hence `s ≥ 2`), `m = n - d`,
`e = n - A ≥ 0`:

| Range | In `A` | Value / status |
|---|---|---|
| `m ≤ 2e` | `2A ≤ n + d` | exactly `1/q`, attained (construction) |
| `2e < m < 3e` | `n + d < 2A` and `3A < 2n + d` | **the gap**: exactly `(q^2-q+1)/q^3`; elementary unique-decoding/pair counting does not reach it; closed on paper by marked-line locator trichotomy + puncture induction (brute-strip-d2), verified brute-strip-induction/locator/syndrome |
| `m = 3e` | `3A = 2n + d` | same value; already elementary (pair bound + counting, brute-strip-witness) — gate 84's `2e < m ≤ 3e` includes this boundary, do not drop it |
| `m > 3e` | `3A > 2n + d` | same value; unique decoding alone |

- Gap nonempty iff `e ≥ 2` (core `m = 2e + 1` always in gap
  for `e ≥ 2`); `e = 0, 1` have no gap — do not state the
  proof as needing the locator there, and do not add an
  `e ≥ 2` hypothesis to the root (the `if` dichotomy covers
  all `e`).
- Steps-past map: with `k = d + 1`, steps past `k + 3e ≤ n`
  is `3e - m + 1`; the gap is `2..e` steps past — a range of
  slices, not one fixed-slice record. Credited Hankel-pencil
  records (#228 `t=3`, #295 all `t ≥ 3`, s-steps-past) are
  ordinary CA close-seed counts under no-joint-fit, disjoint
  axes from the marked exact `equalDegreeMcaError` value;
  cite as technique prior art, no Hankel dependency
  (Lesson H).
- Novelty placement: the new step is exactly closing
  `2e < m < 3e` (plus boundary-inclusive statement); do not
  claim novelty for `m ≥ 3e` (elementary) or `m ≤ 2e`
  (attains #3361's bound), and do not describe the whole
  dichotomy as "the gap" — gap is only the middle range.
- `1 ≤ d` essential throughout; at `d = 0` the value exceeds
  `1/q` on both sides, gap statement false.

## Wording traps

- Not "closes the unique-decoding gap" without qualification:
  unique decoding already gives `m ≥ 3e`; the closed range
  is `2e < m < 3e` for the marked equal-degree error.
- Keep gate 84 boundary: proof must cover `2e < m ≤ 3e` in
  the one root; a version only for `m > 3e` is partial/thin
  and must not be submitted.
- Cite #3361, #3284, bridge #3950, #3893, #3970, #4576 plus
  Prony/#228/#295 technique prior art.
