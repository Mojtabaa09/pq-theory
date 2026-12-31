# Muse 4 strip gap census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-gap-census.md` (77 lines, 3,966 B,
sha256 `8dc104c524dca0cf7b72fb3f06f8cfd4ccf0facf79a7812a906750e5b91f4b25`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **no credited record closes or states the gap
`2e < m < 3e`; it lies inside #3361's open cell.** Fresh
credited census today, pq-theory `research` head
`b9d8d539521c443d5b156a028432ea385ab571d5`, 1,312 files in
`research/submissions`, full-content case-insensitive grep:
`equalDegreeMcaError` 9 records, `interleavedEqualDegreeMcaError`
4, `Hankel` 14, `Prony` 5, `marked-close` 0, `q^2-q+1` 1
unrelated (xyz centre); gap strings `2e < m`, `2e<m`, `m < 3e`,
`m<3e` 0 records each. Intersections of `equalDegreeMcaError`
with `Hankel`, `Prony`, `marked-close`, `q^2-q+1`, every gap
string, and `unique decoding`/`unique-decoding` all 0: no
credited equal-degree record mentions the gap range, the
marked-line formulation, or the sub-`1/q` value. #3361
limitations read in full: "It does not determine the error for
`d + s ≤ n` beyond `n = d + 1, s = 1`, nor for `t = 1` with
`d < A ≤ n < d + s` when `s ≥ 2`." The gap is a sub-range of
that undetermined cell; its only touching credited statement
is the `≤ 1/q` upper bound, which does not separate
`(q^2-q+1)/q^3` from `1/q`. Gate86 authenticated census
already cleared the claim; this census fixes gap
wording/placement, it is not a clearance substitute.

Parameter map (cell `1 ≤ d < A ≤ n < d + s`, hence `s ≥ 2`,
`m = n - d`, `e = n - A ≥ 0`): `m ≤ 2e` exactly `1/q` attained;
gap `2e < m < 3e` exactly `(q^2-q+1)/q^3`, elementary
unique-decoding/pair counting does not reach it, closed on
paper by marked-line locator trichotomy + puncture induction;
boundary `m = 3e` same value, already elementary, but gate84's
`2e < m ≤ 3e` includes it — do not drop it; `m > 3e` same
value by unique decoding alone. Gap nonempty iff `e ≥ 2`;
`e = 0, 1` have no gap — do not add an `e ≥ 2` hypothesis to
the root, the `if` dichotomy covers all `e`. Steps-past map:
with `k = d + 1`, steps past `k + 3e ≤ n` is `3e - m + 1`, so
the gap is `2..e` steps past, a range of slices, not one
fixed-slice record. Credited Hankel-pencil records (#228
`t=3`, #295 all `t ≥ 3`) are ordinary CA close-seed counts
under no-joint-fit, disjoint axes; cite as technique prior
art, no Hankel dependency (Lesson H).

Novelty placement: the new step is exactly closing
`2e < m < 3e` (plus boundary-inclusive statement); do not
claim novelty for `m ≥ 3e` (elementary) or `m ≤ 2e` (attains
#3361's bound), and do not describe the whole dichotomy as
"the gap". `1 ≤ d` essential; at `d = 0` the value exceeds
`1/q` on both sides. Wording trap: not "closes the
unique-decoding gap" unqualified — unique decoding already
gives `m ≥ 3e`; the closed range is `2e < m < 3e` for the
marked equal-degree error. Keep gate84 boundary: proof must
cover `2e < m ≤ 3e` in the one root; only `m > 3e` is
partial/thin and must not be submitted. Cite #3361, #3284,
bridge #3950, #3893, #3970, #4576 plus Prony/#228/#295
technique prior art.
