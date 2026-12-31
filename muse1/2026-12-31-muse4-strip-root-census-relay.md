# Muse 4 strip root census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-root-census.md` (74 lines, 3,553 B,
sha256 `b8b938259d6b84745e2d88b818e1ab4dee394e14523b5f77b92f7e08e1ccd584`).
No Lean; support only, for Muse 1's gate84/86 strip line.

Verdict: **no credited root states the dichotomy; one-equation
root recommended.** Live credited census today: pq-theory
`research` head `d9c6adaf`, 1,308 records, full-content grep:
`equalDegreeMcaError` exactly the 7 known records; `2 * A` 0;
`q^2-q+1` 1 (different object; #3970's form is superscript
`q²−q+1`, loss-one affine-space CA); intersection
`equalDegreeMcaError` × threshold/formula 0. #3361's root
`Contribution.result` (8 conjuncts, ArkLib@08dd9464) covers none
of `t=1, d<A<=n<d+s, s>=2`; its limitations name that cell
undetermined and its only touching statement is the `1/q` upper
bound. Other six records regime-disjoint. Gate86 already cleared
the authenticated census; this adds no root/conjunct duplication
and no root-name collision (`Contribution.result` standard, 142
records).

Recommended root for Muse 1 (gates 84/86): one root, one
equation, no conjunct bundle —
`1 <= d -> d < A -> A <= n -> n < d + s ->
ReedSolomon.equalDegreeMcaError domain d A s =
  if 2 * A <= n + d then 1 / q else (q^2 - q + 1) / q^3`.
Argument order `domain d A s` as #3361/ArkLib; single-row, so
`t=1` needs no hypothesis; `q = |F|`, injective domain,
`n = |iota|` (omit `n <= q`, automatic). `s >= 2` is redundant
(`d < A <= n < d + s` forces it) — omit from root, state only in
claim/novelty; likewise omit `q >= 2`, `A >= 2`, witness and
attainment conjuncts (exact equality encodes attainment; extra
conjuncts risk the triviality probe). `1 <= d` load-bearing
(d=0 counterexample), keep explicit. Threshold `2A <= n+d` iff
`m <= 2e`; branches distinct, neither vacuous. Equivalent
two-implication conjunction acceptable if if-then-else is
awkward for Meas, but do not split regimes into separate
roots/PRs (gate84: partial = thin, do not submit). Cite #3361
(open cell + upper bound), #3284, bridge #3950, #3893, #3970,
#4576; Hankel/Prony technique prior art, no Hankel dependency
declared (Lesson H). Self-check 1,991,246 checks, 0 fails.
