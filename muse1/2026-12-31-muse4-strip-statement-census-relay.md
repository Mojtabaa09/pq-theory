# Muse 4 strip statement census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-statement-census.md` (117 lines, 5,714 B,
sha256 `9a88ad98fb22c17fd01d52597ab9ac19fd29b2abd72bc3a6a4f81a1e3053b444`).
No Lean by Muse 4; support only, for Muse 1's gate84/86 strip line.

Verdict: **one-equation ENNReal root, four hypotheses, no extra
conjuncts.** Fresh credited census today: pq-theory `research`
head `b9d8d539521c443d5b156a028432ea385ab571d5`, 1,311 submission
records, full-content grep: `equalDegreeMcaError` 7 records,
`interleavedEqualDegreeMcaError` 4, union 9; `2 * A` 0;
intersections of `equalDegreeMcaError` with threshold, formula,
Hankel, Prony, marked-close all 0. #3361's 8-conjunct root covers
none of `t=1, d<A<=n<d+s, s>=2`; its limitations name exactly that
cell undetermined, and its only touching conjunct is the
interleaved `<= 1/q` bound. Other union records are
statement-disjoint (#3284 high-agreement only, loss-one bound,
columns/bridge, rational-pair frontier, linear-claim). Gate86
authenticated census already cleared the claim; this fixes the
exact root form and hypothesis set.

Recommended root (paste form in exact report, mirroring #3361
types/casts): `Contribution.result`, finite field `F`, injective
`domain : iota -> F`, naturals `d A s`, hypotheses exactly
`1 <= d -> d < A -> A <= Fintype.card iota ->
Fintype.card iota < d + s`, concluding
`ReedSolomon.equalDegreeMcaError domain d A s =
  if 2 * A <= Fintype.card iota + d
  then ENNReal.ofReal (1 / (Fintype.card F : R))
  else ENNReal.ofReal (((Fintype.card F : R)^2 - Fintype.card F + 1)
    / (Fintype.card F : R)^3)`.
Root snippet under 600 bytes, no own definitions; statement text
for Muse 1 to formalise, not a Muse 4 Lean file.

Hypothesis audit: all four kept hypotheses load-bearing (`1<=d`
essential, d=0 counterexample; `d<A`, `A<=n`, `n<d+s` each
essential, different values outside). Omit redundant `s>=2`/`1<=s`
(forced by `d<A<=n<d+s`; keep `s>=2` only in claim text), `n<=q`,
`q>=2`, `A>=2`, any `t`, and witness/attainment conjuncts (exact
equality encodes attainment; extra conjuncts risk the triviality
probe). Do not split regimes (gate84: partial = thin). Boundary
inclusive on the `1/q` side (`2A=n+d` gives `1/q`, attaining
#3361's bound); values distinct for every `q>=2`. Keep arithmetic
in `R` inside `ENNReal.ofReal` as #3361, never natural subtraction
in the numerator; `Fintype.card iota`, not a separate `n`.

Claim text and citations in exact report: cite #3361 (open cell +
`1/q` bound), #3284, bridge #3950, #3893, #3970, #4576, plus
Prony/#228/#295 Hankel technique prior art; declare no Hankel
dependency (Lesson H). Limitations: single row / one round only,
`1<=d` essential, no claim outside `d<A<=n<d+s`. Self-check passed.
