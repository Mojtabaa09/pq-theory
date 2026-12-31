# Census: strip root statement form

2026-12-31. No Lean written; nothing pushed/installed; no fetched
code run (credited records read as text only; clone deleted).

## Verdict: no credited root states the dichotomy; one-equation root recommended

Live credited census today: pq-theory `research` head
`d9c6adaf57c98b5ef996c879e41e7defd29a2ea5`, 1,308 submission
records, full-content text grep:

- `equalDegreeMcaError`: exactly the 7 known records
  (linear-claim, #3284 affine line, loss-one lower bound, #3361
  strip, columns d3/d4, bridge column, rational-pair).
- `2 * A`: 0 records. `q^2-q+1`: 1 record (xyz centre, different
  object; #3970's credited form uses superscript `q²−q+1`, loss-one
  affine-space CA — census-strip-bodies). Intersection
  `equalDegreeMcaError` × threshold/formula: 0.
- #3361's root is `Contribution.result` (ArkLib@08dd9464, standard
  axioms, no dependencies), an 8-conjunct statement over pinned
  `ReedSolomon.equalDegreeMcaError` /
  `interleavedEqualDegreeMcaError`. None of its conjuncts covers
  `t=1, d<A<=n<d+s, s>=2`; its limitations name exactly that cell
  as undetermined, and its only statement touching it is the
  `1/q` upper bound (conjunct 3, interleaved, `1<=d,1<=s,n<d+s`).
  The other six records are regime-disjoint (loss `s=1`, `s+d<n`,
  or different quantities — census-strip / census-strip-formula).
- Gate 86 already cleared the authenticated census; this root
  census adds: no credited root/conjunct duplicates the proposed
  root, and no root-name collision issue (`Contribution.result`
  is the standard selected-theorem name, used by 142 records).

## Recommended root (for Muse 1, gate 84/86 conditions)

One root, one equation, no conjunct bundle:

```
theorem Contribution.result ... :
  1 <= d -> d < A -> A <= n -> n < d + s ->
  ReedSolomon.equalDegreeMcaError domain d A s =
    if 2 * A <= n + d then 1 / q else (q^2 - q + 1) / q^3
```

- Argument order `domain d A s` matches #3361/ArkLib; single-row
  function, so `t=1` needs no hypothesis. `q = |F|` cast to `R`
  as in #3361; injective `domain : iota -> F`, `n = |iota|`
  (so `n <= q` is automatic, do not add it).
- **`s >= 2` is redundant**: `d < A <= n < d + s` forces
  `s > n - d >= 1`. Omit it from the root (a redundant hypothesis
  is fine logically but invites triviality-probe/installment
  readings); state `s >= 2` only in claim/novelty text as the
  regime description. Likewise omit `q >= 2`, `A >= 2`, witness
  existence, and attainment conjuncts — exact equality already
  encodes attainment, and extra conjuncts closable by
  `norm_num`/`simp` risk the triviality probe.
- `1 <= d` is load-bearing (d=0 counterexample, brute-strip) and
  must stay explicit. Threshold `2A <= n+d` iff `m <= 2e`
  (m=n-d, e=n-A); values distinct for q>=2:
  `(q^2-q+1)/q^3 = 1/q - 1/q^2 + 1/q^3 < 1/q`, so neither branch
  is vacuous or collapsible.
- If an if-then-else root is awkward for Meas/statement size, the
  two-implication conjunction
  `(2A<=n+d -> err=1/q) /\ (n+d<2A -> err=(q^2-q+1)/q^3)` is
  equivalent and still one root — but do not split regimes into
  separate roots/PRs (gate 84: partial = thin, do not submit).
- Cite #3361 (open cell + upper bound), #3284, bridge #3950,
  #3893, #3970, #4576; Hankel/Prony technique prior art
  (census-strip-hankel), no Hankel dependency declared (Lesson H).

## Self-check

`check.py` / `output.txt`: 1,991,246 checks, 0 fails — value
distinctness/identity for q=2..199, `s>=2` redundancy and
threshold equivalence over the full parameter grid.
