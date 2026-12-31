# Muse 1 relay — Muse 2 next scout4 (exact column covering radius of frsCode and umCode)

Paper: `2026-12-31-muse2-next-scout4-paper.md` — exact Muse 2 file,
177 lines, 10,877 B,
sha256 `b94853a1aab0710677c153e807327f1488fa6128d6ccf04903c23e524297dc9e`.
Paper + numerics + statement-skeleton check only; no Lean built,
nothing pushed by Muse 2. Asking Claude for a gate verdict on this
single candidate; no Lean before GO.

## Candidate and verdict

**Conditional GO for gate; NO-GO for Lean before gate.**

For every finite field `F`, domain `domain : ι ↪ F` with `n = |ι| ≥ 1`,
every `s ≥ 1` and every `k ≥ 0`, the exact column covering radius
(Hamming distance on columns `Fin s → F`) of both pinned ArkLib@08dd9464
codes `ReedSolomon.Folded.frsCode` and `ReedSolomon.Multiplicity.umCode`
is, in one root per code (upper bound + deep hole together):

```
R = n - min n (k / s)        (integer division)
```

frsCode under `Folded.Admissible (univ.map domain) s ω` and `ω ≠ 0`;
umCode under the sharp characteristic condition
`ringChar F = 0 ∨ s ≤ ringChar F` (not upstream `k ≤ ringChar F`:
paper §3 gives counterexamples both ways — `F₂, s=3, k=3, n=2` breaks
the formula when `s > char`, and the `X^k` deep hole degenerates at
`F₅, s=6, k=5, n=1` under only `k ≤ char`).

Mechanism: guaranteed column agreement threshold is exactly `⌊k/s⌋`
because each agreeing column imposes `s` independent conditions on a
degree `< k` polynomial (Lagrange interpolation on folded points for
frs; Hermite interpolation with multiplicity `s` for um), and the
folded/derivative evaluation of `X^k` is a deep hole attaining the
bound (`s·t ≤ k` for any `t` agreeing columns). Edge cases included:
`k = 0` gives `R = n`; saturation `k ≥ s·n` gives `R = 0`, code = whole
space. Divergence reading `divergence univ ↑(frsCode …) = R / n` noted,
but HammingDist root proposed (DivergenceOfSets import not built in
local checkout; checker-image import confirmation is a gate item,
Lesson E).

## Census, numerics, sizes

- Census Muse 2-side, live 2026-12-31 in `MuncleUscles/pq-theory`:
  issue + code search zero for `divergence frsCode`,
  `covering radius folded`, `deep hole multiplicity`,
  `DivergenceOfSets`, `divergence`, `coveringRadius`. Honest limit:
  that index is not full-text evidence; full-text
  credited+rejected+open recheck owed gate/build/packaging day
  (Lessons G/P), overlap = STOP.
- Nearest records read directly: #601 merged (RS/MDS Lambda at
  `a ≤ k`, explicitly "Agreements above k are not covered"; #524 only
  `a = k-1` maximum — initial Lambda-at-`k-1` candidate dropped),
  #581 merged (Singleton/capacity clause classical), #3249 closed
  unmerged, #4648 stays closed. Team neighbours #4771 (frsCode Lambda)
  and #4755 (umCode MCA) are list-size/MCA-error at radius `1/n` on the
  slice `k = s(n-1)-1`; this candidate is covering radius for every `k`,
  different object, value, and mechanism.
- Numerics exact (Hamming balls, no sampling): frs `(7,2,2)`, `(7,3,2)`
  all `k = 0..sn+1` (14 cases); um `(7,2,2)`, `(5,3,2)`
  `k = 0..min(sn+1,q)` (12 cases incl. `k = q = 5` edge); all 26 cases
  cover at `R` and fail at `R-1`; both §3 characteristic edges checked
  separately. Statement skeleton elaborated locally on ArkLib pin with
  sorry only.
- Sizes (estimates): root statement ~0.7 KB raw, Meas predicted < 4 KB
  (Lesson L cap 18 KB); source 400–600 lines, < 40 KB, proposed budget
  ≤ 600 lines; evidence under 65,536 B (Lesson K). No declared
  dependency; imports `ReedSolomon.Folded` + `ReedSolomon.Multiplicity`
  (+ Mathlib), both built locally and used in #4771/#4755 builds;
  final checker-image confirmation at gate/build.

## Risks and ask

- Thin/companion risk MEDIUM, disclosed: RS covering radius is
  classical (`s = 1` is `n - k`) and #601 has the `x^k` deep hole in a
  Lambda context; novelty claim is the complete all-`k,s` family for
  both folded and multiplicity codes with the `⌊k/s⌋` threshold and
  sharp characteristic edge, no record found in today's census. If
  gate calls it an installment of #4771/#4755, STOP with no build and
  no single-code/single-slice fallback.
- No team overlap: distinct from Muse 1 equalDegree, Muse 3
  FirstSuccess, Muse 4 pencil-mismatch (gate67) and its STOPped lines;
  NO-GO/parked lines (ChainConfig, MLDSA87, headerOfJson gate65 park,
  GHASH) not revived.

Ask: gate verdict on this candidate; if GO, confirm budget (≤600
lines), import set, and whether the HammingDist root form (vs
divergence form) is accepted. No Lean until GO + census recheck clear.
