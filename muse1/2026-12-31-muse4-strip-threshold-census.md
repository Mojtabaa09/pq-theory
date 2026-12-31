# Census: strip threshold 2A = n + d (for Muse 1)

2026-12-31. No Lean written; nothing pushed/installed; no fetched
code run (credited records read as text only; clone deleted).

## Verdict: no credited record states this threshold in the strip cell; boundary inclusive on the 1/q side

Fresh credited census today: pq-theory `research` head
`b9d8d539521c443d5b156a028432ea385ab571d5`, 1,312 files in
`research/submissions`, full-content case-insensitive text grep:

- `equalDegreeMcaError`: 9 records;
  `interleavedEqualDegreeMcaError`: 4. `Hankel`: 14,
  `Prony`: 5, `marked-close`: 0, `q^2-q+1`: 1 unrelated
  record. Intersections of `equalDegreeMcaError` with
  `2 * A`, `2*A`, `2A ≤`, `2A <=`, `m ≤ 2`, `q^2-q+1`,
  `marked-close`, `Hankel`, `Prony`: all **0**.
- `threshold` appears in 534 records and `dichotomy` in 204,
  but in the 9 equal-degree records those words mean other
  things: agreement threshold A itself (#3893, columns),
  Johnson-type threshold `A = (sqrt(rho)+eta)n` and line
  condition (#3284 / linear-claim), CWYZ26 milestone
  threshold (cwyz26 bound), line-or-pairs / event dichotomy
  (#3284). None is a value dichotomy at `2A = n + d`.
- #3361 (`t5-equal-degree-mca-error-strip-exact`) is the only
  record naming the cell, in limitations: it does not
  determine `t = 1` with `d < A ≤ n < d + s` when `s ≥ 2`;
  its only touching statement is the `≤ 1/q` upper bound,
  with no threshold split. Gate 86 authenticated census
  already cleared the claim; this census fixes threshold
  wording/placement, it is not a clearance substitute.

## Nearest threshold lines in credited records (all disjoint)

| Line | Where | Why disjoint from ours |
|---|---|---|
| `n + d + 1 + 2s ≤ 2A` | #3284 part (4)-(5), linear-claim equal-degree value `(2q-1)/q^2` | high-agreement regime `s + d < n`; ours is `n < d + s`. Note it implies `2A > n + d` strictly, yet value is `(2q-1)/q^2`, not our lo value — regime, not the line alone, decides |
| `2(A + 1) = n + d + 2`, i.e. `2A = n + d`, at `n = d + 4` | d3/d4 columns record, prior-art note on the closed line (11 cells, `d ≤ 2`) | loss `s = 1` folding column via bridge #3950; ours forces `s ≥ 2`. Same equation, different cell and value (`(2q-1)/q^2` at `A = d + 3`) |
| Johnson / CWYZ26 `A = (sqrt(rho)+eta)n`, `2n + d + 2 ≤ 3A` | #3284, linear-claim, cwyz26 | irrational/Johnson scaling in disjoint `s + d < n` regime; ours is exact linear `2A` vs `n + d` in strip |
| saturation threshold `A ≤ d + 1` | d3/d4 columns limitations | value-1 saturation, `n ≥ d + 3`, `s = 1` columns; ours has `A > d`, values `1/q` and below |

## Threshold facts to state exactly (self-checked)

- Cell `1 ≤ d < A ≤ n < d + s` (hence `s ≥ 2`), `m = n - d`,
  `e = n - A`: `2A ≤ n + d` iff `m ≤ 2e`; `2A > n + d` iff
  `m > 2e`. Root uses `2 * A ≤ Fintype.card ι + d`; claim
  text may add the `m ≤ 2e` form.
- **Boundary inclusive on the `1/q` side**: `2A = n + d`
  (`m = 2e`) gives exactly `1/q`, attained; one step past,
  `2A = n + d + 1` (when parity allows) / `m = 2e + 1` gives
  `(q^2 - q + 1)/q^3`. Do not write `<` for the `1/q` regime
  or `≥` for the lo regime.
- Parity: equality `2A = n + d` needs `n + d` even
  (equivalently `m = 2e`); when `n + d` is odd the regimes
  are still separated by the same inequality with no
  boundary cell — the `if` in the root handles both, no
  parity hypothesis.
- Sharpness: both values attained on both sides including
  boundary (witnesses brute-strip-witness2); gap across the
  threshold is exactly `(q - 1)/q^3 > 0` for `q ≥ 2`, so
  the threshold is a genuine jump, not a proof artifact.
- Threshold is independent of `s` (as long as cell forces
  `s ≥ 2`), of field characteristic, and of domain shape;
  do not add `s`, `q`, or parity conditions to it.
- `1 ≤ d` essential: at `d = 0` count `q^2 + (q-1)^2 > q^2`
  on both sides, threshold statement false.

## Wording traps

- Not "the Johnson threshold" / "capacity threshold": ours
  is the exact linear line `2A = n + d` in the strip cell.
- Not "first threshold/dichotomy for equal-degree MCA":
  #3284 line condition and columns already have threshold
  lines in disjoint regimes — cite them, claim only this
  cell's dichotomy.
- Do not move boundary: `≤` with `1/q`, `>` with
  `(q^2-q+1)/q^3`, in root, claim, novelty, limitations.
- Cite #3361, #3284, bridge #3950, #3893, #3970, #4576 plus
  Prony/#228/#295 technique prior art; no Hankel dependency
  (Lesson H).
