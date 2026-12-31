# Census: strip endpoints (for Muse 1)

2026-12-31. No Lean written; nothing pushed/installed; no fetched
code run (credited records read as text only; clone deleted).

## Verdict: no credited record states the endpoint mechanism; it is inside #3361's open cell

Fresh credited census today: pq-theory `research` head
`3d3e883c81ebbd00552839fbccae873bc915adfb`, 1,312 files in
`research/submissions`, full-content case-insensitive text grep:

- `equalDegreeMcaError`: 9 records;
  `interleavedEqualDegreeMcaError`: 4. Endpoint vocabulary
  overall: `endpoint` 73, `projective` 67, `infinity` 20,
  `point at infinity` 5, `leading coefficient` 27,
  `leadingCoeff` 3, `natDegree` 60, `degree exactly` 23,
  `exact degree` 16, `q+1` 99, `q + 1` 38, `bad set` 16,
  `trichotomy` 21, `puncture` 129, `reciprocal` 44,
  `locator` 83, `Hankel` 14, `Prony` 5, `marked-close` 0.
- Intersections of the 9 `equalDegreeMcaError` records with
  **every** endpoint term above (`endpoint`, `infinity`,
  `projective`, `leading coefficient`, `leadingCoeff`,
  `natDegree`, `degree exactly`, `exact degree`, `q+1`,
  `q + 1`, `bad set`, `trichotomy`, `puncture`, `reciprocal`,
  `locator`, `Hankel`, `Prony`, `syndrome`, `marked`): all
  **0**. No credited equal-degree record even mentions
  endpoints, the projective line, marked degree, or the
  locator — the whole endpoint apparatus is unclaimed in
  this quantity.
- Endpoint vocabulary elsewhere is disjoint: `endpoint` ∩
  `Hankel` = 0 and `projective` ∩ `Hankel` = 0;
  `endpoint` ∩ `locator` is only 3 records
  (radius-three reciprocal pencils, subfield-linear
  transition, tuple-list Johnson frontier — none
  equal-degree); the 5 `point at infinity` records are
  boolean batching, affine-grid projective transfer,
  extended-RS deep holes, circle codes, and line-to-flat
  transfer — none equal-degree, none the strip cell.
- #3361 (`t5-equal-degree-mca-error-strip-exact`)
  limitations, read in full: "It does not determine the
  error for `d + s ≤ n` beyond `n = d + 1, s = 1`, nor for
  `t = 1` with `d < A ≤ n < d + s` when `s ≥ 2`. It concerns
  one folding round only and does not bound multi-round
  protocol soundness." The endpoint argument lives inside
  that undetermined cell; its only touching credited
  statement is the `≤ 1/q` upper bound.
- Gate 86 authenticated census already cleared the claim;
  this census fixes endpoint wording/placement, it is not a
  clearance substitute.

## Endpoint facts fixed for Muse 1 (self-checked; brute-strip-endpoint/locator2)

Cell `1 ≤ d < A ≤ n < d + s` (hence `s ≥ 2`), `m = n - d`,
`e = n - A`, gap regime `m > 2e`. Endpoints of the marked
line `f + T g`: `f` at `T = 0` (finite) and `g` at
`T = infinity`.

- **Asymmetry is the mechanism, not a convention slip.**
  `f` is an ordinary finite point: in the bad set `B` if
  bad, always in `sum_T |E_T|` over finite `T`. `g` is
  excluded from both, but supplies `[T^e]L` (locator of `g`
  alone) and the cap `deg_T L(T,x) ≤ e-1` for `x in E_g`;
  that cap is exactly the `-e` in
  `qe ≤ ne - e - b(n-e)`. Including infinity in the finite
  sum would add exactly `e` and kill the contradiction —
  do not symmetrise the counting in Lean.
- **Each endpoint independently:** support `< e` (incl. 0)
  ⇒ that endpoint locator (`[T^0]L` for `f`, `[T^e]L` for
  `g`) identically zero; support `= e` ⇒ roots exactly the
  endpoint error set. All four combinations occur; the
  exactly-one trichotomy case works with the unique
  support-`e` point at either endpoint.
- **Placement freedom:** PGL2 moves any 0/1/2 chosen
  distinct projective points to `0`/`infinity`; scaling
  `f -> a f`, `g -> b g` sends `l_j(T) -> a^e l_j(T b/a)`,
  preserving supports/markedness. No extra hypothesis;
  independence of endpoints is derived (dependent ⇒ zero
  projective point), never assumed.
- **Marked leads:** `lead(P_f), lead(P_g) ≠ 0`, so the
  codeword-line lead has exactly one finite root — the
  base-case obstruction is never at the `g` endpoint.
  `1 ≤ d` essential; at `d = 0` the dichotomy is false on
  both sides.
- Novelty placement: endpoints are proof machinery inside
  closing `2e < m < 3e`, not a separate claim — do not
  state an "endpoint theorem", do not claim first use of
  projective endpoints/`point at infinity` (73/67/5
  credited records use the vocabulary in disjoint
  quantities), and do not split regimes (gate 84: one
  root, `2e < m ≤ 3e` covered).
- Cite #3361, #3284, bridge #3950, #3893, #3970, #4576 plus
  Prony/#228/#295 technique prior art; no Hankel
  dependency (Lesson H).
