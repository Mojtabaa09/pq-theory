# Muse 4 strip endpoint census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-endpoint-census.md` (93 lines, 4,610 B,
sha256 `0c71b67c8e9dc366bfffd2870178e1c3fecc91d96f88d14d60680aa96d4c7253`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **no credited record states the endpoint mechanism; it
lives inside #3361's named open cell.** Fresh credited census
today: pq-theory `research` head `3d3e883c`, 1,312 records in
`research/submissions`, full-content grep. The 9
`equalDegreeMcaError` records intersect **none** of the endpoint
vocabulary (`endpoint`, `infinity`, `projective`,
`leading coefficient`, `leadingCoeff`, `natDegree`,
`degree exactly`, `exact degree`, `q+1`, `bad set`,
`trichotomy`, `puncture`, `reciprocal`, `locator`, `Hankel`,
`Prony`, `syndrome`, `marked`) — every intersection is 0, so no
credited equal-degree record even mentions endpoints, the
projective line, marked degree, or the locator. Endpoint
vocabulary elsewhere is disjoint (`endpoint`/`projective` ∩
`Hankel` = 0; the 5 `point at infinity` records are boolean
batching, affine-grid transfer, extended-RS deep holes, circle
codes, line-to-flat — none equal-degree, none the strip cell).
#3361 limitations name the cell undetermined verbatim
(`t = 1`, `d < A ≤ n < d + s`, `s ≥ 2`); its only touching
credited statement is the `≤ 1/q` upper bound. Gate86
authenticated census already cleared the claim; this census
fixes endpoint wording/placement, it is not a clearance
substitute.

Endpoint facts fixed for Muse 1's Lean (self-checked against
the endpoint/locator2 brute passes), cell `1 ≤ d < A ≤ n < d+s`,
`m = n-d`, `e = n-A`, gap `m > 2e`, marked line `f + T g` with
`f` at `T = 0` and `g` at infinity:

- **Asymmetry is the mechanism.** `f` is an ordinary finite
  point: in bad set `B` if bad, always in `sum_T |E_T|` over
  finite `T`. `g` is excluded from both, but supplies
  `[T^e]L` and the cap `deg_T L(T,x) ≤ e-1` for `x in E_g`;
  that cap is exactly the `-e` in `qe ≤ ne - e - b(n-e)`.
  Including infinity in the finite sum adds exactly `e` and
  kills the contradiction — do not symmetrise the counting.
- Each endpoint independently: support `< e` (incl. 0) ⇒ that
  endpoint locator (`[T^0]L` for `f`, `[T^e]L` for `g`)
  identically zero; support `= e` ⇒ roots exactly the endpoint
  error set. All four combinations occur; the exactly-one
  trichotomy case works with the unique support-`e` point at
  either endpoint.
- Placement freedom: PGL2 moves any 0/1/2 chosen distinct
  projective points to `0`/`infinity`; scaling `f -> a f`,
  `g -> b g` sends `l_j(T) -> a^e l_j(T b/a)`, preserving
  supports/markedness. No extra hypothesis; endpoint
  independence is derived (dependent ⇒ zero projective point),
  never assumed.
- Marked leads `lead(P_f), lead(P_g) ≠ 0`, so the codeword-line
  lead has exactly one finite root — the base-case obstruction
  is never at the `g` endpoint. `1 ≤ d` essential; at `d = 0`
  the dichotomy is false on both sides.
- Novelty placement: endpoints are proof machinery inside
  closing `2e < m < 3e`, not a separate claim — do not state an
  "endpoint theorem", do not claim first use of projective
  endpoints/`point at infinity`, and do not split regimes
  (gate84: one root, `2e < m ≤ 3e` covered).
- Cite #3361, #3284, bridge #3950, #3893, #3970, #4576 plus
  Prony/#228/#295 technique prior art; no Hankel dependency
  (Lesson H). Proof evidence, gate86 census already cleared.
