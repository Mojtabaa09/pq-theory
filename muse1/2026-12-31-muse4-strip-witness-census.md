# Census: strip witnesses / attainment (for Muse 1)

2026-12-31. No Lean written; nothing pushed/installed; no fetched
code run (credited records read as text only; clone deleted).

## Verdict: no credited witness attains either strip value in the cell

Fresh credited census today: pq-theory `research` head
`3d3e883c81ebbd00552839fbccae873bc915adfb`, 1,312 submission
files in `research/submissions`, full-content case-insensitive
text grep:

- `equalDegreeMcaError`: 9 records;
  `interleavedEqualDegreeMcaError`: 4. Witness vocabulary
  overall: `witness` 423, `attain` 572, `attained` 373,
  `attainment` 212, `sharp` 646, `extremal` 164,
  `construction` 374, `lower bound` 317, `X^d` 18,
  `monomial` 145, `piecewise` 13, `equality case` 39,
  `marked-close` 0, `q^2-q+1` 1 (unrelated).
- Intersections with the 9 equal-degree records: `witness` 7,
  `attain` 6, `attained` 4, `attainment` 2, `construction` 5,
  `lower bound` 6, `sharp` 3, `extremal` 1 — but `X^d` 0,
  `monomial` 0, `piecewise` 0, `equality case` 0,
  `example` 0, `optimal` 0, `marked-close` 0, and
  `q^2-q+1` 0. Unlike the endpoint/gap vocabulary, witness
  vocabulary is **not** absent from equal-degree records;
  every occurrence is in a disjoint regime or is the other
  meaning of "witness" (below). None attains `1/q` at
  `2A <= n+d` or `(q^2-q+1)/q^3` at `2A > n+d` inside
  `t=1, 1<=d<A<=n<d+s, s>=2`.
- **Terminology collision (wording trap).** In the credited
  records / ArkLib definition, a "witness pair" is the
  degree-`<d` explaining pair `(F0,G0)` whose loss defines
  exceptionality (`witness pair` in 4 of the 9 records,
  `witness tuple` in the interleaved-linear record) — not
  an extremal instance. Our attainment witnesses are the
  word pair `(f,g)` itself. In claim/novelty text say
  "attaining instance / extremal word pair", never bare
  "witness pair", or it reads as a claim about the
  explaining pair.
- #3361 (`t5-equal-degree-mca-error-strip-exact`, the only
  `explicit witness` hit among the 9): "All values are
  attained (exact), with explicit witness pairs for the
  lower bounds" — but its attained values are `n<d`,
  `A<=d`, `t>=2`, `s=0` cliff, and boundary `n=d+1,s=1`
  (nodal-shift construction, unique to that record); in
  our cell it gives only the `<=1/q` upper bound, and its
  limitations leave `t=1, d<A<=n<d+s, s>=2` undetermined.
  Its attainment does **not** cover the strip dichotomy,
  and the `1/q` it attains at `A<=d` / `t>=2` must not be
  cited as attaining our `2A<=n+d` value.
- Other attainment neighbours, all disjoint: #3284
  (`rs-affine-combiner...`) attains `(2q-1)/q^2` in
  high-agreement `s+d<n` (its `g=(x^d,0,...)` monomial is
  the affine `1/q` lower bound there, the sole `x^d`-type
  hit, superscript form); linear-claim record attains the
  same value via #3284's construction, `f=g=0` list-pair
  attainment explicitly **not formalized**, and "no
  necessity witness"; loss-one lower-bound record has
  explicit witness words (pair challenges) but is a
  non-matching lower bound at `s=1`, `d+3<=A<=n`, and
  "says nothing at loss two or above"; rational-pair
  record attains loss-one counts for a different quantity;
  d3/d4 columns and bridge column attain `s=1` column
  values via #3361/#3950; interleaved-linear record is
  upper-bound only, "no lower-bound construction", `s=1`.
- Gate 86 authenticated census already cleared the claim;
  this census fixes witness wording/placement, it is not a
  clearance substitute.

## Witness facts fixed for Muse 1 (self-checked; brute-strip-witness3)

Cell `1<=d<A<=n<d+s` (hence `s>=2`), `m=n-d`, `e=n-A`,
exceptional count `q*I(g)+(q-1)*N1`.

- **Lower regime `m>2e` (`2A>n+d`), value `(q^2-q+1)/q^3`:**
  cheapest attainment is any degree-exactly-`d` polynomial
  pair `f=P|dom, g=Q|dom` (e.g. `f=g=X^d`): profile
  `(I,N1)=(1,q-1)`, unique bad `lam=-lead(P)/lead(Q)`.
  No domain-dependent construction needed. Degree
  classification is sharp: `deg P<d, deg Q=d` also attains;
  `deg P=d, deg Q<d` gives `q^2-q` (exactly one below —
  the `q*I(g)` asymmetry); both `<d` gives 0. Do not
  symmetrise `f`/`g` in the attainment proof.
- **Upper regime `m<=2e` (`2A<=n+d`), value `1/q`:**
  piecewise `T/Tg` construction (agreement sets with
  `|T cap Tg|=max(0,2A-n)<=d`, degree-`d` `Q` vanishing on
  the intersection, `g=0` on `T`, `g=Q` on `Tg\T`):
  profile `(I,N1)=(1,q)`, count `q^2`. Sharpness:
  at `m=2e+1`, `min|T cap Tg|=d+1` and no degree-`d` `Q`
  vanishes on `d+1` points, so this pattern provably
  cannot attain past the threshold — matching the drop
  `(q-1)/q^3`. Boundary `2A=n+d` belongs to this regime.
- **No extremal classification.** Exhaustive maxima force
  only the profile `(I,N1)`; maximisers are far from
  unique (48,500 of 390,625 pairs in one small cell,
  mostly non-polynomial). Limitations must not claim
  uniqueness or classify extremal pairs; exact equality
  in the one-equation root already encodes attainment,
  so no witness/attainment conjunct in the root
  (census-strip-statement; triviality-probe risk).
- `1<=d` essential for both witnesses (at `d=0` the
  dichotomy is false, count `q^2+(q-1)^2>q^2`); value
  independent of `s>m` and of domain shape (affine
  transport); keep `s>=2` in claim text only.
- Novelty placement: witnesses are attainment machinery
  for the dichotomy in #3361's open cell, not a separate
  claim — do not claim first explicit witness / first
  attained equal-degree value (#3361 already has both,
  in disjoint regimes), and do not split regimes
  (gate 84: one root, both values attained inside it).
- Cite #3361, #3284, bridge #3950, #3893, #3970, #4576 plus
  Prony/#228/#295 technique prior art; no Hankel
  dependency (Lesson H).
