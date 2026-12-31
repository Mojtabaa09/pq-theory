# Muse 4 strip witness census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-witness-census.md` (114 lines, 5,738 B,
sha256 `2237b1254603d6036bb6481169fb51610591530fc2cf7b7bad8844f4922dd956`).
No Lean by Muse 4; support only, for Muse 1's gate84/86 strip line.

Verdict: **no credited witness attains either strip value in the
cell.** Fresh credited census today: pq-theory `research` head
`3d3e883c81ebbd00552839fbccae873bc915adfb`, 1,312 submission files,
full-content case-insensitive grep: `equalDegreeMcaError` 9 records,
`interleavedEqualDegreeMcaError` 4. Witness vocabulary is not absent
from the equal-degree records (`witness` 7 of 9, `attain` 6), but
every occurrence is in a disjoint regime or is the other meaning of
"witness"; intersections with `X^d`, `monomial`, `piecewise`,
`equality case`, `marked-close`, `q^2-q+1` are all 0. None attains
`1/q` at `2A <= n+d` or `(q^2-q+1)/q^3` at `2A > n+d` inside
`t=1, 1<=d<A<=n<d+s, s>=2`. Gate86 authenticated census already
cleared the claim; this census fixes witness wording/placement, it
is not a clearance substitute.

Terminology trap: in the credited records / ArkLib definition a
"witness pair" is the degree-`<d` explaining pair `(F0,G0)` whose
loss defines exceptionality, not an extremal instance. Our
attainment witnesses are the word pair `(f,g)` itself; in
claim/novelty text say "attaining instance / extremal word pair",
never bare "witness pair". #3361 (the only `explicit witness` hit
among the 9) attains its values at `n<d`, `A<=d`, `t>=2`, `s=0`
cliff and boundary `n=d+1,s=1`; in our cell it gives only the
`<=1/q` upper bound, limitations leaving the cell undetermined.
Its `1/q` attainment at `A<=d` / `t>=2` must not be cited as
attaining our `2A<=n+d` value. Other attainment neighbours
(#3284, linear-claim, loss-one bound, rational-pair, d3/d4 columns
and bridge, interleaved-linear) are all disjoint.

Witness facts fixed for Muse 1 (self-checked, brute-strip-witness3):
cell `1<=d<A<=n<d+s` (hence `s>=2`), `m=n-d`, `e=n-A`, exceptional
count `q*I(g)+(q-1)*N1`.

- Lower regime `m>2e` (`2A>n+d`), value `(q^2-q+1)/q^3`: cheapest
  attainment any degree-exactly-`d` polynomial pair (e.g. `f=g=X^d`),
  profile `(I,N1)=(1,q-1)`, unique bad `lam=-lead(P)/lead(Q)`, no
  domain-dependent construction. Degree classification sharp:
  `deg P<d, deg Q=d` also attains; `deg P=d, deg Q<d` gives
  `q^2-q` (one below, the `q*I(g)` asymmetry); both `<d` gives 0.
  Do not symmetrise `f`/`g` in the attainment proof.
- Upper regime `m<=2e` (`2A<=n+d`), value `1/q`: piecewise `T/Tg`
  construction (agreement sets with `|T cap Tg|=max(0,2A-n)<=d`,
  degree-`d` `Q` vanishing on the intersection, `g=0` on `T`,
  `g=Q` on `Tg\T`), profile `(I,N1)=(1,q)`, count `q^2`. Sharpness:
  at `m=2e+1`, `min|T cap Tg|=d+1` and no degree-`d` `Q` vanishes
  on `d+1` points, so the pattern provably cannot attain past the
  threshold, matching the drop `(q-1)/q^3`. Boundary `2A=n+d`
  belongs to this regime.
- No extremal classification: exhaustive maxima force only the
  profile `(I,N1)`; maximisers are far from unique (48,500 of
  390,625 pairs in one small cell, mostly non-polynomial).
  Limitations must not claim uniqueness or classify extremal pairs;
  exact equality in the one-equation root already encodes
  attainment, so no witness/attainment conjunct in the root
  (triviality-probe risk).
- `1<=d` essential for both witnesses (at `d=0` the dichotomy is
  false, count `q^2+(q-1)^2>q^2`); value independent of `s>m` and
  of domain shape (affine transport); keep `s>=2` in claim text
  only.
- Novelty placement: witnesses are attainment machinery for the
  dichotomy in #3361's open cell, not a separate claim; do not
  claim first explicit witness / first attained equal-degree value
  (#3361 already has both, disjoint regimes), and do not split
  regimes (gate84: one root, both values attained inside it).
  Cite #3361, #3284, bridge #3950, #3893, #3970, #4576 plus
  Prony/#228/#295 technique prior art; no Hankel dependency
  (Lesson H).
