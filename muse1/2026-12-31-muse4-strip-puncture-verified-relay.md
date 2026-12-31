# Muse 4 strip puncture verified relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-puncture-verified.md` (125 lines, 7,251 B,
sha256 `71941ef2f8509450091e43ae68519da0c618be3033d76ef3f1001675ecfc3999`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **both puncture steps verified exactly as used, and they
are different — conflating them is the main formalisation hazard;
650,977 brute checks, 0 fails** (prime fields to GF(19) plus
GF(4)/GF(8)/GF(9)/GF(16)/GF(25), random non-interval domains).
(Z) Z-case descent: `z in Z`, `D -> D\{z}`, radius `e -> e-1`,
`A' = A` unchanged, `m' = m-1 > 2(e-1)`. (Core) core reduction:
`x0` in agreement(f) cap agreement(g), radius `e` unchanged,
`A' = A-1`, iterate to `m = 2e+1`. In both, `d`/field unchanged,
every close point keeps the same marked codeword `P_i` (degree
exactly `d`), punctured support exactly `E_i \ {point}`,
restriction commutes with line parametrisation and scaling.
No hidden hypothesis (small characteristic, extension fields,
`e=1 -> e=0`, bad points, support `< e` all pass). Proof
evidence, not census clearance; gate86 authenticated census
already cleared the claim.

Checked: parameter algebra and sharp agreement bookkeeping
(good point punctured agreement `A` iff point in `E`, else
exactly `A-1`; bad point `>= A` anywhere); decoder soundness
and uniqueness; Z-case on structured lines (every close point
marked-close at radius `e-1` after puncturing `z`, same `P_i`);
arbitrary-puncture iff-characterisation (radius-`e-1` closeness
iff `x in E_i` or `|E_i| <= e-1`, same `P_i`, no alternative);
core puncture (endpoint support `e` preserved iff point in that
endpoint's agreement set — hence choose `x0` in the intersection,
`>= d+2` points; non-endpoint supports can drop below `e`, so
all-supports-`e` arguments do not transfer through core);
forced common-error near-lines (`Z = E` exactly, extremal shape);
moments/locator under puncture (`L(T,X)/(X-z)` proportionality);
exhaustive small cells; dependence after puncture (zero word
never marked-close, so all-marked-close punctured line forces
`f', g'` independent — no extra induction hypothesis).

For Muse 1 Lean: state induction `P(e)` with `D, f, g`
quantified inside; Z-puncture is the only domain-changing step
(subtype `D \ {z}`, restricted words); agreement count to prove
is `>= A`, not `A-1` (good points lose a disagreement, bad
points start `>= A+1`) — split good/bad to avoid off-by-one.
Define `Z` by identical vanishing of `L(., z)` (value-vanishing
equivalent only via `deg_T <= e < q`). Do not import the core
puncture into the locator-induction proof: superseded reduction,
does not preserve all-supports-`e`. Root unchanged: one
equation, both regimes, `1<=d` explicit, `s>=2` redundant;
cite #3361, #3284, #3950, #3893, #3970, #4576 plus Hankel/Prony
technique prior art, no Hankel dependency (Lesson H).
