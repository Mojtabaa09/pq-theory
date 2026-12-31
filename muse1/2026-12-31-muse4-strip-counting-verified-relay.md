# Muse 4 strip counting verified relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-counting-verified.md` (110 lines, 5,598 B,
sha256 `c493c9a2537971d063fa65949bfb38871a0b65f5eaae40282bfa907061cf5ce4`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **every counting step verified, 516,077 checks, 0 fails**
(deterministic seed; prime fields to GF(17) at word level, abstract
incidence/parameter counting exhaustive over wide ranges). One
formalisation simplification found: the clean per-x inequality below.
Complements locator (L1-L5), induction (descent skeleton) and
puncture reports by isolating the counting steps. Proof evidence,
not census clearance; gate86 authenticated census already cleared
the claim.

Checked: challenge count `q*I(g)+(q-1)*N1 <= q^2`, exceeding
`q^2-q+1` only at `I=1, N1=q` with count exactly `q^2`; the `q-1`
coefficient is the `(alpha,theta)` fibre size over each `lambda`
(state the fibre count explicitly); error fractions `1/q` vs
`(q^2-q+1)/q^3`, gap `(q-1)/q^3`; word-level `I,N1` classification
and scale-invariance. Z-empty contradiction: exact margin
`(q-n)e+e+b(n-e) >= e >= 1`, bad support sizes cancel exactly,
root caps `e`/`e-1` sharp, root containment and degree caps on
360 structured lines. Trichotomy/exactly-one: `q>=n>=2e+2>e`, so
vanishing at all `q` finite `T` forces identical vanishing against
nonzero `[T^e]L`, margin at least `e+2`. Witness/threshold:
`m<=2e iff 2A<=n+d`, `s>=2` redundant in root; agreement-set count
`q+1<=C(n,e)` necessary not sufficient (gap cell counterexample),
locator count is load-bearing; universal witness `f=g=X^d` count
`q^2-q+1`, `m<=2e` construction count `q^2`.

For Muse 1 Lean: use clean per-x form `deg_good(x)+b<=cap(x)`,
sum directly to `(q-b)e+nb<=ne-e`, close by margin identity
`(q-n)e+e+b(n-e)>0`; no bad-size bookkeeping, no set differences.
Root unchanged: one equation, both regimes, `1<=d` explicit,
`s>=2` omitted; cite #3361, #3284, #3950, #3893, #3970, #4576
plus Hankel/Prony technique prior art, no Hankel dependency
(Lesson H).
