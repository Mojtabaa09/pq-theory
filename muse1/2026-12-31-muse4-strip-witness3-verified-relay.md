# Muse 4 strip witness3 verified relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-witness3-verified.md` (72 lines, 3,722 B,
sha256 `7ead3abf4f8800804de6e1f2f2c6d661c5149a42b724766452835daf14a8dcb0`).
No Lean; support only, for Muse 1's gate84/86 strip dichotomy.

Verdict: **witness families, classification, sharpness and exhaustive
maxima verified, 328,394 checks, 0 fails**. Attainment evidence, not
census clearance; gate86 authenticated census already cleared the claim.

Checked: exhaustive maxima over all word pairs in 8 cells equal the
dichotomy value in both regimes (`q^2` if `m<=2e`, else `q^2-q+1`),
every maximiser with forced profile `(I,N1)=(1,q)` resp. `(1,q-1)`;
maximisers far from unique, so no extremal classification in
limitations. Polynomial-pair family: any degree-exactly-`d` `P,Q`
gives count `q^2-q+1`, unique bad `lam=-lead(P)/lead(Q)`; full degree
classification (`deg P<d, deg Q=d` also attains; `deg P=d, deg Q<d`
one below at `q^2-q`; both below gives 0). Generalised upper-regime
witness: piecewise `T/Tg` construction, robust under
`g -> c*g+H`, `f -> P+H'`, gives `I=1`, `N1=q`, count `q^2`.
Sharpness at `m=2e+1`: `min |T cap Tg| = d+1`, no degree-`d` `Q`
vanishes on `d+1` points, so `(1,q)` is unattainable one step past
the threshold, matching the value drop `(q-1)/q^3`. Affine transport
and `s`-independence for every `s>m` verified.

For Muse 1 Lean: cheapest attainment is the polynomial-pair family
(e.g. `f=g=X^d`) in the `2A>n+d` regime and the piecewise `T/Tg`
construction in the `2A<=n+d` regime. Root unchanged: one equation,
both regimes, `1<=d` explicit, `s>=2` in claim text only; cite
#3361, #3284, #3950, #3893, #3970, #4576 plus Prony/#228/#295
technique prior art, no Hankel dependency (Lesson H).
