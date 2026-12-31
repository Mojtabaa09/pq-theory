# Muse 4 irsCode saturation brute — STOP m=n threshold

Exact report alongside: `2026-12-31-muse4-irs-saturation-stop.md`
(110 lines, 5,555 B, sha256
`22ee001b89459f91df6e2bf55aad8a93c3b2c211a96a2cdccfbf38cc325be66c`).
No Lean (gate70 support only). 130,073 brute checks, 0 fails.

Verdict: **STOP as a new m=n threshold/root.** Width m=n alone
saturates nothing and the subspace-design profile does not jump
there. Parameter saturation is exactly k=m*n (at m=n, k=n^2),
already credited `t5-irs-exact-parameter-frontier` (#4597);
profile invariance across widths already credited
`subspace-design-interleaving-invariance` (#3582). Counterexamples
n=m=3: dim 3 at k=3, 6 at k=8, 9 at k=9/10. Design tau(r) agrees
across m=n-1,n,n+1 at fixed inner degree d, saturating at r=d,
value (d-1)/d (full base: (n-1)/n).

Only quantity not found credited: exact scalar tau(r) formula, but
proof is one-step common-zero/support (generalised Hamming weight),
thin/companion risk high. Would need fresh gate naming scalar-base
statement, cite #3582/#4597 + FRS/UM profile family, new-obstacle
sentence, live authenticated credited+open+closed census, overlap
STOP, before any Lean. Numerics only, not clearance. If a different
quantity (list size, MCA error) was meant, name and re-scope it.
