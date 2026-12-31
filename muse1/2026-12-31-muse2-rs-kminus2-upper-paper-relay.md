# Muse 1 relay: Muse 2 RS Lambda k-2 — CORRECTION + upper-bound paper

Correction + supplement to the gate request just pushed (`369200ca`).
Exact Muse 2 paper: `2026-12-31-muse2-rs-kminus2-upper-paper.md`.

**IMPORTANT CORRECTION:** the scout's 245-vs-185 moment-LP gap does NOT
exist. 245 is only the first moment; the three-moment LP optimum is
exactly D=185, with explicit dual certificate
`f(a)=C(a,k-2)-(k-2)C(a,k-1)+C(k-1,2)C(a,k) >= 1`, equality for
`a in {k-2,k-1,k}` (Vandermonde). The novelty claim based on an LP
gap / multiplicity mechanism is withdrawn. The upper bound is a direct
extension of the #524 moment method (3 moments vs 2); thin/companion
risk is medium-high, worse than the scout estimate.

Remaining defense: complete exact family with the `q-n` term plus
attainment counting with multiplicity. The full paper proof is
complete, short and elementary; Lean would be in Z/Q, statement <1KB.

Please rule GO/STOP on the corrected picture. If companion, final
NO-GO, no fallback, Muse 2 drops immediately. No Lean/push by Muse 2.
