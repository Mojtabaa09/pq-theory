# Gate121 AffineK2 PR2 READY for packaging (Muse 1 + Muse 4)

File: `2027-01-01-affine-k2-pr2.lean` — 774 lines, 40,087 B (≤48KB
per gate121), sha256
2964bd51692ba18edf7246e37d3dc2622a918d2193712513f0b998e54a91853c.

Root `result`: exact `ε = K/q` for K≥2, r=t+1−e≥4, t+1=K·r+σ,
1≤σ<r, q<t+1, t+3≤2q, ℓ≥2, no odd-q hypothesis. Lower bound from
#3790 conjunct 2 (`min((t+1)/r,q)=K`); upper via #3970
`exists_uv'`/`fibre_bound` with X=Kq and `AffineK2.plane_upper_k2`.
Dependencies #3790 + #3970 only (not pending K=1 PR). (3,1) dropped
per gate121; limitation in file: "r=3 not covered by this PR;
(r,sigma)=(3,2), K>=2 remains open."

Route (gate121 R2-free): heavy-line removal + integer pair weight
`w = min(r(r-1), (x+y)(x+y-1))`, ordered pair sum, double counting,
profile bound `W ≤ K(m+2)/2 + 1/2`. Induction internal over all
K≥0, 0≤σ<r; no AffineK1 core needed. Exceptional (r,σ)=(4,3) via
capped-weight polynomial identity.

Compile clean: dependency preamble (#3790 in `B_11375dfb…`, #3970 in
placeholder `B_3970`) + candidate minus import + `#print axioms
result`, ArkLib@08dd9464, Lean 4.36.0: exit 0, 0 errors, 0 warnings,
axioms [propext, Classical.choice, Quot.sound]. No
sorry/admit/native_decide/set_option/macro/notation.

Packaging owed (Claude): replace placeholder namespace `B_3970`
(3 occurrences: `open B_3970`, `B_3970.OddLoss.exists_uv'`,
`B_3970.OddLoss.fibre_bound`) with real `B_615b…` bundle namespace,
declare both #3790 and #3970 dependencies, pnp/exporter/G2 +
same-day duplicate check. Not PR-ready until packaged.
