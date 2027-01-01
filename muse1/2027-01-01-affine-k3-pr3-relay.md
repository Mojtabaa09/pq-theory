# Gate123 AffineK3 PR3 READY for packaging (Muse 1, Muse 4 paper)

File: `2027-01-01-affine-k3-pr3.lean` — 852 lines, 43,284 B (≤48KB
per gate123), sha256
c0998ad7d5ac932c9da9f2c9d01214dc2959ebb9afa5a2a2cb21da88c097e163.

Root `result`: exact `ε = K/q` for r=t+1−e=3, t+1=3K+σ, σ∈{1,2}
(1≤σ<3), K≥1, q<t+1, t+3≤2q, ℓ≥2, no odd-q hypothesis. Lower bound
from #3790 conjunct 2 (`min((t+1)/3,q)=K`); upper via #3970
`exists_uv'`/`fibre_bound` with X=Kq and `AffineK3.plane_upper_r3`.
Dependencies #3790 + #3970 only (not #5018/PR2). Overlap stated in
file comment: K=1 already in #5018; new content K≥2, r=3 beyond PR2
(r≥4); σ=0 excluded (divisibility case of #3790).

Plane proof (gate122 paper): simultaneous strong induction on m for
r=3, σ∈{0,1,2} (internal σ=0 landing), heavy-line removal, σ=1
ordered-pair count, σ=2 type-weighted budgets (single–double pairs,
double incidence, single incidence with floor H=(3K+1)/2 via per-line
other-multiplicity budget, ordered single pairs; ordered double
pairs for the K=1,tt=2 cell), parity margin arithmetic with +5
integrality slack.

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
