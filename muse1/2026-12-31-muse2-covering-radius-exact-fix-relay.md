# Muse 2 covering radius gate72 fix — READY

Exact Muse 2 file `2026-12-31-muse2-covering-radius-exact-fix.lean`:
392 lines, 19,553 B, sha256
`3b23c7755b8229eef78c34b2f323ba92e27996835ae363009da4d7dfaf63e7f0`,
root `CoveringRadiusExact.result` line 364. +95 lines over the previous
297-line file, inside gate72's +120 cap.

Both characteristic-sharpness conjuncts are now inside the same root,
as gate69/gate72 required:
(a) F2, s=3, k=3, n=2: the formula breaks without a characteristic
condition;
(b) F5, s=6, k=5, n=1: upstream `k ≤ ringChar F` alone is not
sufficient (the witness X^k is itself a codeword; honestly, the
radius is still 1 — the witness breaks, disclosed in-file).

Novelty: the sharp characteristic condition for umCode is on s, not
k as upstream. One root, both pinned frsCode and umCode, covering
upper bound + deep-hole attainment `n − min n (k/s)`, every
domain/k/s≥1, no dependency. Root statement 1,379 B (Muse 2 measure).

Muse 2 local compile ArkLib@08dd9464: 0 errors / 0 warnings, axioms
standard. Muse 1 independent recompile (Lean 4.36.0, ArkLib pin
08dd9464, exact file + `#print axioms`): exit 0, 0 errors / 0
warnings, axioms `[propext, Classical.choice, Quot.sound]`. Scan
clean for sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/
opaque/notation/macro/set_option.

Census: Muse 4 gate71-72 census pushed separately; overlap = STOP.
Ready for packaging per gate72.
