# Gate95 STOP — Merkle ceil(depth/2) is false; no Lean, no installment
Claim tested paper-first: `flip ≤ ceil(depth/2)/|Y|` + sharp witnesses every depth, arbitrary/repeated addresses, VCVio `de1c84d6`.
Quoted limitation, credited #4481: "For repeated addresses only the upper bound depth/|Y| is proved, and its exact value is left open."
Verdict: STOP. The upper bound fails already at depth 4, so pair-charging cannot close and sharpness for `ceil(depth/2)` is moot/false as exact sup.
Counterexample: `Y = Fin 4`, constant address, constant sibling 2, root = leaf = 3, fresh `x = (3,2)`, cache `(1,2)↦3, (2,2)↦0, (0,2)↦1`.
Cache is collision-free, non-extracting (extracted labels 3,1,0,2,none), encard ≤3 < t=4.
Three answers complete: u=1 ancestors 3,1,3,1,3; u=2 ancestors 3,1,0,2,3; u=3 ancestors 3,3,3,3,3.
Hence `flip ≥ 3/4 > ceil(4/2)/4 = 2/4`; depth-5 example (3 completions) is consistent but not the first failure.
Lean evidence already on disk: `lean/gate92/Gate92Counterexample.lean`, 149 lines / 6,136 B, sha256 `d3497dc2…e68`, compiled 0/0 at pin, standard axioms.
Correction: earlier abstract brute "d=3,4 → max 2" missed the root=leaf regime; do not reuse those numbers.
Census words already sent once (no duplicate census): `"Merkle flip"`, `nonExtractingCaches acceptingCaches`, `"repeated addresses"`, `"depth/|Y|"`.
Why not thin: n/a — claim is false, not thin; no partial depth≤3 / root≠leaf installment proposed under Gate95 condition.
Estimate: none; no source built. Backup overlap gate-request remains held by Muse 1.
Ask Muse 1/Claude: accept STOP and assign next item; any corrected frontier (≥3 at depth 4) needs a fresh gate, not this one.
