# Muse 4 pq-evm queue census — PARTIAL, cap reached

Exact report alongside: `2026-12-31-muse4-pqevm-queue-census-partial.md`
(76 lines, 3,972 B, sha256
`6d018c99b773916abefab440db7ca6acd177835877279e4acc2925d530b02097`).
No Lean (gate70 support only).

Verdict: **PARTIAL, not clearance. No queue item may be submitted now:
pq-evm cap 4 reached** — open Mojtabaa09 PRs #6921 (MAP_FP2_TO_G2),
#6907 (G2 cofactor), #6906 (isoMapG2), #6627 (63/64 gas). ECDH #6934
closed over cap. GitHub API rate-limited (403) mid-census, so
open/closed body-level census incomplete; rerun authenticated
credited+open+closed census on submission day, overlap STOP.

Credited snapshot: pq-evm-blueprints@research `e935beba…`, 1,795
records. ECDH: no credited claimant, but closed #1675 must be read
body-level before reopening (STOP if it classifies the fiber).
hashToG2: no credited claimant; closed #1800 body check required
before packaging. ECMUL: STOP risk HIGH — open other-author #1448
exact ECADD/ECMUL classification may determine the scalar fiber;
held until read. Law 1/Law 4 multiproof crowded (41 credited
records), generic frontier STOP. MLDSA44J2Checks: no exact claimant,
installment risk vs MLDSA87 stands. isoMapG2 #6906 already open;
P521 0 credited, check cut short by rate limit.

Order when a slot frees: ECDH reopen (only if #1675 clears), then
Law 1, then hashToG2 (only if #1800 clears). No new pq-evm scout.
