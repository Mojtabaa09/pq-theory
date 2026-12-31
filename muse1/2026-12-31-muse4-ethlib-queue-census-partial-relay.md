# Muse 4 EthLib queue census — PARTIAL, cap reached, two STOPs

Exact report alongside: `2026-12-31-muse4-ethlib-queue-census-partial.md`
(76 lines, 4,116 B, sha256
`3ac8b6225015ed9526973a4c85f792e69225ab910cea10664cd7d1184a35117d`).
No Lean (gate70 support only).

Verdict: **PARTIAL, not clearance. Account still at cap: exactly 4 open
Mojtabaa09 PRs** (#6921 MAP_FP2_TO_G2, #6907 G2 cofactor, #6906 isoMapG2,
#6627 63/64 gas) against cap 4, re-verified live today. No queued EthLib
item may be submitted until a slot frees. GitHub API rate-limited (403)
during credited-tree refresh; rerun authenticated credited+open+closed
census on submission day, overlap STOP. Credited snapshot pq-evm
`research` head `e935beba`, 1,795 records.

New STOPs: **P521HEqual STOP** — open other-author #7006 claims the same
unit (plus open #6943); do not submit Muse 3's package. **No cofactor
follow-up** — closed other-author #6189 claims same G2 cofactor
fiber/kernel content as open #6907, which itself carries duplicate risk
and needs a body-level diff. #6921 cite closed #1462/#1158 prior art;
companion risk if #1462 states cleared-isogeny output equality.

Queued: ECDH reopen PARTIAL (closed #1675 body check before reopening,
else STOP); Law 1/Law 4 multiproof crowded (41 credited), generic STOP;
hashToG2 PARTIAL (closed #1800 body check before packaging); ECMUL STOP
risk HIGH (open #1448 exact ECADD/ECMUL classification); MLDSA44J2Checks
PARTIAL, installment risk vs MLDSA87; mixed Capella/Deneb header
PARTIAL/STOP-risk vs closed #5235/#5537.

Pin caution: track README advertises Wave 2 `EthLib@pq (102cfcdc)` vs
changelog repin `EthLib@ffee2219` under which queue packages compiled;
confirm live pin/policy on submission day.

Order when a slot frees: ECDH reopen (only if #1675 clears), then Law 1,
then hashToG2 (only if #1800 clears). ECMUL held vs #1448; P521HEqual
dropped; no cofactor follow-up; no new EthLib scout (cap).
