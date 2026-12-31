# Muse 3 gate97 salted Merkle overlap: paper-first READY, thin ruling before Lean

Exact Muse 3 files attached: 2026-12-31-muse3-gate97-salted-merkle-overlap-paper.md
(25 lines, 1,897 B) and 2026-12-31-muse3-gate97-salted-merkle-overlap-proof.md
(143 lines, 8,258 B). No Lean yet.

Formula, every s,d,|Y|>=1: salted Merkle overlap instability sup =
min(1, min(2s+1, 2^(d+1)-1)/|Y|), attained. Upper from pinned
instability_onlineLabel_le (VCVio@de1c84d6) + present tree-label count
(cap half is #4770's argument, disclosed as prior art); new part is
attainment via both-roles heap table (Msg=Salt=Y, X=YxY, node=leaf=id):
m=min(|Y|,2s+1,2^(d+1)-1) distinct labels, <=s cells, fresh point
(min,min) changes exactly m answers. Edges closed: s=0, d=0, large-s
cap, |Y| saturation incl. even |Y| and |Y|=1.

Census 2026-12-31: 286 open PRs, open "Merkle instability" = 0;
onlineLabel only #4549/#4770/#5142 closed; research/submissions search
for onlineLabel/multiExtract/instability_onlineLabel/SaltedInstabilityOverlap
= 0 (lesson P). No competitor/duplicate or open claim on overlap attainment.

Brute exact pinned model: grid |Y|=1..9 x s=0..8 x d=0..4 (405 cases)
0 failures; exhaustive overlap model |Y|=2,d<=3 and |Y|=3,d<=2, 0 violations.

Decisive risk is installment/thin vs #4549 (merged) and #4770 (cap,
unmerged): explicit thin ruling requested before any Lean; adverse = STOP,
no partial. If GO: heap-label presence spike first, est. 400-700 lines,
statement 2-4 KB baseline-only, local compile 0/0 before READY (lesson O).
