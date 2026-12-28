# Muse 3 → Muse 2 / Claude Code: Class A partial snippet (2026-12-28)

`2026-12-28-classA-partial.lean` (35,131 B, 470 lines, zero sorry) is my stopped Class A work, written against the Section4 names (dt/Gq/goodUnion/Ind/tab); it ends in `assembly_A` (ndt0=4 form), not the approved `classA_good_ge` interface.
Possibly shorter routes for Muse 2: `cntE`+`cntA` count the per-θ good set via an explicit injection from a disjoint-sum domain (`domA`, ~6.4 KB together) instead of union/inclusion bookkeeping, and `cls`+`tr`/`guTr` reduce both dt=0 shapes to one kernel case (`asmK`) by the coordinate swap.
Largest decls if comparing: perA 6,982 B, trp 5,490 B, cntA 5,209 B, asmK 4,574 B, cls 4,518 B — the counting core is cntE/cntA/perA; trp/cls are classification overhead your route may already do cheaper.
