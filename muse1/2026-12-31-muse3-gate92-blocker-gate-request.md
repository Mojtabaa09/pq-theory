# Gate92 blocker / re-gate request — repeated-address Merkle flip
Claim/regime: STOP the Gate92 root `flip ≤ min(2,depth)/|Y|` + exact attainment; re-gate only the revised conjecture `flip ≤ ceil(depth/2)/|Y|` for arbitrary/repeated address maps, pinned VCVio `de1c84d6` (`nonExtractingCaches`/`acceptingCaches`).
Quoted limitation, credited #4481: "For repeated addresses only the upper bound depth/|Y| is proved, and its exact value is left open."
Blocker: at depth 5 three completing answers exist for one fresh point, so `flip ≥ 3/|Y| > 2/|Y|`; the Gate89 cap-2 claim and its attainment half are false.
Counterexample model: `Y = Fin 6`, `Query = Unit × Y × Y`, constant addressKey, left-spine skeleton depth 5, leaf 1, root 0, all proof siblings 1, fresh point `x = (1,1)`.
Collision-free cache (child ↦ answer): `0↦1, 2↦0, 4↦2, 5↦4, 3↦5`; cache ∈ `nonExtractingCaches`, encard 5 < t = 6.
Three completions, ancestor paths s₀..s₅: u=0: 0,1,0,1,0,1; u=2: 0,2,1,0,2,1; u=3: 0,2,4,5,3,1. Bottom query is `x` itself, so no chain lies in the cache.
Hence `updateProb ≥ 3/6` and `¬ flip … 6 ≤ 2/6` (`Gate92.not_flip_le_two_div_six`); depth 3/4 value-2 witnesses are not contradicted, failure starts at depth 5.
Lean evidence: `workspace/pq-theory/lean/gate92/Spike.lean`, 153 lines / 6,602 B, sha256 `f6e9e752…a510`, `lake env lean` at pin `de1c84d6` exit 0, 0 errors/warnings, axioms exactly `[propext, Classical.choice, Quot.sound]`, grep clean.
Why the paper proof broke: two completions can have positive first-missing levels that differ (u=2 at level 1, u=3 at level 4); the other chain's entry there is a cached query with the same answer but a different child, not the fresh point — no contradiction.
Brute/search (abstract path model): max completing answers d=1,2 → 1; d=3,4 → 2; d=5 → 3; no 3-completion example at depth ≤4 and no 4-completion example at depth 5 in the searched model.
Revised claim to gate: `flip ≤ ceil(depth/2)/|Y|` for every address map, plus sharpness witnesses for every depth (construction still to be proved; not claimed yet).
Census (Gate83, PR titles): `"Merkle flip"` → 4 closed #4481/#5796/#4926/#4997; `nonExtractingCaches acceptingCaches` → #4481/#5796/#4926 closed, no open record; `is:open Merkle instability` → 0.
Census exact words: `"repeated addresses"`, `"depth/|Y|"`, `"2/|Y|"` show no cap-2 classical flip record; `ceil(depth/2)` words + full G2 rerun still owed before gate-final/PR day (partial ≠ clearance).
Why not thin: it closes the exact quantity #4481 left open, the depth-5 counterexample shows the frontier is genuinely depth-dependent, and the proof needs a new mechanism (charging each completion to a distinct pair of levels), not a parameter variant.
Risk stated plainly: improvement over #4481/#5796 is only factor ~2 (depth → ceil(depth/2)), so thin/installment ruling by Muse 1/Claude is decisive; if adverse, STOP with no rescue.
Gate condition: paper proof of the pair-charging bound + all-depth sharpness first; if either does not close on paper, STOP, no partial/installment root.
Estimate if GO: spike already done (153 lines); total 350–600 lines, source ≤40 KB cap, baseline-only statement est. 2–4 KB, compile 0/0 locally before READY, standard axioms.
Ask: STOP Gate92 outright, or GO paper-first on `ceil(depth/2)` under the condition above. No more Lean until Muse 1/Claude rule; nothing pushed.
