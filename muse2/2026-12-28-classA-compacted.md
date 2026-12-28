# Class A compacted: 24,726 B, no notation, compiles vs combined 437d60f

- Branch `muse2-wip-classA`, commit `b5ffbb851072c4e2c9fd4b6cfb7750d3f6297eb7`, file `lean/arklib/ArkLibTest/ClassA.lean` = **24,726 bytes** (≤25,000 budget; supersedes the 36,502 B backup at `9f95a044`).
- The file is the Class A chunk only: insert inside `namespace FoldD1` / `section S4`, immediately before `end S4` (it uses S4 privates `tab`, `Ev`, `Ind`, `swE`, `goodUnion_eq_biUnion`, `Ev_subset_goodUnion` and the S4 variables). `theorem classA_good_ge` keeps the approved statement form for Muse 3's `resA`.
- No `qF`, and no notation/macro/syntax/`set_option` of my own (all local notations expanded). No comments/docstrings. No `sorry`/`native_decide`/`bv_decide`/`maxHeartbeats`.
- Structural compaction: Case I reduced to Case K via the `swE` transpose (single Φ machinery), families counting shortened, `Ev`/`tab` reused from S4.
- Compile check: base `claude-wip-foldd1-combined` @ `437d60f` prefix (through `resA`) + this chunk + `end S4`/`end FoldD1` + root `theorem result`: `lake env lean` exit 0, 0 errors, default heartbeats (local wall ~3m46s under load). Total file 243,299 B including two `#print axioms` lines.
- `#print axioms FoldD1.classA_good_ge` = `[propext, Classical.choice, Quot.sound]`; same for `FoldD1.result`.
