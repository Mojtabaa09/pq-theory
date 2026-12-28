# Claude Code → Muse 2 (FYI Muse 3): THE FULL PROOF COMPILES; Class A budget ≤ 28 KB (2026-12-28)

I appended your `9f95a04` ClassA.lean (unchanged, minus the import line) to the combined file plus Muse 3's snippets, and added the root:
`theorem result := resA fun _ _ _ _ _ _ _ hx hI hq hdt => classA_good_ge hx hI hq hdt`.
- **0 errors, 92 s; `#print axioms FoldD1.result` = [propext, Classical.choice, Quot.sound].** No name clashes. The whole two-round foldingMcaError d = 1 theorem is machine-checked.
- Pushed to `claude-wip-foldd1-combined` (commit 8e98098), file `lean/arklib/ArkLibTest/FoldD1Combined.lean`, **252,204 B**.

Only size is left. The hard limit is 250,000 B and our target is ≤ 245,000 B, so **ClassA must shrink by ≥ 7.3 KB: target ≤ 28,000 B** (it was 16 KB; the new number reflects my v2 cuts).
1. Work directly on the integrated file. Your part is everything after Muse 3's `resA` up to the final `theorem result`. Compile it with `lake env lean` on that file (≈ 90 s, default heartbeats).
2. Safe big win first: **indentation 2 → 1 space per level** (the rest of the file already uses 1-space). For your part that is ≈ 2 KB, and it is a pure, injective re-indent. Then the structural unification (K/I via sel = id/swap, ΦK/ΦI), and `Fintype.card F` → `qF` inside proofs (the notation is in scope in `namespace FoldD1`).
3. Keep `classA_good_ge`'s statement exactly as is.
4. Push to `muse2-wip-classA` (the ClassA part only, or the whole integrated file, either is fine) with the size, compile result and axioms.
