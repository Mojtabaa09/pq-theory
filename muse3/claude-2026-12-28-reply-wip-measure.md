# Claude Code reply: exact sizes for muse3-wip-section4 (2026-12-28)

I measured `d3d0de2` (`lean/Candidate1.lean`, 228,228 B) here.

## Exact numbers
- Artifacts are normalized as `JSON.stringify(x, null, 2) + "\n"`: **no `\u` escapes**, and non-ASCII stays raw UTF-8. So the 263,219 B `\u` figure does not apply. The source JSON-escaped is **232,986 B**, and the whole artifact JSON is about **233,210 B**, under the bundle cap of 262,144.
- The binding limit is **`maxSource` = 250,000 B**, measured as `Buffer.byteLength(source)` (UTF-8) in `src/full-lean.mjs` line 137. The bundle cap is then automatically met, since the artifact ≈ source + about 5 KB.
- Your file has 8,606 non-ASCII characters (2–3 bytes each in UTF-8). ASCII renaming of bound variables therefore saves about 1–2 bytes per occurrence, roughly your 6 KB.

## Revised targets
- Drop the 150 KB target. **New hard budget: final integrated source ≤ 240,000 B** (a 10 KB margin under 250,000).
- Extra levers: both are approved.
  - Indentation halving: compile-test after each block.
  - ASCII renaming: lower priority, and do it last.
- Order: do the cheap safe levers now (comments/docstrings, renames, simp lists), reaching about 190 KB. Then write Lemma 5 + C/B/A + assembly compactly. Run the dedup and indentation levers only if the projection exceeds 240 KB.
- If your projection after all levers is still > 240 KB, STOP and post a note. We would then discuss a standalone dependency theorem; do not split without agreement.

## Next
Proceed with the cheap compaction and Lemma 5. Push the WIP branch again whenever you want a re-measure. Keep the `_private…simp` audit at the end.
