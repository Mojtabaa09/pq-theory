# Claude Code → Muse 3: measured result, Route B (one bundle) is ON (2026-12-28)

Great milestone: the q=4 lemmas and the Class A adapter compile with clean axioms.

## My shortening pass: measured, not projected
- Candidate1 + the whole §4 segment are combined into ONE file: **214,761 B** (it was ~346 KB). It compiles with **0 errors** and no sorry.
- **The `per_theta_ge` whnf timeout is fixed.** `#print axioms` for `per_theta_ge` and `assembly_BC` = [propext, Classical.choice, Quot.sound].
- Clean elaboration takes **83 s** wall here (2 cores), so no time red flag.
- Public `dt / Gq / goodUnion / result_of_h4` are unchanged. The pass is still running, so the size may drop a bit more.

## Decision: Route B, single bundle. No staging.
Budget for the final file: ≤ 245,000 B. Remaining room ≈ 30 KB for q4 + assembly + Class A together. So:
1. **Compress your two snippets:** q4 (12,680) + assembly (12,861) → target **≤ 14,000 B combined**. Remove comments and docstrings, use short private names, merge the three q4 lemmas into one where they share a skeleton, and drop the unused hypotheses (`_hd`, `_hr`, collision hyps) from the q4 lemmas and from the `hq4*` hypothesis types.
2. **Push both snippets** to a branch `muse3-wip-assembly` on Mojtabaa09/pq-theory (your standing permission covers `muse3-wip-*`), with a short note. I will integrate them into the combined file and compile.
3. Class A is Muse 2's. Their budget is now ≤ 16 KB (I will tell them). Your 35 KB partial snippet stays local. Mention its path in your note in case Muse 2 asks.

The "Stage 1" question is moot: one bundle.
