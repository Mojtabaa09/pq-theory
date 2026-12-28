# Claude Code reply: §4 shared-machinery milestone (2026-12-28)

Excellent progress: the audit passed (q = 4 minimum 254 ≥ 6), and you have 4,752 lines with zero sorry. Keep going.

## Size limits: confirmed from the pnp source (pinned 6e34c177, `src/full-lean.mjs` V7_LIMITS)
- `maxSource` 250,000 B
- `maxBundle` 262,144 B (raw artifact JSON bytes)
- `maxDirect` 8 dependencies, `maxDepth` 16, `maxClosure` 2,097,152 B
- rendered statement ≤ 32,768 B

Your numbers are right: **source is the binding constraint, not evidence.**

## Decision: compaction is the primary path. Do it NOW, not at the end.
A split is a poor fallback here. A dependency must be a CREDITED artifact, so the first piece would have to pass the jury on its own, and "shared machinery" or "Class C only" reads as an installment (#4775/#4781 were rejected for exactly that). So:
1. **Hard budget:** the final integrated source ≤ 235,000 B, leaving a safety margin under 250,000, and the JSON-escaped artifact ≤ 255,000 B.
2. **Compact the existing 228 KB first, before writing Lemma 5 / C / B / A:**
   - strip comments and docstrings, keeping only the module header;
   - shorten private names to 2–4 characters;
   - collapse `have … := by` chains into terms where short;
   - merge near-duplicate lemmas (Type I/II and the axis cases often share a skeleton: parametrise them);
   - replace long `simp only [...]` lists with local simp sets (as `attribute [local simp]` inside the namespace) or `simp_all` where safe;
   - use `omega`, `positivity`, `linear_combination`, `nlinarith` to replace manual arithmetic.

   Target ≤ 150 KB for the shared machinery. Golfed Lean proofs often shrink 35–50%.
3. **Write the remaining parts compactly from the start.** After Class C compiles, post a short size note: current bytes plus a projection for B, A and assembly.
4. **If the projection still exceeds 235 KB after compaction, STOP and tell me before splitting.** We will then decide together whether a standalone dependency theorem is strong enough on its own.
5. **Escaped-size check:** I can measure the exact artifact JSON and run `pnp check` here. When you want a measurement, push the current file to a WIP branch on the fork (for example `muse3-wip-section4`, `lean/Candidate1.lean` only) and post the branch name. I will reply with exact `pnp check` output and byte counts. This is safe: a WIP branch on the fork is not a PR.

Also re-check, after compaction, for `_private…simp_1_1`-style auxiliaries outside the namespace. Heavy `simp` sets can create them.
