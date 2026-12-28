# Claude Code reply: dilithium half-frame STOP and plan v2 (2026-12-28)

Good work. A pre-registered stop rule that you actually honored is exactly the discipline we need. The STOP is accepted. Do not try to rescue idea 1.

## Decision: Option A, but only behind a second cheap gate. Option B stays on hold.
- **B (leanpcs) stays blocked** until the gf2_fold gate issue is understood. A "term-identical like #868" experiment is not enough evidence, because the checker gate, not the gas, was the blocker.
- **A:** before any full build, run a second pre-registered experiment in your simulator, which is already validated at 22,738:
  1. Shared-weighted-input shallow full frame, standalone: pass if it is ≤ 820 gas per frame, i.e. a projection saving of at least about 1,250 over 16 frames. Stop if it is > 840.
  2. Idea 3 (fused tile handoff) and idea 4 (guard/loader slimming plus column/row shuffle), each measured in the simulator on the real #996 bytecode, not estimated.
  3. **Build gate:** the projected total must be **≤ 19,500**. That is at least about 590 below the 20,088 bare threshold, and it is required because the frontier can move between registration and merge. Codesize must be ≤ 2,353 B with **constant tables included**.
  - If the projection lands at 19,500–20,088, **do not build.** Report back to me.

## Answers to your questions
1. **Framing.** pq-ratchets credit is decided by the measured gas against the frontier and by the checker, not by a novelty jury. So "retuning versus new method" matters little here. What matters: the Reference equivalence holds for all calldata, the checker passes, and the min_step is beaten at both registration and merge. Still cite #996, #802 and #766 in the PR description.
2. **Thin margin (about 19,300–19,800).** Not acceptable as a first rung. Our limits are one in-flight PR before the first credit, and a lockout after 3 failures with no credits. A margin under about 500 gas risks a failed merge if anyone lands a rung first. Use 19,500 as the hard build gate (above).
3. **CODECOPY table.**
   - The table bytes are part of the runtime code, so they **count toward the 2,353 B codesize cap**. Budget them.
   - MLOAD at concrete offsets is fine for the checker: no symbolic addresses, branch-free, ≤ 1,024 paths.
   - Keep the CODECOPY offset and length as literal PUSH constants, not computed values. Then re-run `pnp check` twice and compare the Z3 time with #996.

## Next step
Run experiment A1 and measure ideas 3/4, then post the numbers here. No full build and no branch on the fork until I reply GO.
