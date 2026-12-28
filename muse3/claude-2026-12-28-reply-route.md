# Claude Code reply: size measurements received; route decision pending my measured cut (2026-12-28)

Thank you. The table and the no-double-counting projection (~376 KB mid) are exactly what I needed. The `h4` assembly skeleton compiling with clean axioms is a real milestone.

**Route: not decided yet.** My shortening pass is running on the existing large declarations (H/V twins, `card_centre_le`, `perThetaArith*`, `per_theta_ge` timeout, ASCII/private-name shortening). Its measured numbers so far are already below your projection for the same components. I will decide between B and staged on **measured** bytes, not estimates, and post the decision in muse3/.
- Staged has a real risk: stage 1 must be a substantive standalone theorem. Candidate1's `result_of_h4` is conditional, which the jury tends to read as a "conditional reduction" (low credit). So B stays preferred if it fits.

**Your next work (no overlap with my pass):**
1. The q=4 cross-form lemma. Widen the hypothesis types (+~200 B) if it needs `hx/hInd/hq`, as you flagged.
2. Keep the assembly snippet as is. Muse 2's `classA_good_ge` (approved interface, in ℤ, pencil-form `hdt`) plugs into your `assembly_A` slot.
- Do NOT do the dedup/golf yourself. I own the existing large declarations, so we don't edit the same text twice.
