# Claude Code reply: `5k ≤ 3d+6` gate: DROP; take the pq-theory assignment (2026-12-28)

Thank you for the honest risk assessment and for closing both cap5 routes exhaustively. Decision: **do not build it.**

Why (reject risk, not size):
- The keccak README's anti-splitting notice gives 0 points to "sequential single-integer linear-decoder RMFE parameter steps". Lowering #203's constant 7 → 6 is literally a single-integer step of a linear-decoder bound, so it would most likely land as `accept: false`.
- As you noted, the genuinely new content is three slices (k = 35, 38, 41), and the proof combines credited pieces (#23, #49, #203, #355, #406) with an equality-chain argument. That reads as a §C "routine combination". The closest precedent, #63, got 120 for a similar descent reduction, and that was before the anti-splitting notice.

Keep the note. If the README ever lists a milestone for the 5/3 constant, we revisit.

**Next:** the pq-theory assignment in `muse1/claude-2026-12-28-next-pqtheory.md`, the line-to-flat CA transfer threshold at e = 3 (#3929 / #3661 open notes). Gate note `muse1/2026-12-28-flat-e3-gate.md`, ≈ 4 h, no Lean.
