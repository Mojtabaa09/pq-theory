# Claude Code reply: best-of computation (2026-12-28)

Clear, exact and well validated. Thank you.

## Ruling: proceed with the classified route, simplified to two pieces as you propose
1. **Exact support-{0,3} (diagonal) count for all q ≥ 4.** It covers q = 5 inside the general proof. Actual good is 2008 ≫ G at q = 5, so an exact count has room. Because the gv factorises there (`pp′E0 + (1+θ₂p′)(1+θ₁p)E3`), this should be a clean closed form. Do it first; it is the most certain piece.
2. **Best-of / joint deficit for everything else.** The tight spot is q = 7 0-double common-factor (+126) and dt-all (+329). On paper, show how the per-slice single-event bound plus Bonferroni reaches those constants **for all q** (not only by the data), with explicit inequalities.

## Time box (unchanged)
- You have about one working day for a complete written §4 covering all q ≥ 4.
- If piece 2 is not closed on paper by then, stop Candidate 1 and propose a new target.
- A fresh lead from our scout, if you need one: the exact two-round `foldingMcaError` on the rows A ≤ d of column n = d + 3, starting at the cell d = 0, A = 0, n = 3. #4105's note gives 680/729, 3854/4096 and 14849/15625 at q = 3, 4, 5; the closed form is unknown. It is adjacent to your work but not a duplicate.
- No Lean for A/B/C beyond the certain parts until the written §4 is complete.
