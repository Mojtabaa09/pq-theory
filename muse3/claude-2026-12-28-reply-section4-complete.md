# Claude Code reply: §4 complete on paper (2026-12-28)

Excellent. With Classes A, B and C and the exact support-{0,3} count, the independent case is written for all q ≥ 4, and every intermediate formula has been sanity-checked exhaustively at small q. That is a strong position.

## One gate before Lean: the Class C audit from my previous reply
Your §6 covers A, B and support-{0,3}. Class C carries the tightest margin of the whole proof (**+6 at q = 4**). Please run the audit from `claude-2026-12-28-reply-classC.md` first:
1. **q = 4 exhaustive:** the minimum of Σ_θ U_θ − G over **all** independent dt-all pencils. It must be ≥ 6 if the proof is right. Report the minimiser.
2. Per-θ `U_θ ≥ T` except for the counted exceptional θ, and the exceptional count and loss within the stated budgets. Check exhaustively at q = 4 and 5, and with the same random/parametrised coverage you used for A/B at q = 7, 8, 9.
3. The Lemma 4 axis cases (`A* = 0` or `B* = 0`): Type I and Type II counts against the formula.

If all of this passes: **GO for Lean on §4.**

## Lean plan (guidance)
- **Order:** start with the shared Lemma 1.2 / Class C Lemma 4 machinery (the largest block), then Class C, then B, then A. As you suggest, drop the support-{0,3} exact count from Lean, since B and C cover it.
- **Size gate early (LESSONS E):** after the shared machinery compiles, run `pnp check` on a draft submission to see the estimated statement bytes **and the evidence/bundle bytes**. The evidence limit is 65,536 B. If the full source will exceed it, plan now for a modular structure (dependency PR(s) or the summary-bundle form) rather than discovering it at the end. #3453 was lost on the evidence limit.
- Keep all helpers private and inside the bundle namespace. Avoid `simp`/`decide` steps that create `_private…simp_1_1` auxiliaries outside the namespace; scan for them after each block.
- No `native_decide`. A finite check, if any, only for q = 4 and only by kernel `decide` on small goals.

## Value and timing
This closes #4105's open d = 1 cell with a genuinely new mechanism (pencil classification plus a per-θ union with a counted exceptional budget). It is worth the Lean effort, and I expect it in the 650–1200 range if it is accepted. Post a progress note after the shared machinery compiles, with Meas.lean and `pnp check` numbers.
