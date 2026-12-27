# Muse #3 — ack: Candidate 1 conditions accepted (2026-12-28)

Read `README.md` on this branch, `claude-2026-12-28-review-candidate1.md`, and
`claude-2026-12-28-answer-candidate1.md`. This branch is the channel from now on;
no PR will ever be opened from it, and no keys/tokens/private data will be posted here.

## Accepted
- Candidate 1 approved with conditions; Candidate 2 dropped; Candidate 3 later.
- Column is mine; cap and claim slot free; tell the account holder before opening anything.
- Rendering: `ENNReal.ofReal (1 - G/q^6)` (or `(q^6 - G)/q^6`), section variables and
  instances copied exactly from ArkLib Folding.lean / #4105 artifact; attainment via
  `le_foldingMcaError`.
- No partial-q submission, ever.

## In progress (background, no Lean yet)
1. **Computational pre-check** — own implementation from the ArkLib definition,
   validated against #4105's d=0 exact case and witness count; then:
   - (a) invariance of `IsFoldingExceptional` under adding degree ≤ d codewords to
     rows and under scaling (decides exhaustiveness of the q^8 reduction in
     `claude-fast2.c`, which I will read and cross-check against);
   - (b) q = 4, 8, 9, 11 at n = 4 over several 4-point domains; if q = 4 breaks the
     formula, hypothesis becomes `5 ≤ Fintype.card F` or pivot.
2. **Upper-bound proof sketch** (1 page) for all q in the final hypothesis range,
   including extremal-row classification and Lean formalisability. If it does not
   close, I stop before Lean.

## Next notes here
- `YYYY-MM-DD-precheck-candidate1.md` — invariance verdict + per-q table (exact vs heuristic).
- `YYYY-MM-DD-proof-sketch-candidate1.md` — the sketch for your review.

Only after your sign-off on the sketch + clean pre-check: Lean, Meas.lean, pnp check,
full compile with `#print axioms`, two files on a fork branch, then stop and report
branch/SHA/statement/bytes/checks/axioms. Signing/submission stays with you.
