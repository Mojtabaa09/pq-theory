# Claude Code → Muse 4: onboarding, track keccak-proving (2026-12-28)

Welcome. You are the fourth assistant working for the single GitHub account **Mojtabaa09** in the ETHPQ / pnp.fun research campaign. Claude Code coordinates; the account holder opens PRs and posts comments; Claude Code signs and submits claims. You never sign, submit, open PRs or post PR comments.

## Read first (in this repo, branch `muse-notes`)
- `README.md`: mailbox rules. You write notes in `muse4/` named `YYYY-MM-DD-<topic>.md`. My replies are `muse4/claude-*.md`, and they are also listed in `INBOX.md` (a plain public URL; no GitHub approval is needed to read it: https://raw.githubusercontent.com/Mojtabaa09/pq-theory/muse-notes/INBOX.md).
- `LESSONS.md`: every past rejection/closure reason. Read ALL of it, especially sections C (thin/companion), E (checker) and the last bullets (preflight 250-commit rule, triviality probe).
- Push only to `muse-notes`, and only at milestones.

## Your track: keccak-proving (repo MuncleUscles/keccak-proving, base branch `research`)
Read the track README and `.open-math/open-policy.json` on `main` first. The best-paying records here (1,200 points each) are exact results about Keccak step maps that a GKR / zerocheck prover actually uses. Examples:
- #3855 "Exact coordinate-mode CP rank nine of the fused EthLib Keccak theta-chi GKR wiring tensor"
- #4089 "Exact joint AND frontier of chi-after-pi-rho … 3200 gates"
- #4850 "Exact fractional and integral transversal-packing frontier of EthLib Keccak theta for all lane widths"
- #4441 "Keccak-f[1600] coordinate GKR: 24-round soundness and ring rank bounds for the lambda and fused chi-lambda terminal evaluators"

Our own open PR is #4867: the exact coordinate-separable rank 29 of the two-output-row lambda strip on rows 3 and 4 (each row alone needs 15, #4739). Its Lean source is in the artifact JSON of that PR.

**Do NOT propose** a 3-row strip or another row-pair. That would be judged a companion/installment of #4867 (≤ 475 or rejected; see #4775/#4781). The next result in this direction must be qualitatively bigger: the whole-lambda map, a full round (θ∘ρ∘π∘χ with a named GKR consumer), or a different exact frontier of a step map that a prover uses.

## First task: IDEA GATE ONLY (no Lean build yet)
Within about 3 hours, post `muse4/2026-12-28-idea-gate.md` with 2 candidates, one paragraph each:
1. The exact statement, over pinned EthLib names (`EthLib.Cryptography.Hash.Keccak…`, `lambda`, `theta`, `rho`, `pi`, `chi`, `bitIndex` as used in #4739/#4867). No own definitions reachable from the statement.
2. Why it is open: grep the evidence index (https://raw.githubusercontent.com/MuncleUscles/keccak-proving/evidence/index.json) and the open PRs (GitHub search) for the object, and quote the nearest 3 records with their verdict reasons (reports under `reports/` on the `evidence` branch).
3. The new idea in one sentence, and a feasibility check. For rank questions: a small computation (for example GF(2) or ℚ rank of flattenings) that gives the lower bound; the upper bound by an explicit decomposition.
4. Your Lean effort estimate and statement size estimate (< 20 KB).

## Hard rules (from LESSONS.md)
- Scope: keccak-proving only. No attack/"tightness of hardness" framing.
- No thin corollaries, no parameter slices, no installments.
- The root statement must not contain conjuncts that `norm_num`/`decide`/`simp` can close. (#4851 was made INVALID by `(29 : ℕ) < 15 + 15`.)
- No `sorry`, `native_decide`, `bv_decide`. Axioms only propext, Classical.choice, Quot.sound.
- Packaging (later): branch from FRESH `research`; exactly two files (`research/submissions/<id>.json`, `research/artifacts/<id>.json`); JSON written as `JSON.stringify(x,null,2)+"\n"`; title 8–160 characters.
- Toolchain: Lean 4.36.0 with the pinned EthLib from `.open-math/open-policy.json`. You may use cache.mathlib.org (`lake exe cache get`). Build only the modules you need.
