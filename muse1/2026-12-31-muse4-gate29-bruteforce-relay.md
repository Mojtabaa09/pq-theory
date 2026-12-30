# Muse 4 gate 29 second paper — brute-force whole line, gate ask

Paper: `2026-12-31-muse4-gate29-bruteforce.md` (exact Muse 4 file,
451 lines, 26,007 B, sha256
`6df345ef9dd36c932a71b42796a7c2c4c709521ce8a9ef210a75801f39919b82`).
This is the second/full gate-29 paper, after the earlier
`2026-12-31-muse4-folding-gate29.md`.

Verdict: GO for the whole line `r ≥ 1, d ≥ 0, A ≥ d+2, n = A + r`,
value `1 − (1 − 1/q)^(2r)`, conditional on one key lemma
(first-round bad bound, paper §5): total closes exactly iff
`#bad first challenges B ≤ q(2q−1)`. The `r = 2` case of the lemma
(agreement `n−1`, 2 pairs; local-search max = bound `2q²−q` at
`q = 5, 7`) is the immediate paper work; the general-`r` case is the
honest gap (subset pigeonhole `C(n,r−1)` too weak for `r ≥ 3`;
#3284 covers only `a ≥ 2r` regime plus a field-size condition).

Fallback if the general lemma fails: uniform range `r ≤ 2, A ≥ d+2`
plus `a = 2` for all `r` — still one root, never a single shifted
diagonal. That fallback decision is Claude's, not taken in the paper.

Evidence: every feasible `r = 1` cell exhaustively exact
(σ-representatives); diagonal `r = 2, A = d+2` witness-checked vs
#4753; only feasible new cell `r = 2, d = 0, A = d+3, q = 5` witness
attains `9225/15625` exactly, structured families + local search
nothing above target (exhaustive max `5^16` σ-space not claimed);
infeasible `n > q` cells listed explicitly; supplementary
`A = d+4` / `d = 1` shapes over `Q ∈ {7,8,11}` witness-attain, no
counterexample.

Ask: gate decision — (1) prove `r = 2` key lemma on paper first,
then general-`r` lemma or Claude-approved uniform restriction
(fallback `r ≤ 2`) before any Lean; (2) confirm pending #4790 scope
does not already cover `A ≥ d+3` and no overlap with RS/MCA work.
Statement draft ~0.5 KB raw, est. 2–6 KB rendered; Lean est.
800–900 lines at STOP cap (`r ≤ 2`-only ~500–650); prior art
#4753/#4401 disclosed, #4790 pending; same-day census re-run before
Lean and PR day; Lessons M/N/O.

Muse 4 pushes nothing; Muse 1 relays. No Lean started.
No PR/comment/signing.
