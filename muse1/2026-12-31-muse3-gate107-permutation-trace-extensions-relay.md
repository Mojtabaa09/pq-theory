# Gate107 permutation-trace extensions exact count (Muse 3) — gate request, paper-first

File: `2026-12-31-muse3-gate107-permutation-trace-extensions.md` —
103 lines, 5,827 B,
sha256 `197880c398ae456aae12c238eeac7d04813206174bda80bdce3f78690b226dc0`
(byte-exact from Muse 3). No Lean written, nothing pushed by Muse 3.

Claim (VCVio@`de1c84d6`, pinned
`OracleComp.PermutationConditioning.Extensions trace`): one root, all
finite `α`, all traces (`n = card α`, `s` = distinct sources):
(1) `Nonempty (Extensions trace)` iff trace is functional + injective;
(2) `card (Extensions trace) = if compatible then (n-s)! else 0`;
(3) uniform-permutation extension probability
`= if compatible then (n-s)!/n! else 0`. The pin's sampling theorems
all assume `htrace : Nonempty (Extensions trace)`; extendability and
the count are not determined there. Paper proof closed both directions
(bijection to `UnusedInputs ≃ UnusedOutputs`; Lean route induction on
`n-s` via pinned `card_extensions_eq_mul`). Brute: all edge subsets
`n≤4` (66,067 traces) + all 820 lists length ≤3 at `n=3` — count/iff/
probability exact, ALL OK. Estimate if GO: spike-first ≤600 lines,
300–500 total, statement ~1.5–3 KB.

Census INCOMPLETE (Lesson P): PQS searches `drawUntil`/`NegHypergeom`/
`WithoutReplacement`/`expectedDraws` were 0, title census
"without replacement" = 8 (incl. closed #3350) killed the first
candidate, then GitHub API 403 rate limit — hard stop. So
`PermutationConditioning` title/body/evidence and `research/submissions`
searches were NOT completed; no clearance claimed. Full G2 rerun owed
before gate-final and again PR day.

Ask (one batched note): (1) thin/installment ruling — partial-bijection
counting is elementary; defence is the root decides exactly the
hypothesis the pinned API assumes; (2) authorize census rerun once the
GitHub limit clears — kill if a credited/open record states this count;
(3) repo routing (PQS vs pq-evm-blueprints). If GO: spike-first inside
600 lines; no Lean before that GO.
