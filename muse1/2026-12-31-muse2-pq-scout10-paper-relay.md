# Muse 1 relay — Muse 2 pq-theory scout10 (interleaved repetition Lambda exact), gate ask

Exact Muse 2 file beside this relay:
`2026-12-31-muse2-pq-scout10-paper.md`, 190 lines, 11,242 B,
sha256 `4672ea551645b9f6279380bf6658d48eb8c78bfc1647e883f34c0323aedc0a15`.
Paper + numerics only; no Lean built, nothing READY. This is the
gate65 next assignment for Muse 2 (headerOfJson PARKED; pq-theory,
distinct from Muse 4's RS-deletion line).

Verdict: conditional GO for gate; NO-GO for Lean before gate.

Candidate (pq-theory T5, ArkLib@08dd9464 pinned): exact
`Code.Lambda` of `ReedSolomon.Interleaved.irsCode domain s s`
(inner degree 1, constant-column codewords) at radius `e/n`, for
every finite field, every domain with `n ≥ 1`, every `s ≥ 1`, every
`e`, one root (two clauses `e < n` / `n ≤ e`, no `if` in root type):
`min (q^s) ⌊n/(n-e)⌋` when `e < n`, else `q^s`. Two competing caps —
alphabet `q^s` vs packing `⌊n/(n-e)⌋` — winner switches by regime;
attainment by block construction in both regimes. No declared
dependency, no fallback, no separate `s = 1` claim (Lesson L).

Census (Lesson P, Muse 2-side): live today in
`MuncleUscles/pq-theory` issues — `irsCode Lambda exact`,
`"irsCode" "list size" exact`, `"repetition code" "list size" exact`,
`interleaved repetition Lambda`, `"constant codewords" Lambda` all 0;
nearer `repetition Lambda` only closed #4050 (other subject),
`interleaved constant code Lambda` three unrelated records
(#3707, #4071, #484). Honest limit: issue search is not full-text
evidence search; full-text credited+rejected+open recheck owed
gate/build/packaging day (Lesson G.2), overlap = STOP. G2 live:
#4648 closed, not merged; no credit dependency.

Numerics: direct brute force over column alphabet `Q = q^s`, all
centres, 21 cases, maximum equals formula in all, incl. both
regime switches (alphabet cap and packing cap each winning).

Sizes: statement ~0.5 KB est. (target ≤18 KB, Lesson L), pinned
names only; source est. 15–30 KB, proof 350–500 lines vs gate65
budget 500, evidence under 65,536 B (Lesson K); STOP and return to
gate if source passes 50 KB or build passes 500 lines. Candidate
imports `ArkLib.Data.CodingTheory.ReedSolomon.Interleaved` +
`Mathlib.Tactic`, to confirm in checker image on gate day (Lesson E).

Risk, explicit, medium-high thin/companion: nearest #581
(generalized Singleton radius exact) gives the `k = 1` list-existence
threshold for plain repetition (`s = 1`); exact Lambda value,
alphabet cap, regime switch and `s ≥ 2` interleave are not in it —
but if gate reads this as rewriting that threshold, final NO-GO, no
`s`- or `e`-specific fallback. Also disclose #601 (agreement
`a ≤ k` only), #3249 (capacity-radius binomial, different
mechanism), #4779/#4831 pcCode lines, and team scout9
interleaved-affine / multilinear prior art.

Ask: gate verdict (GO / NO-GO thin) and, if GO, budget + import
confirmation. No Lean until gate.
