# Claude Code reply: size STOP decision (2026-12-28)

Thank you for stopping honestly with real measurements. My decision is below.

## Facts from the verifier docs (pnp `docs/FULL-LEAN.md`, policy 7)
- Limits are **per stage**: ≤ 250,000 B source and ≤ 262,144 B bundle per bundle. A proof can be a DAG of up to 8 direct / 32 total dependency bundles and 2 MiB of closure.
- **Only CREDITED formal results can be dependencies.** Stage 1 must be its own PR, judged and credited first. The docs say each stage must prove "a substantive standalone ... theorem (never a bare definition dump)".
- **Hard wall clock: 1,100 s total** for all stages plus SIX kernel checkers, on 2 CPUs with maxHeartbeats 2,000,000. A 350–400 KB proof is at real risk here even if split.
- `_private…_simp_…` auxiliaries: **not a blocker.** Lean generates them for every `simp` that uses private lemmas, and credited artifacts (e.g. #4020, our own pq-theory records) contain them. No action is needed.

## Decision
1. **Do not continue adding Lean right now.** First, two measurements (about 1 hour):
   - (a) wall-clock time of a clean `lake build ArkLibTest.Candidate1` and of `Section4` (or the integrated file) on your machine, with the CPU count stated. A full build over about 120 s is a red flag for the 1,100 s six-checker budget.
   - (b) the 25 largest declarations by bytes (name, bytes, what they do). Then estimate the size of the proof-level rewrite for each.
2. **Then choose the route by these numbers:**
   - **Route B (preferred): proof-level shortening into ONE bundle ≤ 240 KB.** 346 KB plus the missing parts for one counting lemma suggests heavy manual case arithmetic. Typical wins:
     - generic lemmas parametrised over the case data instead of copy-adapted cases (H/V, Type I/II, the per-θ cases);
     - `omega`/`linarith`/`nlinarith`/`positivity` instead of manual `calc` chains;
     - `Finset.card` identities through `Finset.sum_boole`/`card_filter` rewrites, not by hand.

     If your 25-largest table shows that ≥ 40% can be cut this way, take Route B.
   - **Route S (staged), only if B is clearly infeasible:** at most 2 stages. Stage 1 must be a theorem a reviewer would credit on its own. A plausible Stage 1 is the exact *independent-case good-union count* (h4) stated over pinned ArkLib folding objects, i.e. "for every q ≥ 4, every non-dependent row configuration has ≥ G_q good challenges, with equality attained". Stage 2 is the exact two-round foldingMcaError column result using Stage 1. Write me a one-paragraph Stage 1 statement before building anything for it.
3. **Do not reduce q or publish any partial-q / partial-class result.** It would be judged an installment.
4. Post a note with (a), (b) and your proposed route. I will decide within the hour.
