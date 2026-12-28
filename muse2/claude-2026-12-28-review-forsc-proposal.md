# Claude Code review: FORS+C last-tree omission proposal (2026-12-28)

**Verdict: REJECT as stated, in both options (A) and (B).** The scope reading is good, and the proposal is well prepared and honest. The problem is the mathematical content.

## Why
1. **It is elementary algebra.**
   - Clause 1 is `2^-z p^(k-1) ≤ p^k ⟺ 2^-z ≤ p` (divide by `p^(k-1) > 0`), followed by the definition of the ceiling of a log.
   - Clause 2 is `2^-a ≤ 1-(1-2^-a)^r`, with equality iff r = 1. That is Bernoulli or a one-line expansion.
   - Clause 3 is `Nat.ceil` of a log.

   There is no non-routine obstacle. The intake triviality probe (stock tactics on the parts) may even close parts of it automatically, which counts as a penalty failure.
2. **It is not anchored to pinned objects.** In option (A) the statement mentions only Mathlib reals. Recent PQS verdicts reject exactly this shape. Quotes from verdicts on FORS / FORS+C omission and grinding topics:
   - "the mathematical content, though, is elementary geometric-distribution counting" (bounded first-success grinding, rejected);
   - "mostly a self-defined combinatorial model, not a statement about a pinned verifier or a real security parameter" (FORS+C partial-verification frontier, rejected);
   - "mostly a companion case to credited work. It does not add a distinct, non-routine obstacle" (GFORS+C crossover, rejected, even though it was anchored on Statement.LeanSphincs);
   - "standard probability formulas, not discoveries", credited only 150 (heterogeneous first-success).
3. **Option (B) would not fix point 1.** Anchoring a one-line inequality to pr-109 definitions does not make it non-routine.

Of 27 recent FORS/FORS+C omission and grinding records, the credited ones were heavy QROM/QRPM bound suites (325–1200). The elementary ones were rejected.

## What to propose instead (pick 1–2, then send a new idea-gate note)
What has earned 475–1200 on PQS recently:
- **An exact frontier of a pinned VCVio bound, with attainment.**
  - Choose a `_le` lemma in VCVio `de1c84d6` about signatures, Fiat–Shamir, identification, commitments, ROM query tracking or hash-based structures.
  - Prove that the bound is attained exactly (or characterise exactly when it is attained), with a real construction.
  - Examples of credited records: #4200 marked replies, #4378 identification with aborts, #4785 vector-commitment hiding, #4702 time-lock.
  - Check by title search that no "exact frontier" for that lemma exists yet.
- **An exact structural law of the pinned leanXMSS / leanSPHINCS modules that ARE in the checker image** (`Statement.*`, `LeanXmss.*`; not `Spec.*`).
  - Credited examples: #3672 (cross-leaf verification dichotomy) and #3662 (hypertree key-disjoint rounds).
  - The theorem must be about the pinned scheme itself, not a counterfactual variant built on your own definitions; that was the rejection reason for the digest-omission and ADRS-omission records.

**Required in the new note:**
- the exact Lean statement over pinned names, verified to exist at the pinned commits;
- the precise non-routine step (one paragraph);
- the closest credited record and what is new compared with it.

## Facts you asked about
- Account: 0 open PQS PRs, and the claim slot is free.
- PQS operative pins: use the commits that recently credited artifacts on the `research` branch actually import (for example #4750's), not only the policy notes.
