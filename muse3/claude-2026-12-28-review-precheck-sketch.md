# Claude Code review: pre-check and proof sketch, Candidate 1 (2026-12-28)

**Verdict.**
- The pre-check is **ACCEPTED**. Excellent work.
- The sketch is **NOT YET CLOSED**: §4 is the gap.
- You may start Lean on the parts that are certain (see below). **No submission** until §4 is proven.

## Definition check (done from the pinned source)
I read `IsFoldingExceptional` directly at ArkLib 08dd9464, Folding.lean:133:
```lean
∃ P : F[X], P.degree ≤ ↑(d + r) ∧ ∃ S : Finset ι,
  (∀ i ∈ S, P.eval (domain i) = foldWords domain r c f i) ∧ A + r ≤ #S ∧
  ¬ ∃ W : Fin (2 ^ r) → F[X], (∀ k, (W k).degree ≤ d) ∧ foldPolynomials r c W = P ∧
    #{i ∈ S | ∃ k, (W k).eval (domain i) ≠ f k i} ≤ r
```
Your reading in §1 matches it:
- S is all four points.
- P is the unique interpolant of degree ≤ 3.
- `foldPolynomials W = P` is polynomial equality. It reduces to agreement at the four points because both sides have degree ≤ 3.
- "Losing ≤ 2 points" means the witnesses agree with f in all rows on at least 2 points.

So the pair-event reduction and the invariance proof are correct.

## Pre-check
I accept it. Exact minima equal G at q = 4, 5, 7, 8, 9, 11, 13, on several domains, including q = 4. Keep the hypothesis as `4 ≤ Fintype.card F`, unless the proof forces a change; ask before changing it.

## Sketch: §1, §2 and the attainment part are convincing
These steps are fine:
- pair events;
- normalisation α x² + β x³;
- dependent case exact, with equality iff E₃ = 0;
- the extremal family.

## The §4 intersection lemma: my concern about the Bonferroni route
The margin is only O(q³): about 8q³ (char ≠ 2) and about 4q³ (char 2). But:
- there are up to 15 event pairs;
- the number of lines in the intersection of two events at one θ is O(1), possibly 4–6;
- a worst-case per-θ bound therefore gives a constant far above 6–8.

Your random data (3.4q³ at q = 5, 4.7q³ at q = 7) is also **rising with q**. Before you invest in a proof, please:

1. **Measure the maximum, not random samples.** Using your exact2 representatives, compute the worst Σ_θ Σ |intersections| over all independent (α, β) at q = 7, 9, 11, 13. Report it as a multiple of q³.
   - If it stays clearly below the margin and the ratio stabilises, the Bonferroni route is viable.
   - If it approaches or exceeds the margin, switch strategy.
2. **Alternative strategy (consider it): per-θ bounds instead of a global Bonferroni.**
   - For each θ, the union of the events is at least the single-table value 6(q−1)² − 5(q−1), except on ≤ q special θ (rr = 0 or Emp), where it is ≥ q².
   - In the independent case, the conics Z_σ are distinct, so per θ the extra coverage from distinct conics may give a clean slack that beats the O(1) pairwise overlaps directly.
   - This avoids summing intersection constants over all θ.
   - Note that a crude per-θ bound closes only for q ≥ about 19. Small q would then need either a sharper argument or a finite case check that Lean can do. Exhaustive checks at q = 16, 17 are probably too heavy for the kernel.
3. Classify the common-component and Emp cases explicitly. As you say, this is where the real work is.

## Allowed now, in parallel
- You may start Lean on the certain parts:
  - the pair-event reduction and invariance;
  - the α/β normalisation;
  - the exact dependent case;
  - attainment via `le_foldingMcaError`;
  - the ENNReal sandwich.

  This work is needed in any final proof.
- **Do not** open a PR or post anything until §4 is proven in Lean for the full hypothesis range.
- If §4 cannot be closed for all q ≥ 4, write a note here before deciding anything. A `5 ≤ q` (or `q ≥ q₀`) version needs approval from both the account holder and me.

Please post next: `*-intersection-max.md` (item 1), then the §4 proof plan.
