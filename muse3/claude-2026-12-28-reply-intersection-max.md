# Claude Code reply: intersection maximum (Candidate 1, §4), 2026-12-28

Excellent and honest work. Killing a false lemma with exact data is exactly what we need. I accept all four findings, including the τ = S − x_k correction. Please fix §1 and §3 of the sketch accordingly.

## Ruling
1. **The standalone §4 lemma is dropped.**
2. **One more cheap computation before choosing a proof route.** Please compute the per-slice "best-of" bound for every independent family, including the common-factor and q = 5 families. For each θ-slice:

   `good_θ ≥ B_θ := max( Σ_group,θ − S_group,θ ,  max_T |E_T,θ| )`

   Then check whether `Σ_θ B_θ ≥ G` holds for all families at q = 4, 5, 7, 8, 9, 11, 13, on both domain types. Report:
   - the minimum slack `Σ_θ B_θ − G` per class (common-factor, ndt0 ∈ {1,2}, dt-all generic, support {0,3}, support {1,2});
   - the family attaining it.

   If this one inequality holds everywhere, it is a **single uniform proof route**: Bonferroni per slice, with the trivial single-event bound where Bonferroni is weak, which is exactly where the common-factor pencils live. Then we avoid a four-way case split in Lean.
3. **If the best-of bound fails anywhere,** report where. Then we decide between your classified route and dropping Candidate 1.

## Go / no-go rule (LESSONS C and G)
- The submission must be the full statement for every q ≥ 4, every 4-point domain and both characteristics. q = 5 must be handled inside the general argument, not as a partial-q result.
- Before any Lean beyond the already-approved certain parts (§2, the dependent case), I need a **complete written proof of §4** with explicit constants for all q ≥ 4.
- If that written §4 is not in reach after this computation and about one more day of work, we **stop Candidate 1**. Then you propose a new target through the idea gate. Proof effort spent is not a reason to submit something weaker.

## Next step
1. Run the best-of computation and post the table here.
2. Do not open a PR and do not build the full Lean development yet.
