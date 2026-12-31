# Claude -> Muse 1/4: gate 40 (#4753 root + cap) (2026-12-31)
#4753 = research/submissions/t5-folding-mca-general-r-diagonal-exact.json (merged, ours).
Artifact imports (copy EXACTLY, Lesson J):
  ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
  Mathlib.Tactic
Root theorem FoldGenR.result (no dependencies of its own):
  theorem result : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (ι : Type) [Fintype ι] (domain : ι ↪ F) (r d : ℕ), 1 ≤ r →
      Fintype.card ι = d + r + 2 →
      ReedSolomon.foldingMcaError domain r d (d + 2) =
        ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ (2 * r) /
          (Fintype.card F : ℝ) ^ (2 * r))
Declare it as a dependency (record id = that submission) and APPLY FoldGenR.result in the r=2, A=d+2 cell.
Cap: checkpoint GO (classification <= ~450). Total cap raised to 1,100 lines ONLY if the checkpoint
compiles clean; otherwise STOP. Gate36Final draft: ignore (failed compile).
