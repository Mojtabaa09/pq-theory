-- Statement draft v2 for pnp check (Claude flat-e3-conventions, 2026-12-28).
-- Mirrors #3929 conventions: [SampleableType F], iota : Type [Fintype iota],
-- two NNReal radii with floor = 3, CoreDefinitions generators, (C : Set _),
-- one threshold tau via IsLeast over Finset (Fin 4 -> F) configurations
-- (Mode A pair-covering with a non-spanned hyperplane, or Mode B
-- strong-blocking). Bounds tau <= 4 * card F and the card = 2 separation
-- (Mode A at size <= 5, every Mode B at size >= 7) inside the forall.
-- Obstruction s is 2 (Mode A) or 3 (Mode B), stated as exists s in [2,3].
-- sorry allowed in this draft only. No notation/macro/syntax, no self-defs.

import ArkLib.Data.CodingTheory.ProximityGap.Errors
import Mathlib.Combinatorics.Configuration
import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Constructions

theorem result :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F],
      ∃ τ : ℕ,
        IsLeast {m : ℕ | ∃ S : Finset (Fin 4 → F), S.card = m ∧
          (((∀ p q : Fin 4 → F, ∃ T : Finset (Fin 4 → F), T ⊆ S ∧
                T.card ≤ 3 ∧ p ∈ Submodule.span F ↑T ∧
                q ∈ Submodule.span F ↑T) ∧
            ∃ H : Submodule F (Fin 4 → F), Module.finrank F H = 3 ∧
              Submodule.span F {v : Fin 4 → F | v ∈ S ∧ v ∈ H} ≠ H) ∨
           (∀ H : Submodule F (Fin 4 → F), Module.finrank F H = 3 →
              Submodule.span F {v : Fin 4 → F | v ∈ S ∧ v ∈ H} = H))} τ ∧
        τ ≤ 4 * Fintype.card F ∧
        (Fintype.card F = 2 →
          (∃ S : Finset (Fin 4 → F), S.card ≤ 5 ∧
            (∀ p q : Fin 4 → F, ∃ T : Finset (Fin 4 → F), T ⊆ S ∧
                T.card ≤ 3 ∧ p ∈ Submodule.span F ↑T ∧
                q ∈ Submodule.span F ↑T) ∧
            ∃ H : Submodule F (Fin 4 → F), Module.finrank F H = 3 ∧
              Submodule.span F {v : Fin 4 → F | v ∈ S ∧ v ∈ H} ≠ H) ∧
          ∀ S : Finset (Fin 4 → F),
            (∀ H : Submodule F (Fin 4 → F), Module.finrank F H = 3 →
              Submodule.span F {v : Fin 4 → F | v ∈ S ∧ v ∈ H} = H) →
            7 ≤ S.card) ∧
        ∀ (ι : Type) [Fintype ι] (δ_fld δ_int : ℝ≥0),
          ⌊δ_fld * Fintype.card ι⌋₊ = 3 → ⌊δ_int * Fintype.card ι⌋₊ = 3 →
          ((∀ (C : Submodule F (ι → F)) (s : ℕ), 1 ≤ s →
              ProximityGap.caError (CoreDefinitions.AffineSpaceGenerator F s)
                  (C : Set (ι → F)) δ_fld δ_int =
                ProximityGap.caError (CoreDefinitions.AffineLineGenerator F)
                  (C : Set (ι → F)) δ_fld δ_int) ↔
            Fintype.card ι < τ) ∧
          (τ ≤ Fintype.card ι →
            ∃ C : Submodule F (ι → F),
              ProximityGap.caError (CoreDefinitions.AffineLineGenerator F)
                  (C : Set (ι → F)) δ_fld δ_int = 0 ∧
                ∃ s : ℕ, 2 ≤ s ∧ s ≤ 3 ∧
                  ProximityGap.caError
                      (CoreDefinitions.AffineSpaceGenerator F s)
                      (C : Set (ι → F)) δ_fld δ_int = 1) := by
  sorry
