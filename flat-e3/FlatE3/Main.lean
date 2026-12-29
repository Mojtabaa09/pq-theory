import FlatE3.Cycle

open Finset Matrix

namespace TripleMode

section Main

open NNReal ProximityGap CoreDefinitions Code

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- Transfer below the threshold: if no Mode A or Mode B configuration has at most
`|ι|` points, the affine-space CA error equals the affine-line CA error at three errors.
Proof route: bad pair gives both errors `1`; otherwise the far-point case of #2688
applies unless a flat obstruction exists, and a flat obstruction yields a configuration
of at most `|ι|` points (projection dichotomy). -/
theorem transfer_of_no_config {ι : Type} [Fintype ι]
    (hno : ∀ S : Finset (Fin 4 → F), ModeA S ∨ ModeB S → Fintype.card ι < S.card)
    (C : Submodule F (ι → F)) (δ_fld δ_int : ℝ≥0)
    (hfld : ⌊δ_fld * Fintype.card ι⌋₊ = 3) (hint : ⌊δ_int * Fintype.card ι⌋₊ = 3)
    (s : ℕ) (hs : 1 ≤ s) :
    caError (AffineSpaceGenerator F s) (C : Set (ι → F)) δ_fld δ_int =
      caError (AffineLineGenerator F) (C : Set (ι → F)) δ_fld δ_int := by
  sorry

/-- The `q = 2` separation: a Mode A configuration of size at most `5`, and every
Mode B configuration has size at least `7`. -/
theorem q2_separation (hF : Fintype.card F = 2) :
    (∃ S : Finset (Fin 4 → F), S.card ≤ 5 ∧ ModeA S) ∧
      ∀ S : Finset (Fin 4 → F), ModeB S → 7 ≤ S.card := by
  sorry

/-- **The three-error threshold of line-to-flat transfer for scalar codes.**
There is a number `τ` which is the least size of a Mode A (pair covering with a
non-spanned hyperplane) or Mode B (strong blocking) configuration in `F⁴`;
`τ ≤ 4 q`; at `q = 2` Mode A occurs at size at most `5` while Mode B needs at
least `7`; transfer at three errors holds for all scalar codes of length `n`
and all `s ≥ 1` iff `n < τ`; and at `n ≥ τ` some code has line error `0` and
affine-space error `1` in dimension `2` or `3`. -/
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
  intro F _ _ _ _
  classical
  -- the set of configuration sizes is nonempty (the cycle configuration)
  have hex : ∃ m, m ∈ {m : ℕ | ∃ S : Finset (Fin 4 → F), S.card = m ∧ (ModeA S ∨ ModeB S)} :=
    ⟨(cycleSet F).card, cycleSet F, rfl, Or.inl modeA_cycle⟩
  set τ := Nat.find hex with hτ
  obtain ⟨S₀, hcard₀, hS₀⟩ := Nat.find_spec hex
  have hmin : τ ∈ lowerBounds {m : ℕ | ∃ S : Finset (Fin 4 → F), S.card = m ∧ (ModeA S ∨ ModeB S)} := fun m hm => Nat.find_min' hex hm
  refine ⟨τ, ⟨⟨S₀, hcard₀, hS₀⟩, hmin⟩, ?_, ?_, fun ι _ δ_fld δ_int hfld hint => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (hmin ⟨cycleSet F, rfl, Or.inl modeA_cycle⟩).trans card_cycleSet
  · intro hF
    obtain ⟨⟨S, hScard, hSA⟩, hB⟩ := q2_separation (F := F) hF
    exact ⟨⟨S, hScard, hSA⟩, hB⟩
  · -- transfer for all codes forces `n < τ`, via the witness code
    intro htr
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨C, hC⟩ := witness (ι := ι) S₀ hS₀ (by rw [hcard₀]; exact hle)
    obtain ⟨h0, s, hs2, -, h1⟩ := hC δ_fld δ_int hfld hint
    have h3 := htr C s (by omega)
    rw [h0, h1] at h3
    exact one_ne_zero h3
  · -- below `τ`, transfer holds
    intro hlt C s hs
    refine transfer_of_no_config (fun S hS => ?_) C δ_fld δ_int hfld hint s hs
    exact lt_of_lt_of_le hlt (hmin ⟨S, rfl, hS⟩)
  · -- at `n ≥ τ`, the witness code obstructs transfer
    intro hle
    obtain ⟨C, hC⟩ := witness (ι := ι) S₀ hS₀ (by rw [hcard₀]; exact hle)
    obtain ⟨h0, s, hs2, hs3, h1⟩ := hC δ_fld δ_int hfld hint
    exact ⟨C, h0, s, hs2, hs3, h1⟩

end Main

end TripleMode
