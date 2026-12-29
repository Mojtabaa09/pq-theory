import FlatE3.Q2

set_option linter.all false

open Finset Matrix

namespace TripleMode

section Main

open NNReal ProximityGap CoreDefinitions Code

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- **Converse under line error `0`, below the threshold.** If no Mode A or Mode B
configuration has at most `|ι|` points and a scalar code of length `|ι|` has affine-line
CA error `0` at three errors, then its affine-space CA error is `0` for every `s ≥ 1`.
Line error `0` gives joint closeness of every pair of words (Lemma A, applied first to
`(u, -u)` at seed `1`, then to `(u, v)` at seed `0`). If the codimension is at least `4`,
a surjective projection `Ψ` vanishing on the code (Lemma B) turns the columns
`Ψ (Pi.single i 1)` into a Mode A or Mode B configuration of at most `|ι|` points
(Lemma C), a contradiction; if the codimension is at most `3`, one error set of at most
three coordinates works for every stack (Lemma B). -/
theorem space_error_zero_of_line_error_zero {ι : Type} [Fintype ι]
    (hno : ∀ S : Finset (Fin 4 → F), ModeA S ∨ ModeB S → Fintype.card ι < S.card)
    (C : Submodule F (ι → F)) (δ_fld δ_int : ℝ≥0)
    (hfld : ⌊δ_fld * Fintype.card ι⌋₊ = 3) (hint : ⌊δ_int * Fintype.card ι⌋₊ = 3)
    (hline : caError (AffineLineGenerator F) (C : Set (ι → F)) δ_fld δ_int = 0)
    (s : ℕ) (hs : 1 ≤ s) :
    caError (AffineSpaceGenerator F s) (C : Set (ι → F)) δ_fld δ_int = 0 := by
  classical
  haveI : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [Fintype.card_eq_zero] at hint
  -- the zero word is close, and line error `0` makes every word close
  have hzero : δᵣ((0 : ι → F), (C : Set (ι → F))) ≤ δ_fld :=
    (close_iff C δ_fld 0).mpr ⟨∅, by simp [hfld], 0, C.zero_mem, fun j _ => rfl⟩
  have hclose : ∀ u : ι → F, δᵣ(u, (C : Set (ι → F))) ≤ δ_fld := by
    intro u
    have hseed : (∑ j, AffineLineGenerator F (1 : F) j • ![u, -u] j) = 0 := by
      simp [Fin.sum_univ_two]
    have hjp := jointProximity_of_caError_zero (AffineLineGenerator F) (C : Set (ι → F))
      δ_fld δ_int hline ![u, -u] (1 : F) (by rw [hseed]; exact hzero)
    have hJ : JC C 3 ![u, -u] := by
      have h := (jp_iff C ![u, -u] δ_int).mp hjp
      rwa [hint] at h
    obtain ⟨E, hE, hrows⟩ := hJ
    obtain ⟨c, hc, hag⟩ := hrows 0
    exact (close_iff C δ_fld u).mpr ⟨E, by rw [hfld]; exact hE, c, hc, hag⟩
  -- line error `0` makes every pair of words jointly close with three errors
  have hpair : ∀ u v : ι → F, JC C 3 ![u, v] := by
    intro u v
    have hseed : (∑ j, AffineLineGenerator F (0 : F) j • ![u, v] j) = u := by
      simp [Fin.sum_univ_two]
    have hjp := jointProximity_of_caError_zero (AffineLineGenerator F) (C : Set (ι → F))
      δ_fld δ_int hline ![u, v] (0 : F) (by rw [hseed]; exact hclose u)
    have h := (jp_iff C ![u, v] δ_int).mp hjp
    rwa [hint] at h
  by_cases hcod : 4 ≤ Module.finrank F ((ι → F) ⧸ C)
  · -- high codimension: the projected columns form a configuration
    obtain ⟨Ψ, hΨsurj, hΨker⟩ := exists_surj_vanishing C hcod
    have hΨC : ∀ c ∈ C, Ψ c = 0 := fun c hc => hΨker hc
    set b : ι → Fin 4 → F := fun i => Ψ (Pi.single i 1) with hb
    set S : Finset (Fin 4 → F) := Finset.univ.image b with hS
    have hpairCov : PairCov S := by
      intro p q
      obtain ⟨u, hu⟩ := hΨsurj p
      obtain ⟨v, hv⟩ := hΨsurj q
      obtain ⟨E, hE, hrows⟩ := hpair u v
      refine ⟨E.image b, ?_, Finset.card_image_le.trans hE, ?_, ?_⟩
      · intro w hw
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      · obtain ⟨c, hc, hag⟩ := hrows 0
        have hmem := psi_mem_span_of_agree (Ψ := Ψ) hΨC hc hag
        rw [← hu]
        refine Submodule.span_mono ?_ hmem
        rw [Finset.coe_image]
      · obtain ⟨c, hc, hag⟩ := hrows 1
        have hmem := psi_mem_span_of_agree (Ψ := Ψ) hΨC hc hag
        rw [← hv]
        refine Submodule.span_mono ?_ hmem
        rw [Finset.coe_image]
    have hmode : ModeA S ∨ ModeB S := by
      by_cases hB : ModeB S
      · exact Or.inr hB
      · refine Or.inl ⟨hpairCov, ?_⟩
        unfold ModeB at hB
        push Not at hB
        exact hB
    have hlt := hno S hmode
    have hcard : S.card ≤ Fintype.card ι :=
      Finset.card_image_le.trans (by rw [Finset.card_univ])
    omega
  · -- low codimension: one small error set works for every stack
    obtain ⟨E, hE, hcover⟩ := exists_small_cover C (e := 3) (by omega)
    refine caError_eq_zero_of_all _ _ _ _ fun U => ?_
    rw [jp_iff, hint]
    exact ⟨E, hE, fun r => hcover (U r)⟩

/-- **The three-error threshold of line-to-flat transfer for codes with line error `0`.**
There is a number `τ` which is the least size of a Mode A (pair covering with a
non-spanned hyperplane) or Mode B (strong blocking) configuration in `F⁴`;
`τ ≤ 4 q`; at `q = 2` Mode A occurs at size at most `5` while Mode B needs at
least `7`; for codes of length `n` with affine-line CA error `0` at three errors,
affine-space CA error `0` for all `s ≥ 1` holds for every such code iff `n < τ`;
and at `n ≥ τ` some code has line error `0` and affine-space error `1` in dimension
`2` or `3`. The dimension `m = 4` is quantified abstractly at the root. -/
theorem result :
    ∀ (m : ℕ), m = 4 →
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F],
      ∃ τ : ℕ,
        IsLeast {k : ℕ | ∃ S : Finset (Fin m → F), S.card = k ∧
          (((∀ p q : Fin m → F, ∃ T : Finset (Fin m → F), T ⊆ S ∧
                T.card ≤ 3 ∧ p ∈ Submodule.span F ↑T ∧
                q ∈ Submodule.span F ↑T) ∧
            ∃ H : Submodule F (Fin m → F), Module.finrank F H = 3 ∧
              Submodule.span F {v : Fin m → F | v ∈ S ∧ v ∈ H} ≠ H) ∨
           (∀ H : Submodule F (Fin m → F), Module.finrank F H = 3 →
              Submodule.span F {v : Fin m → F | v ∈ S ∧ v ∈ H} = H))} τ ∧
        τ ≤ 4 * Fintype.card F ∧
        (Fintype.card F = 2 →
          (∃ S : Finset (Fin m → F), S.card ≤ 5 ∧
            (∀ p q : Fin m → F, ∃ T : Finset (Fin m → F), T ⊆ S ∧
                T.card ≤ 3 ∧ p ∈ Submodule.span F ↑T ∧
                q ∈ Submodule.span F ↑T) ∧
            ∃ H : Submodule F (Fin m → F), Module.finrank F H = 3 ∧
              Submodule.span F {v : Fin m → F | v ∈ S ∧ v ∈ H} ≠ H) ∧
          ∀ S : Finset (Fin m → F),
            (∀ H : Submodule F (Fin m → F), Module.finrank F H = 3 →
              Submodule.span F {v : Fin m → F | v ∈ S ∧ v ∈ H} = H) →
            7 ≤ S.card) ∧
        ∀ (ι : Type) [Fintype ι] (δ_fld δ_int : ℝ≥0),
          ⌊δ_fld * Fintype.card ι⌋₊ = 3 → ⌊δ_int * Fintype.card ι⌋₊ = 3 →
          ((∀ (C : Submodule F (ι → F)),
              ProximityGap.caError (CoreDefinitions.AffineLineGenerator F)
                  (C : Set (ι → F)) δ_fld δ_int = 0 →
              ∀ s : ℕ, 1 ≤ s →
                ProximityGap.caError (CoreDefinitions.AffineSpaceGenerator F s)
                    (C : Set (ι → F)) δ_fld δ_int = 0) ↔
            Fintype.card ι < τ) ∧
          (τ ≤ Fintype.card ι →
            ∃ C : Submodule F (ι → F),
              ProximityGap.caError (CoreDefinitions.AffineLineGenerator F)
                  (C : Set (ι → F)) δ_fld δ_int = 0 ∧
                ∃ s : ℕ, 2 ≤ s ∧ s ≤ 3 ∧
                  ProximityGap.caError
                      (CoreDefinitions.AffineSpaceGenerator F s)
                      (C : Set (ι → F)) δ_fld δ_int = 1) := by
  intro m hm
  subst hm
  intro F _ _ _ _
  classical
  -- the set of configuration sizes is nonempty (the cycle configuration);
  -- `τ` is its least element, i.e. the minimal Mode A / Mode B configuration size
  have hex : ∃ k, k ∈ {k : ℕ | ∃ S : Finset (Fin 4 → F), S.card = k ∧ (ModeA S ∨ ModeB S)} :=
    ⟨(cycleSet F).card, cycleSet F, rfl, Or.inl modeA_cycle⟩
  set τ := Nat.find hex with hτ
  obtain ⟨S₀, hcard₀, hS₀⟩ := Nat.find_spec hex
  have hmin : τ ∈ lowerBounds {k : ℕ | ∃ S : Finset (Fin 4 → F), S.card = k ∧ (ModeA S ∨ ModeB S)} :=
    fun k hk => Nat.find_min' hex hk
  refine ⟨τ, ⟨⟨S₀, hcard₀, hS₀⟩, hmin⟩, ?_, ?_, fun ι _ δ_fld δ_int hfld hint => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact (hmin ⟨cycleSet F, rfl, Or.inl modeA_cycle⟩).trans card_cycleSet
  · intro hF
    obtain ⟨⟨S, hScard, hSA⟩, hB⟩ := q2_separation (F := F) hF
    exact ⟨⟨S, hScard, hSA⟩, hB⟩
  · -- transfer for every line-error-`0` code forces `n < τ`, via the witness code
    intro htr
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨C, hC⟩ := witness (ι := ι) S₀ hS₀ (by rw [hcard₀]; exact hle)
    obtain ⟨h0, s, hs2, -, h1⟩ := hC δ_fld δ_int hfld hint
    have h3 := htr C h0 s (by omega)
    rw [h1] at h3
    exact one_ne_zero h3
  · -- below `τ`, every line-error-`0` code has space error `0`
    intro hlt C hline s hs
    refine space_error_zero_of_line_error_zero (fun S hS => ?_) C δ_fld δ_int hfld hint
      hline s hs
    exact lt_of_lt_of_le hlt (hmin ⟨S, rfl, hS⟩)
  · -- at `n ≥ τ`, the witness code obstructs transfer
    intro hle
    obtain ⟨C, hC⟩ := witness (ι := ι) S₀ hS₀ (by rw [hcard₀]; exact hle)
    obtain ⟨h0, s, hs2, hs3, h1⟩ := hC δ_fld δ_int hfld hint
    exact ⟨C, h0, s, hs2, hs3, h1⟩

end Main

end TripleMode
