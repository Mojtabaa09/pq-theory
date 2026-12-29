import FlatE3.Config

set_option linter.all false

open Finset Matrix

namespace TripleMode

section Witness

open NNReal ProximityGap CoreDefinitions Code

variable {F : Type} [Field F] {ι : Type} [Fintype ι]

/-- The scalar code with parity-check columns `h i ∈ F⁴`: the words of syndrome zero. -/
def colCode (h : ι → Fin 4 → F) : Submodule F (ι → F) :=
  LinearMap.ker (Fintype.linearCombination F h)

theorem mem_colCode (h : ι → Fin 4 → F) (w : ι → F) :
    w ∈ colCode h ↔ Fintype.linearCombination F h w = 0 := LinearMap.mem_ker

/-- If the syndromes of a stack lie in the span of at most three columns, the stack is
jointly close with three errors. -/
theorem jc_of_span_cols {h : ι → Fin 4 → F} {κ : Type*} (U : κ → ι → F)
    {E : Finset ι} (hE : E.card ≤ 3)
    (hU : ∀ r, Fintype.linearCombination F h (U r) ∈ Submodule.span F (h '' ↑E)) :
    JC (colCode h) 3 U := by
  classical
  refine ⟨E, hE, fun r => ?_⟩
  have hmem : Fintype.linearCombination F h (U r) ∈
      Submodule.span F (Set.range fun i : E => h i.1) := by
    have hr := hU r
    rwa [Set.image_eq_range] at hr
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  refine ⟨U r - ∑ i : E, c i • Pi.single i.1 1, ?_, fun j hj => ?_⟩
  · rw [mem_colCode, map_sub]
    have hsyn : Fintype.linearCombination F h (∑ i : E, c i • Pi.single i.1 (1 : F)) =
        ∑ i : E, c i • h i.1 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Fintype.linearCombination_apply_single, one_smul]
    rw [hsyn, ← hc, sub_self]
  · have hzero : (∑ i : E, c i • Pi.single i.1 (1 : F)) j = 0 := by
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Pi.smul_apply, Pi.single_eq_of_ne (fun hji => hj (by rw [hji]; exact i.2)), smul_zero]
    rw [Pi.sub_apply, hzero, sub_zero]

/-- Joint closeness with three errors puts every syndrome in the span of three columns. -/
theorem syndrome_mem_of_jc {h : ι → Fin 4 → F} {κ : Type*} (U : κ → ι → F)
    (hJ : JC (colCode h) 3 U) :
    ∃ E : Finset ι, E.card ≤ 3 ∧
      ∀ r, Fintype.linearCombination F h (U r) ∈ Submodule.span F (h '' ↑E) := by
  classical
  obtain ⟨E, hE, hrows⟩ := hJ
  refine ⟨E, hE, fun r => ?_⟩
  obtain ⟨c, hc, hag⟩ := hrows r
  have hc0 : Fintype.linearCombination F h c = 0 := (mem_colCode h c).mp hc
  have hsyn : Fintype.linearCombination F h (U r) =
      ∑ i ∈ E, (U r - c) i • h i := by
    have h1 : Fintype.linearCombination F h (U r) =
        Fintype.linearCombination F h (U r - c) := by
      rw [map_sub, hc0, sub_zero]
    rw [h1, Fintype.linearCombination_apply]
    refine (Finset.sum_subset (Finset.subset_univ E) fun i _ hiE => ?_).symm
    rw [Pi.sub_apply, hag i hiE, sub_self, zero_smul]
  rw [hsyn]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Columns for a set of at most `|ι|` vectors of `F⁴`: every vector of the set is a
column, and every other column is zero. -/
theorem exists_cols (S : Finset (Fin 4 → F)) (hcard : S.card ≤ Fintype.card ι) :
    ∃ h : ι → Fin 4 → F, (∀ v ∈ S, ∃ i, h i = v) ∧ ∀ i, h i ∈ S ∨ h i = 0 := by
  classical
  obtain ⟨f⟩ : Nonempty (S ↪ ι) := Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  refine ⟨Function.extend f (fun v : S => v.1) fun _ => 0, fun v hv =>
    ⟨f ⟨v, hv⟩, f.injective.extend_apply _ _ ⟨v, hv⟩⟩, fun i => ?_⟩
  by_cases hi : ∃ v : S, f v = i
  · obtain ⟨v, rfl⟩ := hi
    exact Or.inl (by rw [f.injective.extend_apply]; exact v.2)
  · exact Or.inr (Function.extend_apply' _ _ _ hi)

/-- **The code of a Mode A or Mode B configuration.** Its affine-line CA error is `0` and
its affine-space CA error is `1` in dimension `2` (Mode A) or `3` (Mode B), at every pair
of radii with three errors. -/
theorem witness [Fintype F] [DecidableEq F] [SampleableType F]
    (S : Finset (Fin 4 → F)) (hS : ModeA S ∨ ModeB S)
    (hcard : S.card ≤ Fintype.card ι) :
    ∃ C : Submodule F (ι → F), ∀ δ_fld δ_int : ℝ≥0,
      ⌊δ_fld * Fintype.card ι⌋₊ = 3 → ⌊δ_int * Fintype.card ι⌋₊ = 3 →
      caError (AffineLineGenerator F) (C : Set (ι → F)) δ_fld δ_int = 0 ∧
      ∃ s : ℕ, 2 ≤ s ∧ s ≤ 3 ∧
        caError (AffineSpaceGenerator F s) (C : Set (ι → F)) δ_fld δ_int = 1 := by
  classical
  obtain ⟨h, hh, hh0⟩ := exists_cols (ι := ι) S hcard
  have hpair : PairCov S := hS.elim (fun hA => hA.1) pairCov_of_modeB
  -- the syndrome map is surjective, since `S` spans `F⁴`
  have hsurj : Function.Surjective (Fintype.linearCombination F h) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    apply top_unique
    rw [← span_eq_top_of_pairCov hpair]
    refine Submodule.span_mono ?_
    rintro v hv
    obtain ⟨i, hi⟩ := hh v hv
    exact ⟨i, hi⟩
  -- a stack whose syndromes lie in the span of a triple from `S` is jointly close
  have hjc : ∀ {κ : Type} (U : κ → ι → F) {T : Finset (Fin 4 → F)},
      T ⊆ S → T.card ≤ 3 →
      (∀ r, Fintype.linearCombination F h (U r) ∈ Submodule.span F ↑T) →
      JC (colCode h) 3 U := by
    intro κ U T hT hTcard hU
    choose idx hidx using fun v (hv : v ∈ T) => hh v (hT hv)
    refine jc_of_span_cols U (E := T.attach.image fun v => idx v.1 v.2)
      (Finset.card_image_le.trans (by simpa using hTcard)) fun r => ?_
    refine Submodule.span_mono ?_ (hU r)
    rintro v hv
    refine ⟨idx v hv, Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩, hidx v hv⟩
  refine ⟨colCode h, fun δ_fld δ_int hfld hint => ?_⟩
  have hne : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [Fintype.card_eq_zero] at hint
  have hclose : ∀ y : ι → F, δᵣ(y, (colCode h : Set (ι → F))) ≤ δ_fld := by
    intro y
    obtain ⟨T, hT, hTcard, hp, -⟩ := hpair (Fintype.linearCombination F h y) 0
    obtain ⟨E, hE, hr⟩ := hjc (fun _ : Unit => y) hT hTcard (fun _ => hp)
    obtain ⟨c, hc, hag⟩ := hr ()
    exact (close_iff (colCode h) δ_fld y).mpr ⟨E, by rw [hfld]; exact hE, c, hc, hag⟩
  refine ⟨caError_eq_zero_of_all _ _ _ _ fun u => ?_, ?_⟩
  · rw [jp_iff, hint]
    obtain ⟨T, hT, hTcard, hp, hq⟩ :=
      hpair (Fintype.linearCombination F h (u 0)) (Fintype.linearCombination F h (u 1))
    exact hjc u hT hTcard (Fin.forall_fin_two.mpr ⟨hp, hq⟩)
  · -- the obstructing stack, by mode
    rcases hS with ⟨-, H, hH, hHspan⟩ | hB
    · -- Mode A: syndromes a basis of the non-spanned hyperplane, `s = 2`
      obtain ⟨σ, hσspan, hσH⟩ : ∃ σ : Fin 3 → Fin 4 → F,
          Submodule.span F (Set.range σ) = H ∧ ∀ k, σ k ∈ H := by
        let b := Module.finBasisOfFinrankEq F H hH
        refine ⟨fun k => (b k).1, ?_, fun k => (b k).2⟩
        have h1 : Submodule.span F (Set.range fun k => (b k).1) =
            Submodule.map H.subtype (Submodule.span F (Set.range b)) := by
          rw [Submodule.map_span]
          congr 1
          ext v
          constructor
          · rintro ⟨k, rfl⟩
            exact ⟨b k, ⟨k, rfl⟩, rfl⟩
          · rintro ⟨w, ⟨k, rfl⟩, rfl⟩
            exact ⟨k, rfl⟩
        rw [h1, b.span_eq, Submodule.map_top, Submodule.range_subtype]
      choose u hu using fun k => hsurj (σ k)
      refine ⟨2, le_refl 2, by norm_num, ?_⟩
      refine caError_eq_one_of_bad _ _ _ _ u (fun hjp => ?_) fun x => hclose _
      have hJ := (jp_iff (colCode h) u δ_int).mp hjp
      rw [hint] at hJ
      obtain ⟨E, hE, hsyn⟩ := syndrome_mem_of_jc u hJ
      -- `H` is contained in the span of the columns of `E`, which has finrank at most `3`
      have hHle : H ≤ Submodule.span F (h '' ↑E) := by
        rw [← hσspan, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        rw [← hu k]
        exact hsyn k
      have hfin : Module.finrank F (Submodule.span F (h '' ↑E)) ≤ 3 := by
        refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
        refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
        have hnc : (↑E : Set ι).ncard = E.card := by simp
        rw [hnc]; exact hE
      have hmono := Submodule.finrank_mono hHle
      have hEq : H = Submodule.span F (h '' ↑E) :=
        Submodule.eq_of_le_of_finrank_eq hHle (by omega)
      refine hHspan (le_antisymm ?_ ?_)
      · rw [Submodule.span_le]
        rintro v ⟨-, hvH⟩
        exact hvH
      · refine hEq.le.trans (Submodule.span_le.mpr ?_)
        rintro _ ⟨i, hiE, rfl⟩
        rcases hh0 i with hiS | hi0
        · exact Submodule.subset_span (s := {v : Fin 4 → F | v ∈ S ∧ v ∈ H})
            ⟨hiS, hEq.ge (Submodule.subset_span ⟨i, hiE, rfl⟩)⟩
        · rw [hi0]
          exact Submodule.zero_mem _
    · -- Mode B: syndromes a basis of `F⁴`, `s = 3`
      obtain ⟨σ, hσspan⟩ : ∃ σ : Fin 4 → Fin 4 → F,
          Submodule.span F (Set.range σ) = ⊤ := by
        let b := Module.finBasisOfFinrankEq (n := 4) F (Fin 4 → F) (by simp [Module.finrank_fin_fun])
        exact ⟨fun k => b k, b.span_eq⟩
      choose u hu using fun k => hsurj (σ k)
      refine ⟨3, by norm_num, le_refl 3, ?_⟩
      refine caError_eq_one_of_bad _ _ _ _ u (fun hjp => ?_) fun x => hclose _
      have hJ := (jp_iff (colCode h) u δ_int).mp hjp
      rw [hint] at hJ
      obtain ⟨E, hE, hsyn⟩ := syndrome_mem_of_jc u hJ
      have htop : (⊤ : Submodule F (Fin 4 → F)) ≤ Submodule.span F (h '' ↑E) := by
        rw [← hσspan, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        rw [← hu k]
        exact hsyn k
      have hfin : Module.finrank F (Submodule.span F (h '' ↑E)) ≤ 3 := by
        refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
        refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
        have hnc : (↑E : Set ι).ncard = E.card := by simp
        rw [hnc]; exact hE
      have h4 : Module.finrank F (Fin 4 → F) ≤
          Module.finrank F (Submodule.span F (h '' ↑E)) := by
        have := Submodule.finrank_mono htop
        rwa [finrank_top] at this
      simp at h4
      omega

end Witness

end TripleMode
