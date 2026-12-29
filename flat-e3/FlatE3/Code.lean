import ArkLib.Data.CodingTheory.ProximityGap.Errors

set_option linter.all false

open Finset Matrix

namespace TripleMode

section Code

open NNReal

variable {ι F A : Type} [Field F] [AddCommGroup A] [Module F A]

/-- Joint closeness with `e` errors: one set of at most `e` coordinates outside which every
row agrees with a codeword. -/
def JC (C : Submodule F (ι → A)) (e : ℕ) {κ : Type*} (U : κ → ι → A) : Prop :=
  ∃ E : Finset ι, E.card ≤ e ∧ ∀ r, ∃ c ∈ C, ∀ j, j ∉ E → U r j = c j

/-- Joint closeness passes from a stack to every stack taken from its linear span. -/
theorem jc_span {C : Submodule F (ι → A)} {e : ℕ} {κ κ' : Type*} {U : κ → ι → A}
    (hU : JC C e U) (Y : κ' → ι → A) (hY : ∀ r, Y r ∈ Submodule.span F (Set.range U)) :
    JC C e Y := by
  obtain ⟨E, hE, hrows⟩ := hU
  refine ⟨E, hE, fun r => ?_⟩
  refine Submodule.span_induction (p := fun y _ => ∃ c ∈ C, ∀ j, j ∉ E → y j = c j)
    ?_ ?_ ?_ ?_ (hY r)
  · rintro _ ⟨s, rfl⟩
    exact hrows s
  · exact ⟨0, C.zero_mem, fun j _ => rfl⟩
  · rintro x y _ _ ⟨c, hc, h1⟩ ⟨c', hc', h2⟩
    exact ⟨c + c', C.add_mem hc hc', fun j hj => by
      rw [Pi.add_apply, Pi.add_apply, h1 j hj, h2 j hj]⟩
  · rintro a x _ ⟨c, hc, h1⟩
    exact ⟨a • c, C.smul_mem a hc, fun j hj => by
      rw [Pi.smul_apply, Pi.smul_apply, h1 j hj]⟩

variable [Fintype ι] [DecidableEq A]

/-- ArkLib's joint proximity of a stack at relative radius `δ` is joint closeness with
`⌊δ n⌋` errors. -/
theorem jp_iff [Nonempty ι] (C : Submodule F (ι → A)) {κ : Type*} [Fintype κ]
    (U : Code.WordStack A κ ι) (δ : ℝ≥0) :
    Code.jointProximity (C : Set (ι → A)) U δ ↔ JC C ⌊δ * Fintype.card ι⌋₊ U := by
  classical
  rw [← Code.jointAgreement_iff_jointProximity]
  constructor
  · rintro ⟨S, hS, v, hv⟩
    have h1 := (Code.relDist_floor_bound_iff_complement_bound (Fintype.card ι) S.card δ).2 hS
    refine ⟨Sᶜ, ?_, fun r => ⟨v r, (hv r).1, fun j hj => ?_⟩⟩
    · have h2 := Finset.card_le_univ S
      rw [Finset.card_compl]
      omega
    · have hjS : j ∈ S := by
        by_contra hjS
        exact hj (Finset.mem_compl.mpr hjS)
      exact ((Finset.mem_filter.mp ((hv r).2 hjS)).2).symm
  · rintro ⟨E, hE, hrows⟩
    choose v hv hagree using hrows
    refine ⟨Eᶜ, ?_, v, fun r => ⟨hv r, fun j hj => ?_⟩⟩
    · refine (Code.relDist_floor_bound_iff_complement_bound (Fintype.card ι) Eᶜ.card δ).1 ?_
      rw [Finset.card_compl]
      omega
    · rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ j, (hagree r j (Finset.mem_compl.mp hj)).symm⟩

/-- A word is `δ`-close to the code iff it agrees with a codeword outside `⌊δ n⌋`
coordinates. -/
theorem close_iff [Nonempty ι] (C : Submodule F (ι → A)) (δ : ℝ≥0) (y : ι → A) :
    δᵣ(y, (C : Set (ι → A))) ≤ δ ↔
      ∃ E : Finset ι, E.card ≤ ⌊δ * Fintype.card ι⌋₊ ∧ ∃ c ∈ C, ∀ j, j ∉ E → y j = c j := by
  classical
  constructor
  · intro hy
    obtain ⟨v, hv, hd⟩ := (Code.relCloseToCode_iff_relCloseToCodeword_of_minDist y δ).1 hy
    obtain ⟨S, hS, hagree⟩ := (Code.relCloseToWord_iff_exists_agreementCols y v δ).1 hd
    refine ⟨Sᶜ, ?_, v, hv, fun j hj => (hagree j).1 ?_⟩
    · have h2 := Finset.card_le_univ S
      rw [Finset.card_compl]
      omega
    · by_contra hjS
      exact hj (Finset.mem_compl.mpr hjS)
  · rintro ⟨E, hE, c, hc, h⟩
    have hJ : JC C ⌊δ * Fintype.card ι⌋₊ (fun _ : Fin 1 => y) := ⟨E, hE, fun _ => ⟨c, hc, h⟩⟩
    have hjp := (jp_iff C (fun _ : Fin 1 => y) δ).2 hJ
    exact ((Code.jointAgreement_iff_jointProximity (C : Set (ι → A))
      (fun _ : Fin 1 => y) δ).2 hjp).relDistFromCode_le 0

open ProximityGap CoreDefinitions Code

/-- The correlated agreement error is at most one. -/
theorem caError_le_one {S ℓ : Type} [Fintype ℓ] [SampleableType S] [Fintype S]
    (G : Generator S ℓ F) (C : Set (ι → A)) (δ_fld δ_int : ℝ≥0) :
    caError G C δ_fld δ_int ≤ 1 := by
  classical
  unfold caError
  refine iSup_le fun u => ?_
  split_ifs
  · exact bot_le
  · rw [SampleableType.prEvent_uniformSample]
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul]
    exact_mod_cast Finset.card_le_univ _

/-- A stack that is not jointly close but all of whose combinations are close gives error one. -/
theorem caError_eq_one_of_bad {S ℓ : Type} [Fintype ℓ] [SampleableType S] [Fintype S]
    [Nonempty S] (G : Generator S ℓ F) (C : Set (ι → A)) (δ_fld δ_int : ℝ≥0)
    (u : Code.WordStack A ℓ ι) (hu : ¬ Code.jointProximity C (u := u) δ_int)
    (hall : ∀ x, δᵣ(∑ j, G x j • u j, C) ≤ δ_fld) :
    caError G C δ_fld δ_int = 1 := by
  classical
  refine le_antisymm (caError_le_one G C δ_fld δ_int)
    (le_trans ?_ (prob_le_caError G C u δ_fld δ_int hu))
  rw [SampleableType.prEvent_uniformSample]
  have hall' : (Finset.univ.filter fun x : S => δᵣ(∑ j, G x j • u j, C) ≤ δ_fld)
      = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hall x
  rw [hall', Finset.card_univ]
  have hS : (Fintype.card S : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact (ENNReal.div_self hS (ENNReal.natCast_ne_top _)).ge

/-- If every stack is jointly close, the correlated agreement error is zero. -/
theorem caError_eq_zero_of_all {S ℓ : Type} [Fintype ℓ] [SampleableType S]
    (G : Generator S ℓ F) (C : Set (ι → A)) (δ_fld δ_int : ℝ≥0)
    (hall : ∀ u : Code.WordStack A ℓ ι, Code.jointProximity C (u := u) δ_int) :
    caError G C δ_fld δ_int = 0 := by
  classical
  unfold caError
  simp [hall]

/-- The correlated agreement error depends on the fold radius only through closeness. -/
theorem caError_congr_fld {S ℓ : Type} [Fintype ℓ] [SampleableType S]
    (G : Generator S ℓ F) (C : Set (ι → A)) (δ_fld δ_fld' δ_int : ℝ≥0)
    (h : ∀ y : ι → A, δᵣ(y, C) ≤ δ_fld ↔ δᵣ(y, C) ≤ δ_fld') :
    caError G C δ_fld δ_int = caError G C δ_fld' δ_int := by
  classical
  unfold caError
  have hp : ∀ u : Code.WordStack A ℓ ι,
      (fun x : S => δᵣ(∑ j, G x j • u j, C) ≤ δ_fld) =
        fun x : S => δᵣ(∑ j, G x j • u j, C) ≤ δ_fld' := fun u => funext fun x => propext (h _)
  simp only [hp]

/-- **Lemma A.** If the correlated agreement error is `0` and one seed combination of a
stack is close to the code, the stack is jointly close: otherwise that seed alone would
contribute a positive probability to the error. -/
theorem jointProximity_of_caError_zero {S ℓ : Type} [Fintype ℓ] [SampleableType S]
    [Fintype S] (G : Generator S ℓ F) (C : Set (ι → A)) (δ_fld δ_int : ℝ≥0)
    (h0 : caError G C δ_fld δ_int = 0) (u : Code.WordStack A ℓ ι) (x0 : S)
    (hclose : δᵣ(∑ j, G x0 j • u j, C) ≤ δ_fld) :
    Code.jointProximity C (u := u) δ_int := by
  classical
  by_contra hu
  have hle := prob_le_caError G C u δ_fld δ_int hu
  rw [h0, SampleableType.prEvent_uniformSample] at hle
  have hcard : 0 < (Finset.univ.filter
      fun x : S => δᵣ(∑ j, G x j • u j, C) ≤ δ_fld).card :=
    Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hclose⟩⟩
  have hpos : (0 : ENNReal) <
      ((Finset.univ.filter fun x : S => δᵣ(∑ j, G x j • u j, C) ≤ δ_fld).card : ENNReal) /
        (Fintype.card S : ENNReal) :=
    ENNReal.div_pos (by exact_mod_cast hcard.ne') (by simp)
  exact not_lt_of_ge hle hpos

/-- **Lemma C (column computation).** If a linear map `Ψ` vanishes on the code `C` and a
word `y` agrees with a codeword outside `E`, then `Ψ y` lies in the span of the columns
`Ψ (Pi.single i 1)` for `i ∈ E`. -/
theorem psi_mem_span_of_agree [DecidableEq ι] {β : Type} [AddCommGroup β] [Module F β]
    {C : Submodule F (ι → F)} {Ψ : (ι → F) →ₗ[F] β}
    (hΨ : ∀ c ∈ C, Ψ c = 0) {E : Finset ι} {y c : ι → F} (hc : c ∈ C)
    (hag : ∀ j, j ∉ E → y j = c j) :
    Ψ y ∈ Submodule.span F ((fun i => Ψ (Pi.single i 1)) '' ↑E) := by
  classical
  have hyc : Ψ y = Ψ (y - c) := by rw [map_sub, hΨ c hc, sub_zero]
  have hexp : (∑ i, (y - c) i • Pi.single i (1 : F)) = y - c := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [Pi.smul_apply]
      simp [Pi.single_apply, Ne.symm hij]
    · simp
  rw [hyc, ← hexp, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ E
  · rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · have hzi : (y - c) i = 0 := by rw [Pi.sub_apply, hag i hi, sub_self]
    rw [hzi, zero_smul, map_zero]
    exact Submodule.zero_mem _

open Module

/-- Lemma B (high codimension): if the quotient `(ι → F) ⧸ C` has dimension at least `m`,
some surjective linear map `(ι → F) → (Fin m → F)` vanishes on `C`. -/
theorem exists_surj_vanishing (C : Submodule F (ι → F)) {m : ℕ}
    (hm : m ≤ finrank F ((ι → F) ⧸ C)) :
    ∃ Ψ : (ι → F) →ₗ[F] (Fin m → F), Function.Surjective Ψ ∧ C ≤ LinearMap.ker Ψ := by
  classical
  set r := finrank F ((ι → F) ⧸ C)
  let b : Basis (Fin r) F ((ι → F) ⧸ C) := Module.finBasis F _
  let e : ((ι → F) ⧸ C) ≃ₗ[F] (Fin r → F) := b.equivFun
  let π : (Fin r → F) →ₗ[F] (Fin m → F) := LinearMap.funLeft F F (Fin.castLE hm)
  refine ⟨π ∘ₗ e.toLinearMap ∘ₗ C.mkQ, ?_, ?_⟩
  · have h1 : Function.Surjective π :=
      LinearMap.funLeft_surjective_of_injective F F _ (Fin.castLE_injective hm)
    exact h1.comp (e.surjective.comp (Submodule.mkQ_surjective C))
  · intro x hx
    simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero C).2 hx]

/-- Lemma B (low codimension): if the quotient `(ι → F) ⧸ C` has dimension at most `e`,
some set `E` of at most `e` coordinates has the property that every word agrees with a
codeword outside `E`. -/
theorem exists_small_cover (C : Submodule F (ι → F)) {e : ℕ}
    (he : finrank F ((ι → F) ⧸ C) ≤ e) :
    ∃ E : Finset ι, E.card ≤ e ∧ ∀ y : ι → F, ∃ c ∈ C, ∀ j, j ∉ E → y j = c j := by
  classical
  -- the images of the unit vectors span the quotient
  let v : ι → (ι → F) ⧸ C := fun i => C.mkQ (Pi.single i 1)
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    have h : Submodule.span F (Set.range fun i : ι => (Pi.single i (1 : F) : ι → F)) = ⊤ :=
      (Pi.basisFun F ι).span_eq
    rw [Set.range_comp' (g := C.mkQ) .., ← Submodule.map_span, h, Submodule.map_top,
      Submodule.range_mkQ]
  -- an independent subfamily with the same span
  obtain ⟨s, hsub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range v)
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range v).subset hsub
  -- choose an index for each element of `s`
  haveI := hs_fin.fintype
  choose idx hidx using fun x : s => hsub x.2
  let E : Finset ι := Finset.univ.image idx
  have hcardE : E.card ≤ e := by
    refine (Finset.card_image_le).trans ?_
    have hli : LinearIndependent F ((↑) : s → (ι → F) ⧸ C) := hs_li
    rw [Finset.card_univ]
    exact (LinearIndependent.fintype_card_le_finrank hli).trans he
  refine ⟨E, hcardE, fun y => ?_⟩
  -- `y` mod `C` is a combination of the chosen unit vectors
  have hy : C.mkQ y ∈ Submodule.span F (v '' (E : Set ι)) := by
    have hsE : s ⊆ v '' (E : Set ι) := by
      intro x hx
      refine ⟨idx ⟨x, hx⟩, ?_, hidx ⟨x, hx⟩⟩
      simp [E]
    exact Submodule.span_mono hsE (hs_span ▸ Submodule.mem_top)
  obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 hy
  have hlfun : (Finsupp.linearCombination F (fun i : ι => (Pi.single i (1 : F) : ι → F)) l) =
      fun j => l j := by
    ext j
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.single_apply]
    exact fun h => h.symm
  have hv : Finsupp.linearCombination F v l =
      C.mkQ (Finsupp.linearCombination F (fun i : ι => (Pi.single i (1 : F) : ι → F)) l) := by
    rw [Finsupp.apply_linearCombination]; rfl
  refine ⟨y - fun j => l j, ?_, fun j hj => ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (Submodule.Quotient.mk y : (ι → F) ⧸ C) = Submodule.Quotient.mk (fun j => l j) := by
      rw [← hlfun]; exact (hlc.symm.trans hv)
    rw [this, sub_self]
  · have : l j = 0 := by
      by_contra h
      exact hj (hl (Finsupp.mem_support_iff.mpr h))
    simp [this]

end Code
