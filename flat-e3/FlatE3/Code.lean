import ArkLib.Data.CodingTheory.ProximityGap.Errors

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

end Code
