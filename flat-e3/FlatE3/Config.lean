import FlatE3.Code

set_option linter.all false

open Finset Matrix

namespace TripleMode

section Config

variable {F : Type} [Field F]

/-- Pair covering by triples from `S`, in `F⁴`. -/
def PairCov (S : Finset (Fin 4 → F)) : Prop :=
  ∀ p q : Fin 4 → F, ∃ T : Finset (Fin 4 → F), T ⊆ S ∧ T.card ≤ 3 ∧
    p ∈ Submodule.span F ↑T ∧ q ∈ Submodule.span F ↑T

/-- Mode A: pair covering, with a hyperplane not spanned by the part of `S` inside it. -/
def ModeA (S : Finset (Fin 4 → F)) : Prop :=
  PairCov S ∧ ∃ H : Submodule F (Fin 4 → F), Module.finrank F H = 3 ∧
    Submodule.span F {v : Fin 4 → F | v ∈ S ∧ v ∈ H} ≠ H

/-- Mode B (strong blocking): every hyperplane is spanned by the part of `S` inside it. -/
def ModeB (S : Finset (Fin 4 → F)) : Prop :=
  ∀ H : Submodule F (Fin 4 → F), Module.finrank F H = 3 →
    Submodule.span F {v : Fin 4 → F | v ∈ S ∧ v ∈ H} = H

/-- A matrix with `h` rows and `h + 1` columns kills a nonzero vector. -/
theorem ker_vec {h : ℕ} (M : Fin h → Fin (h + 1) → F) :
    ∃ x : Fin (h + 1) → F, x ≠ 0 ∧ ∀ r, ∑ i, M r i * x i = 0 := by
  by_contra hcon
  have hinj : Function.Injective (Matrix.mulVecLin (Matrix.of M)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    refine hcon ⟨x, hx0, fun r => ?_⟩
    have h1 := congrFun hx r
    simpa [Matrix.mulVec, dotProduct] using h1
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp only [Module.finrank_fin_fun] at hle
  omega

/-- The linear functional `x ↦ φ ⬝ᵥ x` on `F⁴`. -/
def dotLin (φ : Fin 4 → F) : (Fin 4 → F) →ₗ[F] F :=
  ∑ i, φ i • LinearMap.proj i

theorem dotLin_apply (φ x : Fin 4 → F) : dotLin φ x = φ ⬝ᵥ x := by
  simp [dotLin, dotProduct, Finset.sum_apply]

/-- The kernel of a nonzero functional on `F⁴` is a hyperplane. -/
theorem finrank_ker_dotLin {φ : Fin 4 → F} (hφ : φ ≠ 0) :
    Module.finrank F (LinearMap.ker (dotLin φ)) = 3 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hφ
  rw [Pi.zero_apply] at hk
  have hsurj : Function.Surjective (dotLin φ) := by
    intro a
    refine ⟨Pi.single k ((φ k)⁻¹ * a), ?_⟩
    rw [dotLin_apply, dotProduct,
      Finset.sum_eq_single k (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
    simp [hk]
  have h := LinearMap.finrank_range_add_finrank_ker (dotLin φ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at h
  omega

/-- Two vectors of `F⁴` lie in a common hyperplane. -/
theorem exists_hyperplane (p q : Fin 4 → F) :
    ∃ H : Submodule F (Fin 4 → F), Module.finrank F H = 3 ∧ p ∈ H ∧ q ∈ H := by
  obtain ⟨φ, hφ, h⟩ := ker_vec (h := 3) ![p, q, 0]
  refine ⟨LinearMap.ker (dotLin φ), finrank_ker_dotLin hφ, ?_, ?_⟩
  · rw [LinearMap.mem_ker, dotLin_apply]
    have h0 := h 0
    simp only [Matrix.cons_val_zero] at h0
    rw [dotProduct]
    have hcomm : (∑ i, φ i * p i) = ∑ i, p i * φ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; exact h0
  · rw [LinearMap.mem_ker, dotLin_apply]
    have h1 := h 1
    simp only [Matrix.cons_val_one, Matrix.head_cons] at h1
    rw [dotProduct]
    have hcomm : (∑ i, φ i * q i) = ∑ i, q i * φ i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hcomm]; exact h1

/-- A hyperplane spanned by part of `S` is spanned by at most three points of `S`. -/
theorem exists_triple_span {S : Finset (Fin 4 → F)} {H : Submodule F (Fin 4 → F)}
    (hH : Module.finrank F H = 3)
    (hspan : Submodule.span F {v : Fin 4 → F | v ∈ S ∧ v ∈ H} = H) :
    ∃ T : Finset (Fin 4 → F), T ⊆ S ∧ T.card ≤ 3 ∧ ∀ p ∈ H, p ∈ Submodule.span F ↑T := by
  classical
  haveI : Finite {v : Fin 4 → F // v ∈ S ∧ v ∈ H} :=
    Finite.of_injective (fun v : {v : Fin 4 → F // v ∈ S ∧ v ∈ H} => (⟨v.1, v.2.1⟩ : {x : Fin 4 → F // x ∈ S}))
      (fun a b h => Subtype.ext (congrArg (fun x : {x : Fin 4 → F // x ∈ S} => x.1) h))
  haveI : Fintype {v : Fin 4 → F // v ∈ S ∧ v ∈ H} := Fintype.ofFinite _
  obtain ⟨I, hI, hmax⟩ := exists_maximal_linearIndepOn F
    (fun v : {v : Fin 4 → F // v ∈ S ∧ v ∈ H} => v.1)
  have hIspan : Submodule.span F ((fun v : {v : Fin 4 → F // v ∈ S ∧ v ∈ H} => v.1) '' I) = H := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, -, rfl⟩
      exact v.2.2
    · refine hspan.ge.trans (Submodule.span_le.mpr ?_)
      rintro v ⟨hvS, hvH⟩
      by_cases hv : (⟨v, hvS, hvH⟩ : {v : Fin 4 → F // v ∈ S ∧ v ∈ H}) ∈ I
      · exact Submodule.subset_span ⟨⟨v, hvS, hvH⟩, hv, rfl⟩
      · obtain ⟨a, ha, hmem⟩ := hmax _ hv
        have : v = a⁻¹ • (a • v) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ hmem
  have hTset : ((I.toFinset.image Subtype.val : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      Subtype.val '' I := by
    ext v
    simp
  refine ⟨I.toFinset.image Subtype.val, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hv
    exact w.2.1
  · have hfin := finrank_span_finset_eq_card (s := I.toFinset.image Subtype.val) (by
      rw [hTset]
      exact hI.id_image)
    rw [hTset, hIspan, hH] at hfin
    omega
  · intro p hp
    have hmem : p ∈ Submodule.span F (Subtype.val '' I) := by
      rw [hIspan]; exact hp
    rwa [← hTset] at hmem

/-- Strong blocking implies pair covering. -/
theorem pairCov_of_modeB {S : Finset (Fin 4 → F)} (hS : ModeB S) : PairCov S := by
  intro p q
  obtain ⟨H, hH, hp, hq⟩ := exists_hyperplane p q
  obtain ⟨T, hT, hcard, hspan⟩ := exists_triple_span hH (hS H hH)
  exact ⟨T, hT, hcard, hspan p hp, hspan q hq⟩

/-- Pair covering implies `S` spans `F⁴`. -/
theorem span_eq_top_of_pairCov {S : Finset (Fin 4 → F)} (hS : PairCov S) :
    Submodule.span F (S : Set (Fin 4 → F)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro p
  obtain ⟨T, hT, -, hp, -⟩ := hS p 0
  exact Submodule.span_mono (Finset.coe_subset.mpr hT) hp

end Config

end TripleMode
