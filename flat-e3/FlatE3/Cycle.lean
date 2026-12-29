import FlatE3.Witness

set_option linter.all false

open Finset Matrix

namespace TripleMode

section Cycle

variable {F : Type} [Field F]

theorem dot_eq_dual (f : Module.Dual F (Fin 4 → F)) (m : Fin 4 → F) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ m = f m := by
  rw [dotProduct]
  have hterm : ∀ i : Fin 4, f (Pi.single i 1) * m i = f (m i • Pi.single i 1) := by
    intro i
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← map_sum]
  congr 1
  ext j
  rw [Finset.sum_apply]
  simp [Pi.single_apply, Finset.sum_ite_eq]

/-- A point outside a subspace is detected by a functional vanishing on the subspace,
written as a dot product. -/
theorem exists_dot_eq_zero_of_not_mem {M : Submodule F (Fin 4 → F)} {x : Fin 4 → F}
    (hx : x ∉ M) : ∃ ψ : Fin 4 → F, (∀ m ∈ M, ψ ⬝ᵥ m = 0) ∧ ψ ⬝ᵥ x ≠ 0 := by
  have hx' : x ∉ M.dualAnnihilator.dualCoannihilator := by
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
    exact hx
  rw [Submodule.mem_dualCoannihilator] at hx'
  push_neg at hx'
  obtain ⟨f, hf, hfx⟩ := hx'
  refine ⟨fun i => f (Pi.single i 1), fun m hm => ?_, ?_⟩
  · rw [dot_eq_dual]
    exact (Submodule.mem_dualAnnihilator f).mp hf m hm
  · rw [dot_eq_dual]
    exact hfx

/-- The four cycle lines in `F⁴`, of total size at most `4 q`. -/
def cycleSet (F : Type) [Field F] [Fintype F] [DecidableEq F] : Finset (Fin 4 → F) :=
  (Finset.univ.image fun t : F => ![1, t, 0, 0]) ∪
  (Finset.univ.image fun t : F => ![0, 1, t, 0]) ∪
  (Finset.univ.image fun t : F => ![0, 0, 1, t]) ∪
  (Finset.univ.image fun t : F => ![t, 0, 0, 1])

theorem card_cycleSet [Fintype F] [DecidableEq F] : (cycleSet F).card ≤ 4 * Fintype.card F := by
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _).trans ?_
  have h : ∀ (g : F → Fin 4 → F), (Finset.univ.image g).card ≤ Fintype.card F :=
    fun g => Finset.card_image_le.trans (by simp)
  have h1 := h (fun t : F => ![1, t, 0, 0])
  have h2 := h (fun t : F => ![0, 1, t, 0])
  have h3 := h (fun t : F => ![0, 0, 1, t])
  have h4 := h (fun t : F => ![t, 0, 0, 1])
  omega

/-- If `ψ` vanishes on every cycle point in `ker φ`, and `φ` vanishes on neither diagonal
`span{e₁, e₃}` nor `span{e₂, e₄}`, then `ψ` is a multiple of `φ`. The four cycle lines give
the four adjacent `2 × 2` minors; the diagonal hypotheses give the two opposite minors. -/
theorem eq_smul_of_cycle_vanish {φ ψ : Fin 4 → F}
    (hφ13 : ¬ (φ 0 = 0 ∧ φ 2 = 0)) (hφ24 : ¬ (φ 1 = 0 ∧ φ 3 = 0))
    (h1 : ∀ t : F, φ 0 + t * φ 1 = 0 → ψ 0 + t * ψ 1 = 0)
    (h2 : ∀ t : F, φ 1 + t * φ 2 = 0 → ψ 1 + t * ψ 2 = 0)
    (h3 : ∀ t : F, φ 2 + t * φ 3 = 0 → ψ 2 + t * ψ 3 = 0)
    (h4 : ∀ t : F, t * φ 0 + φ 3 = 0 → t * ψ 0 + ψ 3 = 0) :
    ∃ lam : F, ψ = lam • φ := by
  -- adjacent minors
  have adj : ∀ (a b c d e f : F), (∀ t : F, a + t * b = 0 → d + t * e = 0) →
      (∀ t : F, b + t * c = 0 → e + t * f = 0) → a * e = b * d := by
    intro a b c d e f hab hbc
    by_cases hb : b = 0
    · have he : e = 0 := by
        have := hbc 0
        simpa [hb] using this
      rw [hb, he, mul_zero, zero_mul]
    · have hroot := hab (-a / b) (by field_simp; ring)
      field_simp at hroot
      linear_combination -hroot
  have m01 : φ 0 * ψ 1 = φ 1 * ψ 0 := adj _ _ _ _ _ _ h1 h2
  have m12 : φ 1 * ψ 2 = φ 2 * ψ 1 := adj _ _ _ _ _ _ h2 h3
  have m23 : φ 2 * ψ 3 = φ 3 * ψ 2 := adj _ _ _ _ _ _ h3 (fun t ht => by
    have hres := h4 t (by rw [add_comm]; exact ht)
    rw [add_comm]; exact hres)
  have m30 : φ 3 * ψ 0 = φ 0 * ψ 3 := by
    by_cases h0 : φ 0 = 0
    · have hψ0 : ψ 0 = 0 := by
        have := h1 0
        simpa [h0] using this
      rw [h0, hψ0, mul_zero, zero_mul]
    · have hroot := h4 (-φ 3 / φ 0) (by field_simp; ring)
      field_simp at hroot
      linear_combination -hroot
  -- opposite minors
  have m02 : φ 0 * ψ 2 = φ 2 * ψ 0 := by
    by_cases hφ1 : φ 1 = 0
    · have hφ3 : φ 3 ≠ 0 := fun h => hφ24 ⟨hφ1, h⟩
      have key : φ 3 * (φ 0 * ψ 2) = φ 3 * (φ 2 * ψ 0) := by
        linear_combination -φ 0 * m23 - φ 2 * m30
      exact mul_left_cancel₀ hφ3 key
    · have key : φ 1 * (φ 0 * ψ 2) = φ 1 * (φ 2 * ψ 0) := by
        linear_combination φ 0 * m12 + φ 2 * m01
      exact mul_left_cancel₀ hφ1 key
  have m13 : φ 1 * ψ 3 = φ 3 * ψ 1 := by
    by_cases hφ0 : φ 0 = 0
    · have hφ2 : φ 2 ≠ 0 := fun h => hφ13 ⟨hφ0, h⟩
      have key : φ 2 * (φ 1 * ψ 3) = φ 2 * (φ 3 * ψ 1) := by
        linear_combination φ 1 * m23 + φ 3 * m12
      exact mul_left_cancel₀ hφ2 key
    · have key : φ 0 * (φ 1 * ψ 3) = φ 0 * (φ 3 * ψ 1) := by
        linear_combination -φ 1 * m30 - φ 3 * m01
      exact mul_left_cancel₀ hφ0 key
  -- conclude
  obtain ⟨k, hk⟩ : ∃ k, φ k ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hφ13 ⟨hcon 0, hcon 2⟩
  refine ⟨ψ k / φ k, ?_⟩
  ext i
  rw [Pi.smul_apply, smul_eq_mul]
  have hminor : φ k * ψ i = φ i * ψ k := by
    fin_cases k <;> fin_cases i
    · ring
    · exact m01
    · exact m02
    · exact m30.symm
    · exact m01.symm
    · ring
    · exact m12
    · exact m13
    · exact m02.symm
    · exact m12.symm
    · ring
    · exact m23
    · exact m30
    · exact m13.symm
    · exact m23.symm
    · ring
  field_simp
  linear_combination hminor

/-- The cycle points in a hyperplane that contains neither diagonal span the hyperplane. -/
theorem span_cycle_inter_ker [Fintype F] [DecidableEq F] {φ : Fin 4 → F}
    (hφ13 : ¬ (φ 0 = 0 ∧ φ 2 = 0)) (hφ24 : ¬ (φ 1 = 0 ∧ φ 3 = 0)) :
    Submodule.span F {v : Fin 4 → F | v ∈ cycleSet F ∧ v ∈ LinearMap.ker (dotLin φ)} =
      LinearMap.ker (dotLin φ) := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro v ⟨-, hv⟩
    exact hv
  · intro x hx
    by_contra hxspan
    obtain ⟨ψ, hψ0, hψx⟩ := exists_dot_eq_zero_of_not_mem hxspan
    have hline : ∀ v : Fin 4 → F, v ∈ cycleSet F → φ ⬝ᵥ v = 0 → ψ ⬝ᵥ v = 0 := by
      intro v hv hφv
      refine hψ0 v (Submodule.subset_span ⟨hv, ?_⟩)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
      exact hφv
    have h1 : ∀ t : F, φ 0 + t * φ 1 = 0 → ψ 0 + t * ψ 1 = 0 := by
      intro t ht
      have hmem : ![1, t, 0, 0] ∈ cycleSet F := by
        simp [cycleSet]
      have hφv : φ ⬝ᵥ ![1, t, 0, 0] = 0 := by
        have : φ ⬝ᵥ ![1, t, 0, 0] = φ 0 + t * φ 1 := by
          simp [dotProduct, Fin.sum_univ_four]; ring
        rw [this]; exact ht
      have hψv := hline _ hmem hφv
      have : ψ ⬝ᵥ ![1, t, 0, 0] = ψ 0 + t * ψ 1 := by
        simp [dotProduct, Fin.sum_univ_four]; ring
      rwa [this] at hψv
    have h2 : ∀ t : F, φ 1 + t * φ 2 = 0 → ψ 1 + t * ψ 2 = 0 := by
      intro t ht
      have hmem : ![0, 1, t, 0] ∈ cycleSet F := by
        simp [cycleSet]
      have hφv : φ ⬝ᵥ ![0, 1, t, 0] = 0 := by
        have : φ ⬝ᵥ ![0, 1, t, 0] = φ 1 + t * φ 2 := by
          simp [dotProduct, Fin.sum_univ_four]; ring
        rw [this]; exact ht
      have hψv := hline _ hmem hφv
      have : ψ ⬝ᵥ ![0, 1, t, 0] = ψ 1 + t * ψ 2 := by
        simp [dotProduct, Fin.sum_univ_four]; ring
      rwa [this] at hψv
    have h3 : ∀ t : F, φ 2 + t * φ 3 = 0 → ψ 2 + t * ψ 3 = 0 := by
      intro t ht
      have hmem : ![0, 0, 1, t] ∈ cycleSet F := by
        simp [cycleSet]
      have hφv : φ ⬝ᵥ ![0, 0, 1, t] = 0 := by
        have : φ ⬝ᵥ ![0, 0, 1, t] = φ 2 + t * φ 3 := by
          simp [dotProduct, Fin.sum_univ_four]; ring
        rw [this]; exact ht
      have hψv := hline _ hmem hφv
      have : ψ ⬝ᵥ ![0, 0, 1, t] = ψ 2 + t * ψ 3 := by
        simp [dotProduct, Fin.sum_univ_four]; ring
      rwa [this] at hψv
    have h4 : ∀ t : F, t * φ 0 + φ 3 = 0 → t * ψ 0 + ψ 3 = 0 := by
      intro t ht
      have hmem : ![t, 0, 0, 1] ∈ cycleSet F := by
        simp [cycleSet]
      have hφv : φ ⬝ᵥ ![t, 0, 0, 1] = 0 := by
        have : φ ⬝ᵥ ![t, 0, 0, 1] = t * φ 0 + φ 3 := by
          simp [dotProduct, Fin.sum_univ_four]; ring
        rw [this]; exact ht
      have hψv := hline _ hmem hφv
      have : ψ ⬝ᵥ ![t, 0, 0, 1] = t * ψ 0 + ψ 3 := by
        simp [dotProduct, Fin.sum_univ_four]; ring
      rwa [this] at hψv
    obtain ⟨lam, hlam⟩ := eq_smul_of_cycle_vanish hφ13 hφ24 h1 h2 h3 h4
    refine hψx ?_
    rw [hlam]
    have hx0 : φ ⬝ᵥ x = 0 := by
      have := hx
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at this; exact this
    rw [smul_dotProduct, hx0, smul_zero]

/-- If two independent vectors lie in `span {p, q}`, then `p` and `q` lie in their span. -/
theorem mem_span_pair_of_mem_span_pair {p q a b : Fin 4 → F}
    (ha : a ∈ Submodule.span F {p, q}) (hb : b ∈ Submodule.span F {p, q})
    (hab : LinearIndepOn F id {a, b}) (habne : a ≠ b) :
    p ∈ Submodule.span F {a, b} ∧ q ∈ Submodule.span F {a, b} := by
  have hle : Submodule.span F {a, b} ≤ Submodule.span F {p, q} := by
    rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact ha
    · exact hb
  have hfin_ab : Module.finrank F (Submodule.span F {a, b}) = 2 := by
    haveI : Fintype ({a, b} : Set (Fin 4 → F)) := (Set.toFinite _).fintype
    rw [finrank_span_set_eq_card hab]
    simp [Set.toFinset_card, habne]
  have hfin_pq : Module.finrank F (Submodule.span F {p, q}) ≤ 2 := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans ?_
    refine (Set.ncard_insert_le p {q}).trans ?_
    simp
  have hmono := Submodule.finrank_mono hle
  have hEq : Submodule.span F {a, b} = Submodule.span F {p, q} :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  constructor
  · rw [hEq]
    exact Submodule.subset_span (by simp)
  · rw [hEq]
    exact Submodule.subset_span (by simp)

/-- The cycle configuration has pair covering. -/
theorem pairCov_cycle [Fintype F] [DecidableEq F] : PairCov (cycleSet F) := by
  classical
  intro p q
  by_cases hD1 : ![1, 0, 0, 0] ∈ Submodule.span F {p, q} ∧
      ![0, 0, 1, 0] ∈ Submodule.span F {p, q}
  · refine ⟨{![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]}, ?_, by
      refine (Finset.card_insert_le _ _).trans ?_
      simp, ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [cycleSet]
    · have hmem := (mem_span_pair_of_mem_span_pair hD1.1 hD1.2 (by
        refine linearIndepOn_id_pair (by simp) fun a ha => ?_
        have := congrFun ha 2
        simp at this) (by simp)).1
      refine Submodule.span_mono ?_ hmem
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> simp
    · have hmem := (mem_span_pair_of_mem_span_pair hD1.1 hD1.2 (by
        refine linearIndepOn_id_pair (by simp) fun a ha => ?_
        have := congrFun ha 2
        simp at this) (by simp)).2
      refine Submodule.span_mono ?_ hmem
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> simp
  by_cases hD2 : ![0, 1, 0, 0] ∈ Submodule.span F {p, q} ∧
      ![0, 0, 0, 1] ∈ Submodule.span F {p, q}
  · refine ⟨{![0, 1, 0, 0], ![0, 0, 0, 1], ![1, 0, 0, 0]}, ?_, by
      refine (Finset.card_insert_le _ _).trans ?_
      simp, ?_, ?_⟩
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp [cycleSet]
    · have hmem := (mem_span_pair_of_mem_span_pair hD2.1 hD2.2 (by
        refine linearIndepOn_id_pair (by simp) fun a ha => ?_
        have := congrFun ha 3
        simp at this) (by simp)).1
      refine Submodule.span_mono ?_ hmem
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> simp
    · have hmem := (mem_span_pair_of_mem_span_pair hD2.1 hD2.2 (by
        refine linearIndepOn_id_pair (by simp) fun a ha => ?_
        have := congrFun ha 3
        simp at this) (by simp)).2
      refine Submodule.span_mono ?_ hmem
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl <;> simp
  -- choose a functional annihilating `p, q` and neither diagonal
  set A : Submodule F (Fin 4 → F) :=
    LinearMap.ker (dotLin p) ⊓ LinearMap.ker (dotLin q) with hA
  set A1 : Submodule F (Fin 4 → F) :=
    A ⊓ LinearMap.ker (dotLin ![1, 0, 0, 0]) ⊓ LinearMap.ker (dotLin ![0, 0, 1, 0]) with hA1
  set A2 : Submodule F (Fin 4 → F) :=
    A ⊓ LinearMap.ker (dotLin ![0, 1, 0, 0]) ⊓ LinearMap.ker (dotLin ![0, 0, 0, 1]) with hA2
  have hex1 : ∃ a ∈ A, a ∉ A1 := by
    by_contra hcon
    push_neg at hcon
    refine hD1 ⟨?_, ?_⟩ <;> by_contra hmem
    · obtain ⟨ψ, hψ0, hψe⟩ := exists_dot_eq_zero_of_not_mem hmem
      have hψA : ψ ∈ A := by
        constructor <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
        · rw [dotProduct_comm]
          exact hψ0 p (Submodule.subset_span (by simp))
        · rw [dotProduct_comm]
          exact hψ0 q (Submodule.subset_span (by simp))
      have hψA1 := hcon ψ hψA
      obtain ⟨⟨-, hker⟩, -⟩ := hψA1
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hker
      refine hψe ?_
      rw [dotProduct_comm]
      exact hker
    · obtain ⟨ψ, hψ0, hψe⟩ := exists_dot_eq_zero_of_not_mem hmem
      have hψA : ψ ∈ A := by
        constructor <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
        · rw [dotProduct_comm]
          exact hψ0 p (Submodule.subset_span (by simp))
        · rw [dotProduct_comm]
          exact hψ0 q (Submodule.subset_span (by simp))
      have hψA1 := hcon ψ hψA
      obtain ⟨-, hker⟩ := hψA1
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hker
      refine hψe ?_
      rw [dotProduct_comm]
      exact hker
  have hex2 : ∃ b ∈ A, b ∉ A2 := by
    by_contra hcon
    push_neg at hcon
    refine hD2 ⟨?_, ?_⟩ <;> by_contra hmem
    · obtain ⟨ψ, hψ0, hψe⟩ := exists_dot_eq_zero_of_not_mem hmem
      have hψA : ψ ∈ A := by
        constructor <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
        · rw [dotProduct_comm]
          exact hψ0 p (Submodule.subset_span (by simp))
        · rw [dotProduct_comm]
          exact hψ0 q (Submodule.subset_span (by simp))
      have hψA2 := hcon ψ hψA
      obtain ⟨⟨-, hker⟩, -⟩ := hψA2
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hker
      refine hψe ?_
      rw [dotProduct_comm]
      exact hker
    · obtain ⟨ψ, hψ0, hψe⟩ := exists_dot_eq_zero_of_not_mem hmem
      have hψA : ψ ∈ A := by
        constructor <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
        · rw [dotProduct_comm]
          exact hψ0 p (Submodule.subset_span (by simp))
        · rw [dotProduct_comm]
          exact hψ0 q (Submodule.subset_span (by simp))
      have hψA2 := hcon ψ hψA
      obtain ⟨-, hker⟩ := hψA2
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hker
      refine hψe ?_
      rw [dotProduct_comm]
      exact hker
  obtain ⟨a, haA, ha1⟩ := hex1
  obtain ⟨b, hbA, hb2⟩ := hex2
  obtain ⟨φ, hφA, hφ1, hφ2⟩ : ∃ φ ∈ A, φ ∉ A1 ∧ φ ∉ A2 := by
    by_cases ha2 : a ∈ A2
    · by_cases hb1 : b ∈ A1
      · refine ⟨a + b, A.add_mem haA hbA, fun hmem => ha1 ?_, fun hmem => hb2 ?_⟩
        · have : a = (a + b) - b := by abel
          rw [this]
          exact A1.sub_mem hmem hb1
        · have : b = (a + b) - a := by abel
          rw [this]
          exact A2.sub_mem hmem ha2
      · exact ⟨b, hbA, hb1, hb2⟩
    · exact ⟨a, haA, ha1, ha2⟩
  have hφ13 : ¬ (φ 0 = 0 ∧ φ 2 = 0) := by
    rintro ⟨h0, h2⟩
    refine hφ1 ⟨⟨hφA, ?_⟩, ?_⟩ <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
    · simp [dotProduct, Fin.sum_univ_four, h0]
    · simp [dotProduct, Fin.sum_univ_four, h2]
  have hφ24 : ¬ (φ 1 = 0 ∧ φ 3 = 0) := by
    rintro ⟨h1, h3⟩
    refine hφ2 ⟨⟨hφA, ?_⟩, ?_⟩ <;> simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
    · simp [dotProduct, Fin.sum_univ_four, h1]
    · simp [dotProduct, Fin.sum_univ_four, h3]
  have hφ0 : φ ≠ 0 := by
    intro hφ
    refine hφ13 ⟨by rw [hφ]; rfl, by rw [hφ]; rfl⟩
  obtain ⟨T, hT, hTcard, hTspan⟩ := exists_triple_span (S := cycleSet F)
    (H := LinearMap.ker (dotLin φ)) (finrank_ker_dotLin hφ0)
    (span_cycle_inter_ker hφ13 hφ24)
  refine ⟨T, hT, hTcard, hTspan p ?_, hTspan q ?_⟩ <;>
    rw [LinearMap.mem_ker, dotLin_apply, dotProduct_comm]
  · have hpA := hφA.1
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hpA; exact hpA
  · have hqA := hφA.2
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hqA; exact hqA

/-- The cycle configuration is Mode A, of size at most `4 q`. -/
theorem modeA_cycle [Fintype F] [DecidableEq F] : ModeA (cycleSet F) := by
  classical
  refine ⟨pairCov_cycle, LinearMap.ker (dotLin ![0, 1, 0, 1]),
    finrank_ker_dotLin (by simp), ?_⟩
  intro hEq
  have hsub : Submodule.span F {v : Fin 4 → F | v ∈ cycleSet F ∧
        v ∈ LinearMap.ker (dotLin ![0, 1, 0, 1])} ≤
      Submodule.span F ({![1, 0, 0, 0], ![0, 0, 1, 0]} : Set (Fin 4 → F)) := by
    rw [Submodule.span_le]
    rintro v ⟨hv, hvker⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hvker
    have hcoord : v 1 + v 3 = 0 := by
      have : ![0, 1, 0, 1] ⬝ᵥ v = v 1 + v 3 := by
        simp [dotProduct, Fin.sum_univ_four]
      rwa [this] at hvker
    simp only [cycleSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · simp at hcoord
      rw [hcoord]
      exact Submodule.subset_span (by simp)
    · simp at hcoord
    · simp at hcoord
      rw [hcoord]
      exact Submodule.subset_span (by simp)
    · simp at hcoord
  have hmem : (![0, 1, 0, -1] : Fin 4 → F) ∈ LinearMap.ker (dotLin ![0, 1, 0, 1]) := by
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply]
    simp [dotProduct, Fin.sum_univ_four]
  rw [← hEq] at hmem
  have hmem2 := hsub hmem
  have hcoord : ∀ v ∈ Submodule.span F ({![1, 0, 0, 0], ![0, 0, 1, 0]} :
      Set (Fin 4 → F)), v 1 = 0 := by
    intro v hv
    refine Submodule.span_induction (p := fun v _ => v 1 = 0) ?_ ?_ ?_ ?_ hv
    · rintro _ (rfl | rfl) <;> rfl
    · rfl
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]
  have := hcoord _ hmem2
  simp at this


end Cycle

end TripleMode
