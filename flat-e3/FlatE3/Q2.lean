import FlatE3.Cycle

set_option linter.all false

open Finset Matrix

namespace TripleMode

section Q2

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- In a field with two elements, every element is `0` or `1`. -/
theorem eq_zero_or_one (hF : Fintype.card F = 2) (a : F) : a = 0 ∨ a = 1 := by
  have huniv : (Finset.univ : Finset F) = {0, 1} := by
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hF]
    simp
  have ha : a ∈ ({0, 1} : Finset F) := huniv ▸ Finset.mem_univ a
  simpa using ha

theorem one_add_one_eq_zero (hF : Fintype.card F = 2) : (1 : F) + 1 = 0 := by
  rcases eq_zero_or_one hF (1 + 1) with h | h
  · exact h
  · have : (1 : F) = 0 := by linear_combination h
    exact absurd this one_ne_zero

/-- The five-point Mode A configuration over a field with two elements. -/
def q2Set (F : Type) [Field F] [DecidableEq F] : Finset (Fin 4 → F) :=
  {![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1]}

/-- Three independent vectors in a hyperplane span it. -/
theorem span_triple_eq_ker {v1 v2 v3 φ : Fin 4 → F}
    (h1 : φ ⬝ᵥ v1 = 0) (h2 : φ ⬝ᵥ v2 = 0) (h3 : φ ⬝ᵥ v3 = 0) (hφ : φ ≠ 0)
    (hindep : LinearIndependent F ![v1, v2, v3]) :
    Submodule.span F (({v1, v2, v3} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) = LinearMap.ker (dotLin φ) := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    intro v hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;>
      simp [LinearMap.mem_ker, dotLin_apply, h1, h2, h3]
  · have hfin : Module.finrank F (Submodule.span F (({v1, v2, v3} : Finset (Fin 4 → F)) : Set (Fin 4 → F))) = 3 := by
      rw [finrank_span_finset_eq_card]
      · have hne12 : v1 ≠ v2 := by
          intro h
          have := hindep.injective (show ![v1, v2, v3] 0 = ![v1, v2, v3] 1 from h)
          simp at this
        have hne13 : v1 ≠ v3 := by
          intro h
          have := hindep.injective (show ![v1, v2, v3] 0 = ![v1, v2, v3] 2 from h)
          simp at this
        have hne23 : v2 ≠ v3 := by
          intro h
          have := hindep.injective (show ![v1, v2, v3] 1 = ![v1, v2, v3] 2 from h)
          simp at this
        simp [Finset.card_insert_of_notMem, hne12, hne13, hne23]
      · have hrange := hindep.linearIndepOn_id
        convert hrange using 2
        ext v
        simp [Finset.coe_insert, Finset.coe_singleton]
        tauto
    rw [hfin, finrank_ker_dotLin hφ]

theorem span_q2_triple_0 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![1, 0, 0, 0]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h2 + h3
  · show g 1 = 0; linear_combination h2
  · show g 2 = 0; linear_combination h1

theorem span_q2_triple_1 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 1, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![0, 1, 0, 0]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h2 + h3
  · show g 1 = 0; linear_combination -h0 + h2
  · show g 2 = 0; linear_combination h0

theorem span_q2_triple_2 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![1, 1, 0, 0]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h0 - h2 + h3
  · show g 1 = 0; linear_combination h2
  · show g 2 = 0; linear_combination h0

theorem span_q2_triple_3 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![1, 0, 1, 0]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h0 + h3
  · show g 1 = 0; linear_combination h1
  · show g 2 = 0; linear_combination h0

theorem span_q2_triple_4 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![0, 0, 1, 0]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h0 + h3
  · show g 1 = 0; linear_combination -h0 + h1
  · show g 2 = 0; linear_combination h0

theorem span_q2_triple_5 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![1, 1, 1, 0]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h0 + h3
  · show g 1 = 0; linear_combination h0 - h1
  · show g 2 = 0; linear_combination h1

theorem span_q2_triple_6 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![0, 0, 1, 1]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h0 + h2
  · show g 1 = 0; linear_combination h1
  · show g 2 = 0; linear_combination h0

theorem span_q2_triple_7 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![1, 0, 1, 1]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination h2
  · show g 1 = 0; linear_combination -h0 + h1
  · show g 2 = 0; linear_combination h0

theorem span_q2_triple_8 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![0, 1, 1, 1]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h0 + h1 + h2
  · show g 1 = 0; linear_combination h0 - h1
  · show g 2 = 0; linear_combination h1

theorem span_q2_triple_9 (h2 : (1 : F) + 1 = 0) :
    Submodule.span F (({![0, 1, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) : Set (Fin 4 → F)) =
      LinearMap.ker (dotLin ![1, 0, 0, 1]) := by
  refine span_triple_eq_ker (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2])
    (by simp [dotProduct, Fin.sum_univ_four, h2]) (by simp) ?_
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  have h3 := congrFun hg 3
  simp [Fin.sum_univ_three] at h0 h1 h2 h3
  fin_cases i
  · show g 0 = 0; linear_combination -h0 + h1 + h2
  · show g 1 = 0; linear_combination h2
  · show g 2 = 0; linear_combination h0 - h2

/-- The five bad normals for the five-point configuration. -/
def q2Bad (F : Type) [Field F] [DecidableEq F] : Finset (Fin 4 → F) :=
  {![0, 0, 0, 1], ![0, 1, 0, 1], ![0, 1, 1, 0], ![1, 1, 0, 1], ![1, 1, 1, 1]}

/-- Every nonzero functional over a two-element field is either a good normal,
spanned by a triple from the five-point configuration, or a bad normal. -/
theorem q2_triple_0_subset : ({![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_0_card : ({![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_1_subset : ({![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 1, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_1_card : ({![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 1, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_2_subset : ({![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_2_card : ({![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_3_subset : ({![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_3_card : ({![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_4_subset : ({![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_4_card : ({![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_5_subset : ({![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_5_card : ({![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_6_subset : ({![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_6_card : ({![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_7_subset : ({![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_7_card : ({![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_8_subset : ({![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_8_card : ({![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem q2_triple_9_subset : ({![0, 1, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)) ⊆ q2Set F := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;> simp [q2Set]

theorem q2_triple_9_card : ({![0, 1, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1]} : Finset (Fin 4 → F)).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ _
  exact (Finset.card_insert_le _ _).trans (by simp)

set_option maxHeartbeats 1600000 in
theorem classify_q2 (hF : Fintype.card F = 2) {φ : Fin 4 → F} (hφ : φ ≠ 0) :
    (∃ T : Finset (Fin 4 → F), T ⊆ q2Set F ∧ T.card ≤ 3 ∧
      Submodule.span F (T : Set (Fin 4 → F)) = LinearMap.ker (dotLin φ)) ∨
    φ ∈ q2Bad F := by
  have hφeq : φ = ![φ 0, φ 1, φ 2, φ 3] := by
    ext i
    fin_cases i <;> rfl
  rcases eq_zero_or_one hF (φ 0) with h0 | h0 <;>
    rcases eq_zero_or_one hF (φ 1) with h1 | h1 <;>
    rcases eq_zero_or_one hF (φ 2) with h2 | h2 <;>
    rcases eq_zero_or_one hF (φ 3) with h3 | h3 <;>
    rw [h0, h1, h2, h3] at hφeq <;>
    first
      | refine Or.inl ⟨{![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0]}, q2_triple_0_subset, q2_triple_0_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_0 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 1, 1]}, q2_triple_1_subset, q2_triple_1_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_1 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 1, 0, 1]}, q2_triple_2_subset, q2_triple_2_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_2 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]}, q2_triple_3_subset, q2_triple_3_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_3 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]}, q2_triple_4_subset, q2_triple_4_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_4 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]}, q2_triple_5_subset, q2_triple_5_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_5 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]}, q2_triple_6_subset, q2_triple_6_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_6 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]}, q2_triple_7_subset, q2_triple_7_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_7 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]}, q2_triple_8_subset, q2_triple_8_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_8 (one_add_one_eq_zero hF)
      | refine Or.inl ⟨{![0, 1, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1]}, q2_triple_9_subset, q2_triple_9_card, ?_⟩
        rw [hφeq]
        exact span_q2_triple_9 (one_add_one_eq_zero hF)
      | refine Or.inr ?_
        rw [hφeq]
        simp only [q2Bad, Finset.mem_insert, Finset.mem_singleton]
        tauto
      | refine Or.inr ?_
        rw [hφeq]
        simp only [q2Bad, Finset.mem_insert, Finset.mem_singleton]
        tauto
      | refine Or.inr ?_
        rw [hφeq]
        simp only [q2Bad, Finset.mem_insert, Finset.mem_singleton]
        tauto
      | refine Or.inr ?_
        rw [hφeq]
        simp only [q2Bad, Finset.mem_insert, Finset.mem_singleton]
        tauto
      | refine Or.inr ?_
        rw [hφeq]
        simp only [q2Bad, Finset.mem_insert, Finset.mem_singleton]
        tauto
      | refine absurd ?_ hφ
        rw [hφeq]
        ext i
        fin_cases i <;> rfl

/-- The annihilator of two vectors in `F⁴` contains `φ, ψ` with `φ, ψ, φ + ψ`
all nonzero. -/
theorem exists_annihilator_pair (p q : Fin 4 → F) :
    ∃ φ ψ : Fin 4 → F, φ ≠ 0 ∧ ψ ≠ 0 ∧ φ + ψ ≠ 0 ∧
      φ ⬝ᵥ p = 0 ∧ φ ⬝ᵥ q = 0 ∧ ψ ⬝ᵥ p = 0 ∧ ψ ⬝ᵥ q = 0 := by
  classical
  set A : Submodule F (Fin 4 → F) :=
    LinearMap.ker (dotLin p) ⊓ LinearMap.ker (dotLin q) with hA
  have hfin : 2 ≤ Module.finrank F A := by
    have hker : LinearMap.ker (Matrix.mulVecLin ![p, q]) = A := by
      ext φ
      simp only [hA, LinearMap.mem_ker, Submodule.mem_inf, dotLin_apply]
      constructor
      · intro h
        change (![p, q] *ᵥ φ) = 0 at h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp [Matrix.mulVec, dotProduct] at h0 h1
        exact ⟨by simpa [dotProduct, mul_comm] using h0, by simpa [dotProduct, mul_comm] using h1⟩
      · rintro ⟨h0, h1⟩
        show (![p, q] *ᵥ φ) = 0
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct_comm, h0, h1]
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ![p, q])
    rw [hker] at h
    have hle : Module.finrank F (LinearMap.range (Matrix.mulVecLin ![p, q])) ≤ 2 := by
      have hmono := Submodule.finrank_mono (le_top (a := LinearMap.range
        (Matrix.mulVecLin ![p, q])))
      rwa [finrank_top, Module.finrank_fin_fun] at hmono
    simp only [Module.finrank_fin_fun] at h
    omega
  have hcard : 4 ≤ Fintype.card A := by
    have h1 : Fintype.card A = Fintype.card F ^ Module.finrank F A :=
      Module.card_eq_pow_finrank
    rw [h1]
    calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ Module.finrank F A := Nat.pow_le_pow_right (by norm_num) hfin
    _ ≤ Fintype.card F ^ Module.finrank F A :=
        Nat.pow_le_pow_left (by have := Fintype.one_lt_card (α := F); omega) _
  obtain ⟨φ, hφA, hφ0⟩ : ∃ φ ∈ A, φ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have : Fintype.card A = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, A.zero_mem⟩, fun a => Subtype.ext (hcon a.1 a.2)⟩
    omega
  obtain ⟨ψ, hψA, hψ⟩ : ∃ ψ ∈ A, ψ ∉ ({0, φ, -φ} : Finset (Fin 4 → F)) := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ.image fun a : A => a.1) ⊆ ({0, φ, -φ} : Finset (Fin 4 → F)) := by
      intro v hv
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
      exact hcon a.1 a.2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at hle
    have h3 : ({0, φ, -φ} : Finset (Fin 4 → F)).card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ?_ _
      exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hψ
  have hmem : ∀ v ∈ A, v ⬝ᵥ p = 0 ∧ v ⬝ᵥ q = 0 := by
    intro v hv
    obtain ⟨h0, h1⟩ := hv
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at h0 h1
    exact ⟨by simpa [dotProduct, mul_comm] using h0, by simpa [dotProduct, mul_comm] using h1⟩
  refine ⟨φ, ψ, hφ0, hψ.1, ?_, (hmem φ hφA).1, (hmem φ hφA).2,
    (hmem ψ hψA).1, (hmem ψ hψA).2⟩
  intro hsum
  exact hψ.2.2 (by rw [← neg_eq_of_add_eq_zero_left hsum]; abel)

/-- The five-point configuration over a two-element field has pair covering:
some annihilator of `p, q` is good, and its triple spans the hyperplane
containing `p, q`. -/
theorem pairCov_q2Set (hF : Fintype.card F = 2) : PairCov (q2Set F) := by
  intro p q
  obtain ⟨φ, ψ, hφ0, hψ0, hsum0, hφp, hφq, hψp, hψq⟩ := exists_annihilator_pair p q
  have hgood : ∃ θ : Fin 4 → F, θ ≠ 0 ∧ θ ⬝ᵥ p = 0 ∧ θ ⬝ᵥ q = 0 ∧ θ ∉ q2Bad F := by
    by_contra hcon
    push_neg at hcon
    have hφb : φ ∈ q2Bad F := hcon φ hφ0 hφp hφq
    have hψb : ψ ∈ q2Bad F := hcon ψ hψ0 hψp hψq
    have hsumb : φ + ψ ∈ q2Bad F := hcon (φ + ψ) hsum0 (by
      rw [add_dotProduct, hφp, hψp, add_zero]) (by
      rw [add_dotProduct, hφq, hψq, add_zero])
    simp only [q2Bad, Finset.mem_insert, Finset.mem_singleton] at hφb hψb hsumb
    have h2 : (1 : F) + 1 = 0 := one_add_one_eq_zero hF
    rcases hφb with rfl | rfl | rfl | rfl | rfl <;>
      rcases hψb with rfl | rfl | rfl | rfl | rfl <;>
      rcases hsumb with h | h | h | h | h <;>
      · have hc := congrFun h
        have hc0 := hc 0
        have hc1 := hc 1
        have hc2 := hc 2
        have hc3 := hc 3
        simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.cons_val_three, h2, add_zero, zero_add] at hc0 hc1 hc2 hc3
        first
          | exact one_ne_zero hc0
          | exact one_ne_zero hc1
          | exact one_ne_zero hc2
          | exact one_ne_zero hc3
          | exact one_ne_zero hc0.symm
          | exact one_ne_zero hc1.symm
          | exact one_ne_zero hc2.symm
          | exact one_ne_zero hc3.symm
  obtain ⟨θ, hθ0, hθp, hθq, hθbad⟩ := hgood
  rcases classify_q2 hF hθ0 with ⟨T, hT, hTcard, hTspan⟩ | hbad
  · refine ⟨T, hT, hTcard, ?_, ?_⟩ <;> rw [hTspan] <;>
      simp [LinearMap.mem_ker, dotLin_apply, hθp, hθq]
  · exact absurd hbad hθbad

/-- The five-point configuration is Mode A over a two-element field. -/
theorem modeA_q2Set (hF : Fintype.card F = 2) : ModeA (q2Set F) := by
  refine ⟨pairCov_q2Set hF, LinearMap.ker (dotLin ![0, 0, 0, 1]),
    finrank_ker_dotLin (by simp), ?_⟩
  intro hEq
  have hmem : (![1, 0, 0, 0] : Fin 4 → F) ∈ LinearMap.ker (dotLin ![0, 0, 0, 1]) := by
    simp [LinearMap.mem_ker, dotLin_apply, dotProduct, Fin.sum_univ_four]
  rw [← hEq] at hmem
  have hle : Submodule.span F {v : Fin 4 → F | v ∈ q2Set F ∧
        v ∈ LinearMap.ker (dotLin ![0, 0, 0, 1])} ≤
      LinearMap.ker (dotLin ![1, 0, 0, 0]) := by
    rw [Submodule.span_le]
    rintro v ⟨hv, hvker⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hvker ⊢
    have hv3 : v 3 = 0 := by
      have : ![0, 0, 0, 1] ⬝ᵥ v = v 3 := by simp [dotProduct, Fin.sum_univ_four]
      rwa [this] at hvker
    simp only [q2Set, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp_all [dotProduct, Fin.sum_univ_four]
  have := hle hmem
  simp [LinearMap.mem_ker, dotLin_apply, dotProduct, Fin.sum_univ_four] at this

/-- Every Mode B configuration over a two-element field has at least seven
points: each of the fifteen hyperplanes contains at least three points of the
configuration, and each nonzero point lies in exactly seven hyperplanes. -/
theorem seven_le_card_of_modeB (hF : Fintype.card F = 2)
    {S : Finset (Fin 4 → F)} (hS : ModeB S) : 7 ≤ S.card := by
  classical
  -- removing `0` does not affect Mode B
  have hS' : ModeB (S.erase 0) := by
    intro H hH
    have h := hS H hH
    refine le_antisymm ?_ ?_
    · refine (Submodule.span_mono ?_).trans h.le
      rintro v ⟨hv, hvH⟩
      exact ⟨(Finset.mem_erase.mp hv).2, hvH⟩
    · refine h.ge.trans ?_
      rw [Submodule.span_le]
      rintro v ⟨hvS, hvH⟩
      by_cases hv0 : v = 0
      · rw [hv0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨Finset.mem_erase.mpr ⟨hv0, hvS⟩, hvH⟩
  suffices h : 7 ≤ (S.erase 0).card by
    exact h.trans Finset.card_erase_le
  set T := S.erase 0 with hT
  have hT0 : ∀ v ∈ T, v ≠ 0 := fun v hv => (Finset.mem_erase.mp hv).1
  -- count incidences between nonzero functionals and points of `T`
  have hcardφ : (Finset.univ.erase (0 : Fin 4 → F)).card = 15 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
    simp [Fintype.card_fun, hF]
  have hlower : ∀ φ ∈ Finset.univ.erase (0 : Fin 4 → F),
      3 ≤ (T.filter fun v => φ ⬝ᵥ v = 0).card := by
    intro φ hφ
    have hφ0 : φ ≠ 0 := (Finset.mem_erase.mp hφ).1
    have hspan := hS' (LinearMap.ker (dotLin φ)) (finrank_ker_dotLin hφ0)
    by_contra hlt
    push_neg at hlt
    have hfin : Module.finrank F (Submodule.span F
        {v : Fin 4 → F | v ∈ T ∧ v ∈ LinearMap.ker (dotLin φ)}) ≤ 2 := by
      have hset : {v : Fin 4 → F | v ∈ T ∧ v ∈ LinearMap.ker (dotLin φ)} =
          ↑(T.filter fun v => φ ⬝ᵥ v = 0) := by
        ext v
        simp [LinearMap.mem_ker, dotLin_apply, dotProduct_comm]
      rw [hset]
      exact (finrank_span_finset_le_card _).trans (Nat.le_of_lt_succ hlt)
    rw [hspan, finrank_ker_dotLin hφ0] at hfin
    omega
  have hupper : ∀ v ∈ T,
      ((Finset.univ.erase (0 : Fin 4 → F)).filter fun φ => φ ⬝ᵥ v = 0).card = 7 := by
    intro v hv
    have hv0 : v ≠ 0 := hT0 v hv
    have hker : (Finset.univ.filter fun φ : Fin 4 → F => φ ⬝ᵥ v = 0).card = 8 := by
      have hset : (Finset.univ.filter fun φ : Fin 4 → F => φ ⬝ᵥ v = 0) =
          Finset.univ.image (fun φ : LinearMap.ker (dotLin v) => φ.1) := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h
          have hφker : φ ∈ LinearMap.ker (dotLin v) := by
            rw [LinearMap.mem_ker, dotLin_apply, dotProduct_comm]
            exact h
          refine ⟨⟨φ, hφker⟩, ?_⟩
          rfl
        · rintro ⟨⟨φ, hφ⟩, -, rfl⟩
          simp only [SetLike.mem_coe, LinearMap.mem_ker, dotLin_apply] at hφ
          rw [dotProduct_comm]; exact hφ
      calc (Finset.univ.filter fun φ : Fin 4 → F => φ ⬝ᵥ v = 0).card
          = Fintype.card (LinearMap.ker (dotLin v)) := by
            rw [hset, Finset.card_image_of_injective _ Subtype.val_injective,
              Finset.card_univ]
        _ = Fintype.card F ^ Module.finrank F (LinearMap.ker (dotLin v)) :=
            Module.card_eq_pow_finrank
        _ = 8 := by norm_num [finrank_ker_dotLin hv0, hF]
    have h0mem : (0 : Fin 4 → F) ∈ Finset.univ.filter (fun φ : Fin 4 → F => φ ⬝ᵥ v = 0) := by
      simp
    have : (Finset.univ.erase (0 : Fin 4 → F)).filter (fun φ => φ ⬝ᵥ v = 0) =
        (Finset.univ.filter fun φ : Fin 4 → F => φ ⬝ᵥ v = 0).erase 0 := by
      ext φ
      simp [and_comm, and_left_comm]
    rw [this, Finset.card_erase_of_mem h0mem, hker]
  have hcount : ∑ φ ∈ Finset.univ.erase (0 : Fin 4 → F),
        (T.filter fun v => φ ⬝ᵥ v = 0).card =
      ∑ v ∈ T, ((Finset.univ.erase (0 : Fin 4 → F)).filter
        fun φ => φ ⬝ᵥ v = 0).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have h45 : 45 ≤ ∑ φ ∈ Finset.univ.erase (0 : Fin 4 → F),
      (T.filter fun v => φ ⬝ᵥ v = 0).card := by
    calc 45 = ∑ _φ ∈ Finset.univ.erase (0 : Fin 4 → F), 3 := by
          rw [Finset.sum_const, hcardφ]; simp
    _ ≤ _ := Finset.sum_le_sum hlower
  rw [hcount, Finset.sum_congr rfl hupper, Finset.sum_const, smul_eq_mul] at h45
  omega

/-- The `q = 2` separation. -/
theorem q2_separation (hF : Fintype.card F = 2) :
    (∃ S : Finset (Fin 4 → F), S.card ≤ 5 ∧ ModeA S) ∧
      ∀ S : Finset (Fin 4 → F), ModeB S → 7 ≤ S.card := by
  refine ⟨⟨q2Set F, by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ?_ _
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ?_ _
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ?_ _
    refine (Finset.card_insert_le _ _).trans ?_
    simp, modeA_q2Set hF⟩, fun S hS => seven_le_card_of_modeB hF hS⟩

end Q2

end TripleMode
