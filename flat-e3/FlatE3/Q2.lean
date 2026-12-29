import FlatE3.Cycle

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
theorem classify_q2 (hF : Fintype.card F = 2) {φ : Fin 4 → F} (hφ : φ ≠ 0) :
    (∃ T : Finset (Fin 4 → F), T ⊆ q2Set F ∧ T.card ≤ 3 ∧
      Submodule.span F (T : Set (Fin 4 → F)) = LinearMap.ker (dotLin φ)) ∨
    φ ∈ q2Bad F := by
  rcases eq_zero_or_one hF (φ 0) with h0 | h0 <;>
    rcases eq_zero_or_one hF (φ 1) with h1 | h1 <;>
    rcases eq_zero_or_one hF (φ 2) with h2 | h2 <;>
    rcases eq_zero_or_one hF (φ 3) with h3 | h3 <;>
    first
      | exact Or.inl ⟨{![0, 0, 0, 1], ![0, 0, 1, 1], ![0, 1, 0, 0]}, by simp [q2Set], by simp,
          (by rw [show φ = ![1, 0, 0, 0] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_0 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 0, 1, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![0, 1, 0, 0] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_1 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 0, 1], ![0, 0, 1, 1], ![1, 1, 0, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![1, 1, 0, 0] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_2 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![1, 0, 1, 0] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_3 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 0, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![0, 0, 1, 0] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_4 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 0, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![1, 1, 1, 0] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_5 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 0, 1, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![0, 0, 1, 1] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_6 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 1, 1], ![0, 1, 0, 0], ![1, 1, 0, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![1, 0, 1, 1] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_7 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 0, 1, 1], ![1, 0, 1, 1], ![1, 1, 0, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![0, 1, 1, 1] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_8 (one_add_one_eq_zero hF))⟩
      | exact Or.inl ⟨{![0, 1, 0, 0], ![1, 0, 1, 1], ![1, 1, 0, 1]}, by simp [q2Set], by simp,
          (by rw [show φ = ![1, 0, 0, 1] from by ext i; fin_cases i <;>
              first | exact h0 | exact h1 | exact h2 | exact h3]
            exact span_q2_triple_9 (one_add_one_eq_zero hF))⟩
      | exact Or.inr (by
          rw [show φ = ![φ 0, φ 1, φ 2, φ 3] from by
            ext i; fin_cases i <;> rfl, h0, h1, h2, h3]
          simp only [q2Bad, Finset.mem_insert, Finset.mem_singleton]
          first | rfl | (right; rfl) | (right; right; rfl) |
            (right; right; right; rfl) | (right; right; right; right; rfl))
      | (exfalso; apply hφ; ext i; fin_cases i <;>
          first | exact h0 | exact h1 | exact h2 | exact h3)

end Q2

end TripleMode
