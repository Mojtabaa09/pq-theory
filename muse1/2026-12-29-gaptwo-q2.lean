import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

/- The q = 2 clause (h11), standalone.
   The auxiliary lemmas `univ_eq_zero_one`, `cubic_eval` and
   `q2_k1_count` are adapted from `Locator.lean` in this directory
   (where they were proved for a monic cubic); here the cubic is
   not assumed monic, but over a field with two elements its
   leading coefficient is nonzero, hence equal to `1`, so it is
   monic after all. -/

open Polynomial Finset

namespace GapTwoQ2

variable {F : Type} [Field F] {h : Polynomial F}

/-- Agreement set of a constant `c` with `h`. -/
noncomputable def agreeC [Fintype F] [DecidableEq F] (h : Polynomial F) (c : F) : Finset F :=
  Finset.univ.filter (fun x => c = h.eval x)

lemma add_self_char2 (h2 : (2 : F) = 0) (t : F) : t + t = 0 := by
  have ht : t + t = 2 * t := by ring
  rw [ht, h2, zero_mul]

lemma univ_eq_zero_one [Fintype F] [DecidableEq F] (hq : Fintype.card F = 2) :
    (Finset.univ : Finset F) = {0, 1} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, hq]
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  simp [h01]

lemma eq_zero_or_one [Fintype F] [DecidableEq F] (hq : Fintype.card F = 2) (x : F) :
    x = 0 ∨ x = 1 := by
  have hx := Finset.mem_univ x
  rw [univ_eq_zero_one hq] at hx
  simpa using hx

lemma cubic_eval (h2 : (2 : F) = 0) (hh : h.Monic) (hd : h.natDegree = 3) :
    h.eval 1 + h.eval 0 = 1 + h.coeff 2 + h.coeff 1 := by
  have hform : h = X ^ 3 + C (h.coeff 2) * X ^ 2 + C (h.coeff 1) * X + C (h.coeff 0) := by
    ext n
    by_cases hn : n ≤ 3
    · have h3 : h.coeff 3 = 1 := by rw [← hd]; exact hh.coeff_natDegree
      interval_cases n <;> simp [h3]
    · rw [coeff_eq_zero_of_natDegree_lt (p := h) (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 3 by omega, show n ≠ 2 by omega,
        show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
  rw [hform]
  simp
  linear_combination (h.coeff 0) * h2

lemma q2_k1_count [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0) (hq : Fintype.card F = 2)
    (hh : h.Monic) (hd : h.natDegree = 3) :
    (Finset.univ.filter (fun c : F => (agreeC h c).card = 2)).card
      = if h.coeff 1 = (h.coeff 2) ^ 2 then 0 else 1 := by
  have hmem : ∀ x : F, x = 0 ∨ x = 1 := fun x => eq_zero_or_one hq x
  have hsq : ∀ x : F, x ^ 2 = x := by
    intro x; rcases hmem x with rfl | rfl <;> simp
  have heval := cubic_eval h2 hh hd
  have hiff : h.eval 0 = h.eval 1 ↔ h.coeff 1 ≠ (h.coeff 2) ^ 2 := by
    rw [hsq]
    constructor
    · intro he hbad
      rw [← hbad] at heval
      have hsum : h.eval 1 + h.eval 0 = 1 := by
        linear_combination heval + (h.coeff 1) * h2
      rw [← he, add_self_char2 h2] at hsum
      exact zero_ne_one hsum
    · intro hne
      rcases hmem (h.coeff 2) with ha | ha <;> rcases hmem (h.coeff 1) with hb | hb <;>
        simp [ha, hb] at hne heval ⊢ <;> linear_combination heval - (h.eval 1) * h2 + h2
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have hagree_eq : ∀ c : F, (agreeC h c).card = 2 → agreeC h c = {0, 1} := by
    intro c hc
    apply Finset.eq_of_subset_of_card_le
    · rw [← univ_eq_zero_one hq]; exact Finset.subset_univ _
    · rw [hc]; simp [h01]
  by_cases hbad : h.coeff 1 = (h.coeff 2) ^ 2
  · simp only [hbad, ite_true]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have heq := hagree_eq c hc
    have h0 : (0 : F) ∈ agreeC h c := by rw [heq]; simp
    have h1 : (1 : F) ∈ agreeC h c := by rw [heq]; simp
    simp only [agreeC, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact (hiff.mp (h0.symm.trans h1)) hbad
  · simp only [hbad, ite_false]
    have he : h.eval 0 = h.eval 1 := hiff.mpr hbad
    have hfilter : Finset.univ.filter (fun c : F => (agreeC h c).card = 2)
        = {h.eval 0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hc
        have heq := hagree_eq c hc
        have h0 : (0 : F) ∈ agreeC h c := by rw [heq]; simp
        simp only [agreeC, Finset.mem_filter, Finset.mem_univ, true_and] at h0
        exact h0
      · intro rfl
        have heq : agreeC h (h.eval 0) = {0, 1} := by
          ext x
          simp only [agreeC, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          rcases hmem x with rfl | rfl
          · simp
          · simp [he]
        rw [heq]; simp [h01]
    rw [hfilter, Finset.card_singleton]

theorem q_eq_two_clause :
∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
  1 ≤ k → r = 1 → Fintype.card F = 2 ^ r → (2 : F) = 0 →
  ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
  let a : F := h.coeff (k + 1) / h.coeff (k + 2)
  let b : F := h.coeff k / h.coeff (k + 2)
  let agree : (Fin k → F) → ℕ := fun f =>
    (Finset.univ.filter (fun x : F =>
      (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
  let L2 : ℕ := (Finset.univ.filter
    (fun f : Fin k → F => agree f = k + 1)).card
  (k = 1 → (b = a ^ 2 ∧ L2 = 0) ∨ (b ≠ a ^ 2 ∧ L2 = 1)) ∧
  (2 ≤ k → L2 = 0) := by
  intro F _ _ _ k r _hk hr hcard h2 h hdeg
  subst hr
  have hcard2 : Fintype.card F = 2 := by simpa using hcard
  -- Unfold the `let`s in the goal.
  show (k = 1 →
      (h.coeff k / h.coeff (k + 2) = (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 1)).card = 0) ∨
      (h.coeff k / h.coeff (k + 2) ≠ (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 1)).card = 1)) ∧
    (2 ≤ k →
      (Finset.univ.filter (fun f : Fin k → F =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 1)).card = 0)
  constructor
  · intro hk1
    subst hk1
    -- Now `k = 1`: `h` is a cubic whose leading coefficient is `1`.
    show (h.coeff 1 / h.coeff 3 = (h.coeff 2 / h.coeff 3) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin 1 → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x)).card = 2)).card = 0) ∨
      (h.coeff 1 / h.coeff 3 ≠ (h.coeff 2 / h.coeff 3) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin 1 → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x)).card = 2)).card = 1)
    have hdeg3 : h.natDegree = 3 :=
      natDegree_eq_of_degree_eq_some (by simpa using hdeg)
    have hh0 : h ≠ 0 := by
      intro hh
      rw [hh] at hdeg
      simp at hdeg
    have hc3ne : h.coeff 3 ≠ 0 := by
      have hlc := leadingCoeff_ne_zero.mpr hh0
      unfold leadingCoeff at hlc
      rwa [hdeg3] at hlc
    have hc3 : h.coeff 3 = 1 := by
      rcases eq_zero_or_one hcard2 (h.coeff 3) with h0 | h1
      · exact absurd h0 hc3ne
      · exact h1
    have hmonic : h.Monic := by
      unfold Monic leadingCoeff
      rw [hdeg3, hc3]
    -- Codewords `Fin 1 → F` are the constants `f 0`.
    have hL2 : (Finset.univ.filter (fun f : Fin 1 → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x)).card = 2)).card
        = (Finset.univ.filter (fun c : F => (agreeC h c).card = 2)).card := by
      refine Finset.card_bij' (fun f _ => f 0) (fun c _ => fun _ => c) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfilter : agreeC h (f 0)
            = Finset.univ.filter (fun x : F =>
                (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x) := by
          ext x
          simp [agreeC]
        rw [hfilter]
        exact hf.2
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfilter : Finset.univ.filter (fun x : F =>
              (∑ i : Fin 1, (fun _ => c) i * x ^ (i : ℕ)) = h.eval x)
            = agreeC h c := by
          ext x
          simp [agreeC]
        rw [hfilter]
        exact hc.2
      · intro f _
        funext i
        rw [Fin.fin_one_eq_zero i]
      · intro c _
        rfl
    rw [hc3, hL2, q2_k1_count h2 hcard2 hmonic hdeg3]
    by_cases hbad : h.coeff 1 = (h.coeff 2) ^ 2
    · have hif : (if h.coeff 1 = (h.coeff 2) ^ 2 then (0 : ℕ) else 1) = 0 := by
        simp [hbad]
      rw [hif]
      exact Or.inl ⟨by simpa using hbad, rfl⟩
    · have hif : (if h.coeff 1 = (h.coeff 2) ^ 2 then (0 : ℕ) else 1) = 1 := by
        simp [hbad]
      rw [hif]
      exact Or.inr ⟨by simpa using hbad, rfl⟩
  · intro hk2
    -- `agree f ≤ card F = 2 < k + 1`, so no codeword qualifies.
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    have hle : (Finset.univ.filter (fun x : F =>
        (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
        ≤ (Finset.univ : Finset F).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_univ, hcard2] at hle
    omega

end GapTwoQ2
