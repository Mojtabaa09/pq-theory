import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
set_option linter.all false
open Polynomial Finset
namespace GapTwoLocator
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h2 : (2:F)=0)
variable {k : ℕ} {h : F[X]}

noncomputable def agree (h p : F[X]) : Finset F := Finset.univ.filter (fun x => p.eval x = h.eval x)
noncomputable def loc (T : Finset F) (t : F) : F[X] := (X + C t) * ∏ x ∈ T, (X + C x)
def PairCond (k : ℕ) (h : F[X]) (T : Finset F) (t : F) : Prop :=
  T.card = k+1 ∧ (∏ x ∈ T, (X + C x : F[X])).coeff k = h.coeff (k+1) + t ∧
  (∏ x ∈ T, (X + C x : F[X])).coeff (k-1) = h.coeff k + h.coeff (k+1)*t + t^2

lemma prod_monic (T : Finset F) : (∏ x ∈ T, (X + C x : F[X])).Monic :=
  monic_prod_of_monic _ _ (fun x _ => monic_X_add_C x)
lemma prod_natDegree (T : Finset F) : (∏ x ∈ T, (X + C x : F[X])).natDegree = T.card := by
  rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_add_C x)]; simp
lemma loc_monic (T : Finset F) (t : F) : (loc T t).Monic :=
  Monic.mul (by simpa using monic_X_add_C t) (prod_monic T)
lemma loc_natDegree (T : Finset F) (t : F) (hT : T.card = k+1) :
    (loc T t).natDegree = k+2 := by
  unfold loc
  rw [natDegree_mul (by simpa using (monic_X_add_C t).ne_zero) (prod_monic T).ne_zero,
    natDegree_X_add_C, prod_natDegree, hT]; omega
lemma loc_coeff_succ (T : Finset F) (t : F) (hT : T.card = k+1) :
    (loc T t).coeff (k+1) = (∏ x ∈ T, (X + C x : F[X])).coeff k + t := by
  have htop : (∏ x ∈ T, (X + C x : F[X])).coeff (k+1) = 1 := by
    rw [← hT, ← prod_natDegree]; exact (prod_monic T).coeff_natDegree
  unfold loc
  rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul, htop, mul_one, add_comm]
lemma loc_coeff (T : Finset F) (t : F) (hk : 1 ≤ k) :
    (loc T t).coeff k = (∏ x ∈ T, (X + C x : F[X])).coeff (k-1)
      + t * (∏ x ∈ T, (X + C x : F[X])).coeff k := by
  unfold loc
  rw [add_mul, coeff_add, coeff_C_mul]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
  simp [coeff_X_mul]
lemma add_self_char2 (h2 : (2:F)=0) (t : F) : t + t = 0 := by
  have : t + t = 2 * t := by ring
  rw [this, h2, zero_mul]
lemma forward (h2 : (2:F)=0) (T : Finset F) (t : F) (hk : 1 ≤ k) (hh : h.Monic) (hd : h.natDegree = k+2)
    (hc : PairCond k h T t) :
    agree h (h - loc T t) = insert t T ∧ (h - loc T t).natDegree < k := by
  obtain ⟨hT, h1, h2c⟩ := hc
  have hloc1 : (loc T t).coeff (k+1) = h.coeff (k+1) := by
    rw [loc_coeff_succ T t hT, h1, add_assoc, add_self_char2 h2 t, add_zero]
  have hloc0 : (loc T t).coeff k = h.coeff k := by
    rw [loc_coeff T t hk, h2c, h1]
    have e1 : t * (h.coeff (k+1) + t) = h.coeff (k+1) * t + t^2 := by ring
    rw [e1]; linear_combination (h.coeff (k+1) * t + t^2) * h2
  constructor
  · ext x
    simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hx
      have hloc : (loc T t).eval x = 0 := by
        have : (h - loc T t).eval x = h.eval x := hx
        simp only [eval_sub] at this
        have := congrArg (· + (loc T t).eval x) this
        simpa [add_self_char2 h2 ((loc T t).eval x)] using this.symm
      unfold loc at hloc
      simp only [eval_mul, eval_add, eval_X, eval_C, eval_prod] at hloc
      rcases mul_eq_zero.mp hloc with hxt | hprod
      · left; linear_combination hxt - t * h2
      · right
        by_contra hxT
        exact (Finset.prod_ne_zero_iff.mpr (fun y hy => by
          intro hxy; apply hxT
          have hxy' : x = y := by linear_combination hxy - y * h2
          rw [hxy']; exact hy)) hprod
    · intro hx
      have hloc : (loc T t).eval x = 0 := by
        unfold loc
        simp only [eval_mul, eval_add, eval_X, eval_C, eval_prod]
        rcases hx with rfl | hxT
        · rw [add_self_char2 h2 x, zero_mul]
        · exact mul_eq_zero_of_right _ (Finset.prod_eq_zero hxT (by simp [add_self_char2 h2 x]))
      simp [eval_sub, hloc]
  · by_cases hp0 : h - loc T t = 0
    · rw [hp0]; simp; omega
    · rw [natDegree_lt_iff_degree_lt hp0]
      rw [degree_lt_iff_coeff_zero]
      intro n hn
      rw [coeff_sub]
      by_cases hn2 : n = k+2
      · subst hn2
        have hh1 : h.coeff (k+2) = 1 := by rw [← hd]; exact hh.coeff_natDegree
        have hl1 : (loc T t).coeff (k+2) = 1 := by
          rw [← loc_natDegree T t hT]; exact (loc_monic T t).coeff_natDegree
        rw [hh1, hl1, sub_self]
      by_cases hn1 : n = k+1
      · subst hn1; rw [hloc1, sub_self]
      by_cases hn0 : n = k
      · subst hn0; rw [hloc0, sub_self]
      · have hhn : h.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        have hln : (loc T t).coeff n = 0 :=
          coeff_eq_zero_of_natDegree_lt (by rw [loc_natDegree T t hT]; omega)
        rw [hhn, hln, sub_self]
end GapTwoLocator
