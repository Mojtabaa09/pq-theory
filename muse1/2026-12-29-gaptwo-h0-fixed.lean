import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

open Finset Polynomial

namespace GapTwoH0

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

/-- The degree `< k` polynomial with coefficients `f`. -/
noncomputable def Ppoly (f : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, C (f i) * X ^ (i : ℕ)

/-- Agreement set of `f` with `h`. -/
noncomputable def agreeSet (h : Polynomial F) (f : Fin k → F) : Finset F :=
  univ.filter (fun x : F => (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)

/-- Locator factor `(X + t) * ∏ x ∈ T, (X + x)` (char 2 form). -/
noncomputable def Qpoly (t : F) (T : Finset F) : Polynomial F :=
  (X + C t) * ∏ x ∈ T, (X + C x)

omit [Fintype F] [DecidableEq F] in
theorem add_self_of_two_eq_zero (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

omit [Fintype F] [DecidableEq F] in
theorem eval_Ppoly (f : Fin k → F) (x : F) :
    (Ppoly f).eval x = ∑ i : Fin k, f i * x ^ (i : ℕ) := by
  simp [Ppoly, eval_finsetSum]

omit [Fintype F] [DecidableEq F] in
theorem coeff_Ppoly_of_ge (f : Fin k → F) {n : ℕ} (hn : k ≤ n) :
    (Ppoly f).coeff n = 0 := by
  rw [Ppoly, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exfalso; omega
  · simp

omit [Fintype F] [DecidableEq F] in
theorem Ppoly_coeff (p : Polynomial F) (hp : p.natDegree < k) :
    Ppoly (fun i : Fin k => p.coeff (i : ℕ)) = p := by
  ext n
  by_cases hn : n < k
  · rw [Ppoly, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hi
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs with h
      · exfalso; apply hi; ext; exact h.symm
      · simp
    · simp
  · rw [coeff_Ppoly_of_ge _ (Nat.le_of_not_lt hn)]
    exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (Nat.le_of_not_lt hn))).symm

theorem mem_agreeSet {h : Polynomial F} {f : Fin k → F} {x : F} :
    x ∈ agreeSet h f ↔ (h - Ppoly f).eval x = 0 := by
  simp only [agreeSet, mem_filter, mem_univ, true_and, eval_sub, eval_Ppoly]
  constructor
  · intro h; rw [← h, sub_self]
  · intro h; exact (sub_eq_zero.mp h).symm

omit [Fintype F] [DecidableEq F] in
/-- Coefficients of `Qpoly` at the top three positions. -/
theorem Qpoly_coeffs (hk : 1 ≤ k) (_h2 : (2 : F) = 0) {t : F} {T : Finset F}
    (hT : T.card = k + 1) :
    (Qpoly t T).coeff (k + 2) = 1 ∧
    (Qpoly t T).coeff (k + 1) = (∑ x ∈ T, x) + t ∧
    (Qpoly t T).coeff k = (∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x) ∧
    (Qpoly t T).natDegree = k + 2 := by
  have hprod_monic : (∏ x ∈ T, (X + C x)).Monic := by
    apply monic_prod_of_monic
    intro x _
    exact monic_X_add_C x
  have hprod_deg : (∏ x ∈ T, (X + C x)).natDegree = k + 1 := by
    rw [natDegree_prod_of_monic T (fun x => X + C x) (fun x _ => monic_X_add_C x)]
    simp [hT]
  have hcoeff_top : (∏ x ∈ T, (X + C x)).coeff (k + 1) = 1 := by
    rw [← hprod_deg]; exact hprod_monic.coeff_natDegree
  have hcoeff_next : (∏ x ∈ T, (X + C x)).coeff k = ∑ x ∈ T, x := by
    have h := prod_X_sub_C_coeff_card_pred T (fun x => -x) (by rw [hT]; omega)
    rw [hT] at h
    simp only [Nat.add_sub_cancel] at h
    have hprod : (∏ x ∈ T, (X + C x)) = ∏ i ∈ T, (X - C (-i)) := by
      apply Finset.prod_congr rfl
      intro x _
      simp
    rw [hprod, h, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp
  have hQ : Qpoly t T = X * (∏ x ∈ T, (X + C x)) + C t * (∏ x ∈ T, (X + C x)) := by
    rw [Qpoly, add_mul]
  have hcoeff : ∀ n : ℕ, (Qpoly t T).coeff (n + 1) =
      (∏ x ∈ T, (X + C x)).coeff n + t * (∏ x ∈ T, (X + C x)).coeff (n + 1) := by
    intro n
    rw [hQ, coeff_add, coeff_X_mul, coeff_C_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show k + 2 = (k + 1) + 1 from rfl, hcoeff, hcoeff_top,
      coeff_eq_zero_of_natDegree_lt (by rw [hprod_deg]; omega)]
    simp
  · rw [show k + 1 = k + 1 from rfl, hcoeff, hcoeff_next, hcoeff_top]
    ring
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hcoeff, hcoeff_next]
  · have hmonic : (Qpoly t T).Monic := by
      rw [Qpoly]
      exact (monic_X_add_C t).mul hprod_monic
    rw [Qpoly, natDegree_mul (monic_X_add_C t).ne_zero hprod_monic.ne_zero,
      natDegree_X_add_C, hprod_deg]
    omega

omit [Fintype F] [DecidableEq F] in
theorem neg_eq_self (h2 : (2 : F) = 0) (x : F) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_of_two_eq_zero h2 x)).symm

omit [Fintype F] [DecidableEq F] in
theorem add_eq_zero_iff (h2 : (2 : F) = 0) {x y : F} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = (x + y) + y := by
          rw [add_assoc, add_self_of_two_eq_zero h2, add_zero]
      _ = y := by rw [h, zero_add]
  · intro h; rw [h]; exact add_self_of_two_eq_zero h2 y

variable {h : Polynomial F}

omit [Fintype F] [DecidableEq F] in
theorem h_natDegree (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    h.natDegree = k + 2 := by
  rw [degree_eq_natDegree (by
    intro hh; rw [hh, degree_zero] at hdeg
    exact WithBot.bot_ne_coe (by exact_mod_cast hdeg))] at hdeg
  exact WithBot.coe_eq_coe.mp hdeg

omit [Fintype F] [DecidableEq F] in
theorem D_natDegree (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ))
    (f : Fin k → F) : (h - Ppoly f).natDegree = k + 2 := by
  apply le_antisymm
  · refine (natDegree_sub_le h (Ppoly f)).trans ?_
    rw [h_natDegree hdeg]
    apply max_le le_rfl
    by_contra hlt
    push Not at hlt
    have hne : (Ppoly f).coeff (Ppoly f).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr (by
        intro hh; rw [hh] at hlt; simp at hlt)
    exact hne (coeff_Ppoly_of_ge f (by omega))
  · by_contra hlt
    push Not at hlt
    have hc : (h - Ppoly f).coeff (k + 2) = h.coeff (k + 2) := by
      rw [coeff_sub, coeff_Ppoly_of_ge f (by omega), sub_zero]
    rw [coeff_eq_zero_of_natDegree_lt hlt] at hc
    have hlead : h.coeff (k + 2) ≠ 0 := by
      rw [← h_natDegree hdeg]
      exact leadingCoeff_ne_zero.mpr (by
        intro hh; rw [hh, degree_zero] at hdeg
        exact WithBot.bot_ne_coe (by exact_mod_cast hdeg))
    exact hlead hc.symm

omit [Fintype F] [DecidableEq F] in
theorem coeff_D (f : Fin k → F) {n : ℕ} (hn : k ≤ n) :
    (h - Ppoly f).coeff n = h.coeff n := by
  rw [coeff_sub, coeff_Ppoly_of_ge f hn, sub_zero]

omit [Fintype F] [DecidableEq F] in
theorem coeff_top_ne_zero (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    h.coeff (k + 2) ≠ 0 := by
  rw [← h_natDegree hdeg]
  exact leadingCoeff_ne_zero.mpr (by
    intro hh; rw [hh, degree_zero] at hdeg
    exact WithBot.bot_ne_coe (by exact_mod_cast hdeg))

omit [Fintype F] [DecidableEq F] in
/-- Coefficient comparison: a factorisation of `h - Ppoly f` gives the
locator conditions on `T`. -/
theorem conditions_of_factor (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    {t : F} {T : Finset F} (hT : T.card = k + 1)
    (hfact : h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t T) :
    (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t ∧
    (∏ x ∈ T, (X + C x)).coeff (k - 1) =
      h.coeff k / h.coeff (k + 2) +
        (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2 := by
  obtain ⟨hq2, hq1, hqk, -⟩ := Qpoly_coeffs hk h2 hT
  have hc := coeff_top_ne_zero hdeg
  have h1 : h.coeff (k + 1) = h.coeff (k + 2) * ((∑ x ∈ T, x) + t) := by
    have := congrArg (fun p : Polynomial F => p.coeff (k + 1)) hfact
    rw [coeff_D f (by omega), coeff_C_mul, hq1] at this
    exact this
  have hk' : h.coeff k = h.coeff (k + 2) *
      ((∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x)) := by
    have := congrArg (fun p : Polynomial F => p.coeff k) hfact
    rw [coeff_D f le_rfl, coeff_C_mul, hqk] at this
    exact this
  have ha : (∑ x ∈ T, x) + t = h.coeff (k + 1) / h.coeff (k + 2) := by
    rw [eq_div_iff hc, mul_comm]
    exact h1.symm
  have hsum : (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t := by
    calc (∑ x ∈ T, x) = ((∑ x ∈ T, x) + t) + t := by
          rw [add_assoc, add_self_of_two_eq_zero h2, add_zero]
      _ = h.coeff (k + 1) / h.coeff (k + 2) + t := by rw [ha]
  refine ⟨hsum, ?_⟩
  have hb : (∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x) =
      h.coeff k / h.coeff (k + 2) := by
    rw [eq_div_iff hc, mul_comm]
    exact hk'.symm
  calc (∏ x ∈ T, (X + C x)).coeff (k - 1)
      = ((∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x)) +
          t * (∑ x ∈ T, x) := by
        rw [add_assoc, ← two_mul, h2, zero_mul, add_zero]
    _ = h.coeff k / h.coeff (k + 2) + t * (∑ x ∈ T, x) := by rw [hb]
    _ = h.coeff k / h.coeff (k + 2) +
          (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2 := by
        rw [hsum]; ring

/-- Converse: locator conditions give an `f` with agreement set
`insert t T` and the factorisation. -/
theorem exists_f_of_conditions (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {t : F} {T : Finset F}
    (hT : T.card = k + 1)
    (hsum : (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t)
    (hcoeff : (∏ x ∈ T, (X + C x)).coeff (k - 1) =
      h.coeff k / h.coeff (k + 2) +
        (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2) :
    ∃ f : Fin k → F, agreeSet h f = insert t T ∧
      h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t T := by
  obtain ⟨hq2, hq1, hqk, hqdeg⟩ := Qpoly_coeffs hk h2 hT
  have hc := coeff_top_ne_zero hdeg
  set c := h.coeff (k + 2) with hcdef
  set a := h.coeff (k + 1) / c with hadef
  set b := h.coeff k / c with hbdef
  have hca : c * a = h.coeff (k + 1) := by
    rw [hadef]; exact mul_div_cancel₀ _ hc
  have hcb : c * b = h.coeff k := by
    rw [hbdef]; exact mul_div_cancel₀ _ hc
  have hPdeg : (h - C c * Qpoly t T).natDegree < k := by
    rw [Nat.lt_iff_le_pred hk, natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hn' : k ≤ n := by omega
    rw [coeff_sub, coeff_C_mul]
    by_cases hnk : n = k
    · rw [hnk, hqk, hcoeff, hsum, ← hcb]
      have hexpr : (b + a * t + t ^ 2) + t * (a + t) = b := by
        have htmp : (b + a * t + t ^ 2) + t * (a + t) =
            b + 2 * (a * t + t ^ 2) := by ring
        rw [htmp, h2]; simp
      rw [hexpr, sub_self]
    by_cases hnk1 : n = k + 1
    · rw [hnk1, hq1, hsum, ← hca]
      have hexpr : a + t + t = a := by
        rw [add_assoc, add_self_of_two_eq_zero h2, add_zero]
      rw [hexpr, sub_self]
    by_cases hnk2 : n = k + 2
    · rw [hnk2, hq2, mul_one, sub_self]
    · have h1 : h.coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [h_natDegree hdeg]; omega)
      have h2' : (Qpoly t T).coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hqdeg]; omega)
      rw [h1, h2', mul_zero, sub_zero]
  refine ⟨fun i : Fin k => (h - C c * Qpoly t T).coeff (i : ℕ), ?_, ?_⟩
  · ext x
    rw [mem_agreeSet, Ppoly_coeff _ hPdeg]
    have hD : h - (h - C c * Qpoly t T) = C c * Qpoly t T := by abel
    rw [hD]
    simp only [mem_insert]
    constructor
    · intro hx
      rw [eval_mul, eval_C, Qpoly, eval_mul, eval_add, eval_X, eval_C,
        eval_prod] at hx
      rcases mul_eq_zero.mp hx with hc0 | hx
      · exact absurd hc0 hc
      · rcases mul_eq_zero.mp hx with hxt | hx
        · left; exact (add_eq_zero_iff h2).mp hxt
        · right
          rw [Finset.prod_eq_zero_iff] at hx
          obtain ⟨y, hyT, hy⟩ := hx
          rw [eval_add, eval_X, eval_C] at hy
          have : x = y := (add_eq_zero_iff h2).mp hy
          rw [this]; exact hyT
    · intro hx
      rw [eval_mul, eval_C, Qpoly, eval_mul, eval_add, eval_X, eval_C,
        eval_prod]
      rcases hx with rfl | hxT
      · simp [add_self_of_two_eq_zero h2]
      · rw [← mul_assoc]
        apply mul_eq_zero_of_right
        rw [Finset.prod_eq_zero_iff]
        exact ⟨x, hxT, by simp [add_self_of_two_eq_zero h2]⟩
  · rw [Ppoly_coeff _ hPdeg]
    abel


omit [Fintype F] [DecidableEq F] in
theorem prod_sub_eq_prod_add (h2 : (2 : F) = 0) (T : Finset F) :
    (∏ x ∈ T, (X - C x)) = ∏ x ∈ T, (X + C x) := by
  apply Finset.prod_congr rfl
  intro x _
  rw [sub_eq_add_neg, ← map_neg, neg_eq_self h2]

omit [Fintype F] [DecidableEq F] in
theorem coeff_Ppoly_of_lt (f : Fin k → F) {n : ℕ} (hn : n < k) :
    (Ppoly f).coeff n = f ⟨n, hn⟩ := by
  rw [Ppoly, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with hji
    · exfalso; apply hj; ext; exact hji.symm
    · simp
  · simp

theorem agree_k2_factor (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    (hcard : (agreeSet h f).card = k + 2) {t : F} (ht : t ∈ agreeSet h f) :
    h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t ((agreeSet h f).erase t) := by
  have hDne : h - Ppoly f ≠ 0 := by
    intro hh
    have := D_natDegree hdeg f
    rw [hh] at this; simp at this
  have hroots : (h - Ppoly f).roots = (agreeSet h f).val := by
    apply roots_eq_of_degree_le_card_of_ne_zero _ _ hDne
    · intro x hx
      exact (mem_agreeSet).mp hx
    · rw [degree_eq_natDegree hDne, D_natDegree hdeg, hcard]
  have hfact := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := h - Ppoly f) (by rw [hroots, D_natDegree hdeg]; exact hcard)
  rw [hroots] at hfact
  have hlead : (h - Ppoly f).leadingCoeff = h.coeff (k + 2) := by
    rw [leadingCoeff, D_natDegree hdeg, coeff_D f (by omega)]
  rw [hlead] at hfact
  rw [← hfact]
  congr 1
  have hprod : ((agreeSet h f).val.map (fun a => X - C a)).prod =
      ∏ x ∈ agreeSet h f, (X - C x) := rfl
  rw [hprod, ← Finset.mul_prod_erase _ _ ht, Qpoly,
    prod_sub_eq_prod_add h2, sub_eq_add_neg, ← map_neg, neg_eq_self h2]

theorem agree_k1_factor (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    (hcard : (agreeSet h f).card = k + 1) :
    ∃ t : F, t ∈ agreeSet h f ∧
      h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t (agreeSet h f) := by
  have hDne : h - Ppoly f ≠ 0 := by
    intro hh
    have := D_natDegree hdeg f
    rw [hh] at this; simp at this
  have hdvd : (∏ x ∈ agreeSet h f, (X - C x)) ∣ h - Ppoly f := by
    have hle : (agreeSet h f).val ≤ (h - Ppoly f).roots := by
      rw [Finset.val_le_iff_val_subset]
      intro x hx
      exact (mem_roots hDne).mpr ((mem_agreeSet).mp hx)
    have h := (Multiset.prod_X_sub_C_dvd_iff_le_roots hDne
      (agreeSet h f).val).mpr hle
    exact h
  obtain ⟨Q0, hQ0⟩ := hdvd
  have hprod_monic : (∏ x ∈ agreeSet h f, (X - C x)).Monic :=
    monic_prod_X_sub_C _ _
  have hprod_deg : (∏ x ∈ agreeSet h f, (X - C x)).natDegree = k + 1 := by
    rw [natDegree_prod_of_monic (agreeSet h f) (fun x => X - C x)
      (fun x _ => monic_X_sub_C x)]
    simp [hcard]
  have hQ0ne : Q0 ≠ 0 := by
    intro hh; rw [hh, mul_zero] at hQ0; exact hDne hQ0
  have hQ0deg : Q0.natDegree = 1 := by
    have hdegD := D_natDegree hdeg f
    rw [hQ0, natDegree_mul hprod_monic.ne_zero hQ0ne, hprod_deg] at hdegD
    omega
  obtain ⟨u, hu, v, hQ0form⟩ := natDegree_eq_one.mp hQ0deg
  have hc := coeff_top_ne_zero hdeg
  have hu_eq : u = h.coeff (k + 2) := by
    have hlead : (h - Ppoly f).leadingCoeff =
        (∏ x ∈ agreeSet h f, (X - C x)).leadingCoeff * Q0.leadingCoeff := by
      rw [hQ0]; exact leadingCoeff_mul _ _
    rw [hprod_monic.leadingCoeff, one_mul] at hlead
    have hleadD : (h - Ppoly f).leadingCoeff = h.coeff (k + 2) := by
      rw [leadingCoeff, D_natDegree hdeg, coeff_D f (by omega)]
    rw [hleadD] at hlead
    have hleadQ0 : Q0.leadingCoeff = u := by
      rw [leadingCoeff, hQ0deg, ← hQ0form]
      simp
    rw [hleadQ0] at hlead
    exact hlead.symm
  refine ⟨v / h.coeff (k + 2), ?_, ?_⟩
  · rw [mem_agreeSet, hQ0, eval_mul]
    apply mul_eq_zero_of_right
    rw [← hQ0form]
    simp [hu_eq, mul_div_cancel₀ _ hc, add_self_of_two_eq_zero h2]
  · have hQ0eq : Q0 = C (h.coeff (k + 2)) * (X + C (v / h.coeff (k + 2))) := by
      rw [← hQ0form, hu_eq]
      rw [mul_add, mul_comm (C (h.coeff (k + 2))) X]
      congr 1
      rw [← C_mul, mul_div_cancel₀ _ hc]
    rw [hQ0, hQ0eq, Qpoly, prod_sub_eq_prod_add h2]
    ring

/-- The `f` attached to a locator pair, by choice (0 if conditions fail). -/
noncomputable def pairF (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) (t : F) (T : Finset F) :
    Fin k → F :=
  if hcond : T.card = k + 1 ∧
      (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t ∧
      (∏ x ∈ T, (X + C x)).coeff (k - 1) =
        h.coeff k / h.coeff (k + 2) +
          (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2 then
    Classical.choose (exists_f_of_conditions hk h2 hdeg hcond.1 hcond.2.1
      hcond.2.2)
  else 0

theorem pairF_spec (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {t : F} {T : Finset F}
    (hT : T.card = k + 1)
    (hsum : (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t)
    (hcoeff : (∏ x ∈ T, (X + C x)).coeff (k - 1) =
      h.coeff k / h.coeff (k + 2) +
        (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2) :
    agreeSet h (pairF hk h2 hdeg t T) = insert t T ∧
    h - Ppoly (pairF hk h2 hdeg t T) = C (h.coeff (k + 2)) * Qpoly t T := by
  rw [pairF, dite_eq_left ⟨hT, hsum, hcoeff⟩]
  exact Classical.choose_spec (exists_f_of_conditions hk h2 hdeg hT hsum hcoeff)

/-- The extra root attached to an agreement-`k+1` function, by choice. -/
noncomputable def k1tOf (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) (f : Fin k → F) : F :=
  if hcard : (agreeSet h f).card = k + 1 then
    Classical.choose (agree_k1_factor h2 hdeg hcard)
  else 0

theorem k1tOf_spec (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    (hcard : (agreeSet h f).card = k + 1) :
    k1tOf h2 hdeg f ∈ agreeSet h f ∧
    h - Ppoly f = C (h.coeff (k + 2)) * Qpoly (k1tOf h2 hdeg f) (agreeSet h f) := by
  rw [k1tOf, dite_eq_left hcard]
  exact Classical.choose_spec (agree_k1_factor h2 hdeg hcard)



omit [Fintype F] [DecidableEq F] in
theorem f_eq_of_factor_eq {f g : Fin k → F} {t : F} {T : Finset F}
    (hf : h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t T)
    (hg : h - Ppoly g = C (h.coeff (k + 2)) * Qpoly t T) : f = g := by
  have hP : Ppoly f = Ppoly g := by
    have h1 : h - Ppoly f = h - Ppoly g := by rw [hf, hg]
    linear_combination -h1
  funext i
  have h2 := congrArg (fun p : Polynomial F => p.coeff (i : ℕ)) hP
  rw [coeff_Ppoly_of_lt f i.isLt, coeff_Ppoly_of_lt g i.isLt] at h2
  exact h2

omit [Fintype F] [DecidableEq F] in
theorem t_eq_of_factor_eq (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ))
    {t s : F} {T : Finset F}
    (hfact : C (h.coeff (k + 2)) * Qpoly t T =
      C (h.coeff (k + 2)) * Qpoly s T) : t = s := by
  have hc : C (h.coeff (k + 2)) ≠ 0 := C_ne_zero.mpr (coeff_top_ne_zero hdeg)
  have hQ : Qpoly t T = Qpoly s T := mul_left_cancel₀ hc hfact
  rw [Qpoly, Qpoly] at hQ
  have hprod_ne : (∏ x ∈ T, (X + C x)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    exact monic_X_add_C x |>.ne_zero
  have hlin : X + C t = X + C s := mul_right_cancel₀ hprod_ne hQ
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff 0) hlin
  simpa using hcoeff

theorem h0 : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ},
    1 ≤ k → (2 : F) = 0 →
    ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
    let a : F := h.coeff (k + 1) / h.coeff (k + 2)
    let b : F := h.coeff k / h.coeff (k + 2)
    let agree : (Fin k → F) → ℕ := fun f =>
      (Finset.univ.filter (fun x : F =>
        (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
    let L : ℕ := (Finset.univ.filter
      (fun f : Fin k → F => agree f = k + 2)).card
    let L2 : ℕ := (Finset.univ.filter
      (fun f : Fin k → F => agree f = k + 1)).card
    let Nm : F → F → ℕ := fun α β =>
      ((Finset.univ.powersetCard (k + 1)).filter (fun T : Finset F =>
        ∑ x ∈ T, x = α ∧
        (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1) = β)).card
    let S : ℕ := ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)
    L2 + (k + 2) * L = S := by
  intro F _ _ _ k hk h2 h hdeg
  dsimp only
  classical
  set a : F := h.coeff (k + 1) / h.coeff (k + 2) with hadef
  set b : F := h.coeff k / h.coeff (k + 2) with hbdef
  set Right : Finset (Σ t : F, Finset F) :=
    univ.sigma (fun t => (powersetCard (k + 1) univ).filter (fun T =>
      (∑ x ∈ T, x) = a + t ∧
      (∏ x ∈ T, (X + C x)).coeff (k - 1) = b + a * t + t ^ 2)) with hRightdef
  set Left : Finset ((Fin k → F) ⊕ (Σ f : Fin k → F, F)) :=
    (univ.filter (fun f => (agreeSet h f).card = k + 1)).disjSum
      ((univ.filter (fun f => (agreeSet h f).card = k + 2)).sigma
        (fun f => agreeSet h f)) with hLeftdef
  set i : (Σ t : F, Finset F) → (Fin k → F) ⊕ (Σ f : Fin k → F, F) :=
    fun p => if p.1 ∈ p.2 then Sum.inl (pairF hk h2 hdeg p.1 p.2)
      else Sum.inr ⟨pairF hk h2 hdeg p.1 p.2, p.1⟩ with hidef
  set j : (Fin k → F) ⊕ (Σ f : Fin k → F, F) → (Σ t : F, Finset F) :=
    fun q => match q with
      | Sum.inl f => ⟨k1tOf h2 hdeg f, agreeSet h f⟩
      | Sum.inr p => ⟨p.2, (agreeSet h p.1).erase p.2⟩ with hjdef
  have hRight_card : Right.card = ∑ t : F,
      ((powersetCard (k + 1) univ).filter (fun T =>
        (∑ x ∈ T, x) = a + t ∧
        (∏ x ∈ T, (X + C x)).coeff (k - 1) = b + a * t + t ^ 2)).card := by
    rw [hRightdef, card_sigma]
  have hLeft_card : Left.card =
      (univ.filter (fun f : Fin k → F => (agreeSet h f).card = k + 1)).card +
        (k + 2) * (univ.filter (fun f : Fin k → F =>
          (agreeSet h f).card = k + 2)).card := by
    rw [hLeftdef, card_disjSum, card_sigma]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => k + 2) (by
      intro f hf
      rw [mem_filter] at hf
      exact hf.2)]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : Right.card = Left.card := by
    apply card_nbij' i j
    · -- i maps Right to Left
      intro p hp
      rw [Finset.mem_coe] at hp ⊢
      obtain ⟨t, T⟩ := p
      rw [hRightdef, mem_sigma] at hp
      obtain ⟨-, hpT⟩ := hp
      rw [mem_filter, mem_powersetCard] at hpT
      obtain ⟨⟨-, hTcard⟩, hsum, hcoeff⟩ := hpT
      obtain ⟨hagree, -⟩ := pairF_spec hk h2 hdeg hTcard hsum hcoeff
      by_cases htT : t ∈ T
      · have hi_eq : i ⟨t, T⟩ = Sum.inl (pairF hk h2 hdeg t T) := by
          rw [hidef]; simp [htT]
        rw [hi_eq, hLeftdef, inl_mem_disjSum, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hagree, insert_eq_of_mem htT]
        exact hTcard
      · have hi_eq : i ⟨t, T⟩ = Sum.inr ⟨pairF hk h2 hdeg t T, t⟩ := by
          rw [hidef]; simp [htT]
        rw [hi_eq, hLeftdef, inr_mem_disjSum, mem_sigma, mem_filter]
        refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
        · rw [hagree, card_insert_of_notMem htT, hTcard]
        · rw [hagree]; exact mem_insert_self t T
    · -- j maps Left to Right
      intro q hq
      rw [Finset.mem_coe] at hq ⊢
      cases q with
      | inl f =>
        rw [hLeftdef, inl_mem_disjSum, mem_filter] at hq
        obtain ⟨-, hfcard⟩ := hq
        obtain ⟨htmem, hfact⟩ := k1tOf_spec h2 hdeg hfcard
        have hj_eq : j (Sum.inl f) = ⟨k1tOf h2 hdeg f, agreeSet h f⟩ := rfl
        rw [hj_eq, hRightdef, mem_sigma, mem_filter, mem_powersetCard]
        refine ⟨mem_univ _, ⟨⟨subset_univ _, hfcard⟩, ?_⟩⟩
        exact conditions_of_factor hk h2 hdeg hfcard hfact
      | inr p =>
        obtain ⟨f, t⟩ := p
        rw [hLeftdef, inr_mem_disjSum, mem_sigma, mem_filter] at hq
        obtain ⟨⟨-, hfcard⟩, htmem⟩ := hq
        have hfact := agree_k2_factor h2 hdeg hfcard htmem
        have hTcard : ((agreeSet h f).erase t).card = k + 1 := by
          rw [card_erase_of_mem htmem, hfcard]; omega
        have hj_eq : j (Sum.inr ⟨f, t⟩) = ⟨t, (agreeSet h f).erase t⟩ := rfl
        rw [hj_eq, hRightdef, mem_sigma, mem_filter, mem_powersetCard]
        refine ⟨mem_univ _, ⟨⟨subset_univ _, hTcard⟩, ?_⟩⟩
        exact conditions_of_factor hk h2 hdeg hTcard hfact
    · -- left inverse
      intro p hp
      rw [Finset.mem_coe] at hp
      obtain ⟨t, T⟩ := p
      rw [hRightdef, mem_sigma] at hp
      obtain ⟨-, hpT⟩ := hp
      rw [mem_filter, mem_powersetCard] at hpT
      obtain ⟨⟨-, hTcard⟩, hsum, hcoeff⟩ := hpT
      obtain ⟨hagree, hfact⟩ := pairF_spec hk h2 hdeg hTcard hsum hcoeff
      by_cases htT : t ∈ T
      · have hi_eq : i ⟨t, T⟩ = Sum.inl (pairF hk h2 hdeg t T) := by
          rw [hidef]; simp [htT]
        have hfcard : (agreeSet h (pairF hk h2 hdeg t T)).card = k + 1 := by
          rw [hagree, insert_eq_of_mem htT]; exact hTcard
        obtain ⟨-, hfact1⟩ := k1tOf_spec h2 hdeg hfcard
        have ht_eq : k1tOf h2 hdeg (pairF hk h2 hdeg t T) = t := by
          apply t_eq_of_factor_eq hdeg (T := T)
          rw [hagree, insert_eq_of_mem htT] at hfact1
          rw [← hfact, ← hfact1]
        show j (i ⟨t, T⟩) = ⟨t, T⟩
        rw [hi_eq]
        show (⟨k1tOf h2 hdeg (pairF hk h2 hdeg t T),
          agreeSet h (pairF hk h2 hdeg t T)⟩ : Σ t : F, Finset F) = ⟨t, T⟩
        rw [ht_eq, hagree, insert_eq_of_mem htT]
      · have hi_eq : i ⟨t, T⟩ = Sum.inr ⟨pairF hk h2 hdeg t T, t⟩ := by
          rw [hidef]; simp [htT]
        show j (i ⟨t, T⟩) = ⟨t, T⟩
        rw [hi_eq]
        show (⟨t, (agreeSet h (pairF hk h2 hdeg t T)).erase t⟩ :
          Σ t : F, Finset F) = ⟨t, T⟩
        rw [hagree, erase_insert htT]
    · -- right inverse
      intro q hq
      rw [Finset.mem_coe] at hq
      cases q with
      | inl f =>
        rw [hLeftdef, inl_mem_disjSum, mem_filter] at hq
        obtain ⟨-, hfcard⟩ := hq
        obtain ⟨htmem, hfact⟩ := k1tOf_spec h2 hdeg hfcard
        obtain ⟨hsum, hcoeff⟩ := conditions_of_factor hk h2 hdeg hfcard hfact
        obtain ⟨hagree, hfact'⟩ :=
          pairF_spec hk h2 hdeg hfcard hsum hcoeff
        have hf_eq : pairF hk h2 hdeg (k1tOf h2 hdeg f) (agreeSet h f) = f :=
          f_eq_of_factor_eq hfact' hfact
        show i (j (Sum.inl f)) = Sum.inl f
        show i ⟨k1tOf h2 hdeg f, agreeSet h f⟩ = Sum.inl f
        have hi_eq : i ⟨k1tOf h2 hdeg f, agreeSet h f⟩ =
            Sum.inl (pairF hk h2 hdeg (k1tOf h2 hdeg f) (agreeSet h f)) := by
          rw [hidef]; simp [htmem]
        rw [hi_eq, hf_eq]
      | inr p =>
        obtain ⟨f, t⟩ := p
        rw [hLeftdef, inr_mem_disjSum, mem_sigma, mem_filter] at hq
        obtain ⟨⟨-, hfcard⟩, htmem⟩ := hq
        have hfact := agree_k2_factor h2 hdeg hfcard htmem
        have hTcard : ((agreeSet h f).erase t).card = k + 1 := by
          rw [card_erase_of_mem htmem, hfcard]; omega
        obtain ⟨hsum, hcoeff⟩ :=
          conditions_of_factor hk h2 hdeg hTcard hfact
        obtain ⟨hagree, hfact'⟩ :=
          pairF_spec hk h2 hdeg hTcard hsum hcoeff
        have hf_eq : pairF hk h2 hdeg t ((agreeSet h f).erase t) = f :=
          f_eq_of_factor_eq hfact' hfact
        show i (j (Sum.inr ⟨f, t⟩)) = Sum.inr ⟨f, t⟩
        show i ⟨t, (agreeSet h f).erase t⟩ = Sum.inr ⟨f, t⟩
        have ht_not : t ∉ (agreeSet h f).erase t := notMem_erase t _
        have hi_eq : i ⟨t, (agreeSet h f).erase t⟩ =
            Sum.inr ⟨pairF hk h2 hdeg t ((agreeSet h f).erase t), t⟩ := by
          rw [hidef]; simp [ht_not]
        rw [hi_eq, hf_eq]
  rw [hRight_card, hLeft_card] at hcard
  exact hcard.symm

end GapTwoH0
