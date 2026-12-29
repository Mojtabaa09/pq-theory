import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
import Mathlib.Tactic
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
open Polynomial Finset
namespace FoldDiag
variable {F : Type*} [Field F]
def gv (t1 t2 : F) (E : Fin 4 → F) (p p' : F) : F :=
  p' * p * E 0 + p' * (1 + t1 * p) * E 1 + (1 + t2 * p') * p * E 2 +
    (1 + t2 * p') * (1 + t1 * p) * E 3
theorem foldWords_two [DecidableEq F] {ι : Type*} (domain : ι ↪ F) (c : Fin 2 → F × F × F)
    (f : Fin (2 ^ 2) → ι → F) (i : ι) :
    ReedSolomon.foldWords domain 2 c f i =
      gv (c 0).1 (c 1).1 (fun k => f k i) ((c 0).2.1 + (c 0).2.2 * domain i)
        ((c 1).2.1 + (c 1).2.2 * domain i) := by
  delta ReedSolomon.foldWords ReedSolomon.foldRoundWords
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero]
  simp [ReedSolomon.equalDegreeWord, Fin.evens, Fin.odds, Fin.tail, gv]
  ring
theorem eval_foldPolynomials_two (c : Fin 2 → F × F × F) (W : Fin (2 ^ 2) → F[X]) (x : F) :
    (ReedSolomon.foldPolynomials 2 c W).eval x =
      gv (c 0).1 (c 1).1 (fun k => (W k).eval x) ((c 0).2.1 + (c 0).2.2 * x)
        ((c 1).2.1 + (c 1).2.2 * x) := by
  delta ReedSolomon.foldPolynomials
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero]
  simp [ReedSolomon.foldRoundPolynomials, ReedSolomon.affineMultiplier, Fin.evens, Fin.odds,
    Fin.tail, gv]
  ring
theorem natDegree_foldPolynomials_le {D : ℕ} (c : Fin 2 → F × F × F) (W : Fin (2 ^ 2) → F[X])
    (hW : ∀ k, (W k).natDegree ≤ D) :
    (ReedSolomon.foldPolynomials 2 c W).natDegree ≤ D + 2 := by
  have hround : ∀ (D' : ℕ) (x : F × F × F) {m : ℕ} (U : Fin (2 ^ (m + 1)) → F[X]),
      (∀ k, (U k).natDegree ≤ D') → ∀ i, (ReedSolomon.foldRoundPolynomials x U i).natDegree ≤ D' + 1 := by
    intro D' x m U hU i
    unfold ReedSolomon.foldRoundPolynomials
    refine (natDegree_add_le _ _).trans (max_le ((hU _).trans (by omega)) ?_)
    refine natDegree_mul_le.trans ?_
    have h1 := ReedSolomon.natDegree_affineMultiplier_le x.2.1 x.2.2
    have h2 : (Fin.evens U i + C x.1 * Fin.odds U i).natDegree ≤ D' :=
      (natDegree_add_le _ _).trans (max_le (hU _)
        (natDegree_mul_le.trans (by simp only [natDegree_C, zero_add]; exact hU _)))
    omega
  have hform : ReedSolomon.foldPolynomials 2 c W =
      ReedSolomon.foldRoundPolynomials (c (Fin.succ 0))
        (ReedSolomon.foldRoundPolynomials (c 0) W) 0 := by
    delta ReedSolomon.foldPolynomials
    simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero, Fin.tail]
  rw [hform]
  exact hround (D + 1) (c (Fin.succ 0)) _ (fun i => hround D (c 0) W hW i) 0
variable [Fintype F] [DecidableEq F]
def Q (k m n r : F) : Finset (F × F) :=
  univ.filter fun P => k + m * P.1 + n * P.2 + r * P.1 * P.2 = 0
theorem mem_Q {k m n r : F} {P : F × F} :
    P ∈ Q k m n r ↔ k + m * P.1 + n * P.2 + r * P.1 * P.2 = 0 := by
  simp [Q]
theorem Q_hyp {k m n r : F} (hr : r ≠ 0) (hD : k * r - m * n ≠ 0) :
    #(Q k m n r) = Fintype.card F - 1 := by
  have key : Q k m n r = (univ.erase (-n / r)).image fun p => (p, -(k + m * p) / (n + r * p)) := by
    ext ⟨p, p'⟩
    simp only [mem_Q, mem_image, mem_erase, mem_univ, and_true, Prod.mk.injEq]
    constructor
    · intro h
      have hn : n + r * p ≠ 0 := fun h0 => hD (by linear_combination r * h - (m + r * p') * h0)
      refine ⟨p, fun hp => hn ?_, rfl, ?_⟩
      · rw [hp]; field_simp; ring
      · rw [div_eq_iff hn]; linear_combination -h
    · rintro ⟨p0, hp0, rfl, rfl⟩
      have hn : n + r * p0 ≠ 0 := fun h0 => hp0 (by field_simp; linear_combination h0)
      have := mul_div_cancel₀ (-(k + m * p0)) hn
      linear_combination this
  rw [key, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_erase_of_mem (mem_univ _),
    card_univ]
theorem Q_line {k m n : F} (hn : n ≠ 0) : #(Q k m n 0) = Fintype.card F := by
  have key : Q k m n 0 = univ.image fun p => (p, -(k + m * p) / n) := by
    ext ⟨p, p'⟩
    simp only [mem_Q, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨p, rfl, by rw [div_eq_iff hn]; linear_combination -h⟩
    · rintro ⟨p0, rfl, rfl⟩
      have := mul_div_cancel₀ (-(k + m * p0)) hn
      linear_combination this
  rw [key, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ]
theorem Q_swap (k m n r : F) : #(Q k m n r) = #(Q k n m r) := by
  refine card_equiv (Equiv.prodComm F F) fun P => ?_
  simp only [mem_Q, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  constructor <;> intro h <;> linear_combination h
theorem Q_le {k m n r : F} (h : ¬ (k = 0 ∧ m = 0 ∧ n = 0 ∧ r = 0)) :
    #(Q k m n r) ≤ 2 * Fintype.card F - 1 := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  by_cases hr : r ≠ 0
  · by_cases hD : k * r - m * n ≠ 0
    · rw [Q_hyp hr hD]; omega
    · push Not at hD
      have hsub : Q k m n r ⊆ (univ ×ˢ {-(m / r)}) ∪ ({-(n / r)} ×ˢ univ) := by
        intro P hP
        rw [mem_Q] at hP
        have hprod : (r * P.1 + n) * (r * P.2 + m) = 0 := by
          linear_combination r * hP - hD
        rcases mul_eq_zero.mp hprod with h1 | h1
        · refine mem_union_right _ (mem_product.mpr ⟨mem_singleton.mpr ?_, mem_univ _⟩)
          rw [← neg_div, eq_div_iff hr]; linear_combination h1
        · refine mem_union_left _ (mem_product.mpr ⟨mem_univ _, mem_singleton.mpr ?_⟩)
          rw [← neg_div, eq_div_iff hr]; linear_combination h1
      have hcard := card_le_card hsub
      have hunion := card_union_add_card_inter (univ ×ˢ {-(m / r)} : Finset (F × F))
        ({-(n / r)} ×ˢ univ)
      have hinter : 1 ≤ #((univ ×ˢ {-(m / r)} : Finset (F × F)) ∩ ({-(n / r)} ×ˢ univ)) := by
        refine (card_singleton _).symm.trans_le (card_le_card (s := {(-(n / r), -(m / r))}) ?_)
        intro P hP
        rw [mem_singleton] at hP
        subst hP
        exact mem_inter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_singleton_self _⟩,
          mem_product.mpr ⟨mem_singleton_self _, mem_univ _⟩⟩
      simp only [card_product, card_singleton, card_univ, mul_one, one_mul] at hunion
      omega
  · push Not at hr
    subst hr
    by_cases hn : n ≠ 0
    · rw [Q_line hn]; omega
    · push Not at hn
      subst hn
      by_cases hm : m ≠ 0
      · rw [Q_swap, Q_line hm]; omega
      · push Not at hm
        subst hm
        have hk : k ≠ 0 := fun hk => h ⟨hk, rfl, rfl, rfl⟩
        have : Q k 0 0 0 = ∅ := by
          ext P
          simp [mem_Q, hk]
        rw [this, card_empty]; omega
theorem card_Q_good_ge {k m n r : F} (h : ¬ (k = 0 ∧ m = 0 ∧ n = 0 ∧ r = 0)) :
    (Fintype.card F - 1) ^ 2 ≤
      #(univ.filter fun P : F × F => k + m * P.1 + n * P.2 + r * P.1 * P.2 ≠ 0) := by
  have hQ := Q_le h
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (F × F)))
    (p := fun P => k + m * P.1 + n * P.2 + r * P.1 * P.2 = 0)
  rw [card_univ, Fintype.card_prod] at htot
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card F = t + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [ht] at hQ htot ⊢
  simp only [Nat.add_sub_cancel] at ⊢
  have hQ' : #(Q k m n r) ≤ 2 * t + 1 := by omega
  have hid : t ^ 2 + (2 * t + 1) = (t + 1) * (t + 1) := by ring
  have htot' : #(Q k m n r) +
      #(univ.filter fun P : F × F => k + m * P.1 + n * P.2 + r * P.1 * P.2 ≠ 0) =
      (t + 1) * (t + 1) := htot
  omega
theorem card_affine_good {k m n : F} (h : ¬ (m = 0 ∧ n = 0)) :
    #(univ.filter fun P : F × F => k + m * P.1 + n * P.2 ≠ 0) =
      Fintype.card F * (Fintype.card F - 1) := by
  have hzeros : #(Q k m n 0) = Fintype.card F := by
    by_cases hn : n ≠ 0
    · exact Q_line hn
    · push Not at hn
      have hm : m ≠ 0 := fun hm => h ⟨hm, hn⟩
      rw [Q_swap, Q_line hm]
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (F × F)))
    (p := fun P => k + m * P.1 + n * P.2 + 0 * P.1 * P.2 = 0)
  rw [card_univ, Fintype.card_prod] at htot
  have hfilter : (univ.filter fun P : F × F => k + m * P.1 + n * P.2 ≠ 0) =
      univ.filter fun P : F × F => ¬ (k + m * P.1 + n * P.2 + 0 * P.1 * P.2 = 0) :=
    filter_congr fun P _ => by simp
  rw [hfilter]
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, Fintype.card F = t + 1 := ⟨Fintype.card F - 1, by omega⟩
  rw [ht] at hzeros htot ⊢
  simp only [Nat.add_sub_cancel] at ⊢
  have hid : (t + 1) * t + (t + 1) = (t + 1) * (t + 1) := by ring
  have htot' : #(Q k m n 0) +
      #(univ.filter fun P : F × F => ¬ (k + m * P.1 + n * P.2 + 0 * P.1 * P.2 = 0)) =
      (t + 1) * (t + 1) := htot
  omega
def rr (θ : F × F) (E : Fin 4 → F) : F := E 0 + θ.1 * E 1 + θ.2 * E 2 + θ.1 * θ.2 * E 3
theorem rr_good_ge {E : Fin 4 → F} (hE : E ≠ 0) :
    (Fintype.card F - 1) ^ 2 ≤ #(univ.filter fun θ : F × F => rr θ E ≠ 0) := by
  have hfilter : (univ.filter fun θ : F × F => rr θ E ≠ 0) =
      univ.filter fun θ : F × F => E 0 + E 1 * θ.1 + E 2 * θ.2 + E 3 * θ.1 * θ.2 ≠ 0 :=
    filter_congr fun θ _ => by
      rw [show rr θ E = E 0 + E 1 * θ.1 + E 2 * θ.2 + E 3 * θ.1 * θ.2 from by
        unfold rr; ring]
  rw [hfilter]
  refine card_Q_good_ge fun ⟨h0, h1, h2, h3⟩ => hE ?_
  funext i
  fin_cases i <;> simp [h0, h1, h2, h3]
def chEquiv : (Fin 2 → F × F × F) ≃ (F × F) × ((F × F) × (F × F)) where
  toFun c := (((c 0).1, (c 1).1), (((c 0).2.2, (c 1).2.2), ((c 0).2.1, (c 1).2.1)))
  invFun p := ![(p.1.1, p.2.2.1, p.2.1.1), (p.1.2, p.2.2.2, p.2.1.2)]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
theorem card_sigma_filter {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (T : A → Finset B) :
    #(univ.filter fun p : A × B => p.2 ∈ T p.1) = ∑ a, #(T a) := by
  rw [card_filter, Fintype.sum_prod_type]
  simp
omit [Field F] [DecidableEq F] in
theorem card_challenges : Fintype.card (Fin 2 → F × F × F) = Fintype.card F ^ 6 := by
  simp [Fintype.card_prod]; ring
theorem card_ch_filter (Lval : (F × F) → (F × F) → (F × F) → F) :
    #(univ.filter fun c : Fin 2 → F × F × F =>
      Lval (chEquiv c).1 (chEquiv c).2.1 (chEquiv c).2.2 ≠ 0) =
      ∑ θ : F × F, ∑ b : F × F, #(univ.filter fun a : F × F => Lval θ b a ≠ 0) := by
  have step1 : #(univ.filter fun c : Fin 2 → F × F × F =>
        Lval (chEquiv c).1 (chEquiv c).2.1 (chEquiv c).2.2 ≠ 0) =
      ∑ θ : F × F, #(univ.filter fun ba : (F × F) × (F × F) => Lval θ ba.1 ba.2 ≠ 0) := by
    rw [← card_sigma_filter (fun θ => univ.filter fun ba : (F × F) × (F × F) => Lval θ ba.1 ba.2 ≠ 0)]
    refine card_equiv chEquiv fun c => ?_
    simp
  rw [step1]
  refine sum_congr rfl fun θ _ => ?_
  have hset : (univ.filter fun ba : (F × F) × (F × F) => Lval θ ba.1 ba.2 ≠ 0) =
      univ.filter fun ba : (F × F) × (F × F) =>
        ba.2 ∈ univ.filter fun a : F × F => Lval θ ba.1 a ≠ 0 := by
    ext ba
    simp
  rw [hset]
  exact card_sigma_filter (fun b : F × F => univ.filter fun a : F × F => Lval θ b a ≠ 0)
theorem sum_ge_of_subset {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (g : ι → ℕ)
    (m : ℕ) (h : ∀ i ∈ S, m ≤ g i) : #S * m ≤ ∑ i, g i := by
  calc #S * m = ∑ _i ∈ S, m := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ S, g i := sum_le_sum h
    _ ≤ ∑ i, g i := sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => Nat.zero_le _
theorem card_ne_pair :
    #(univ.filter fun θ : F × F => θ.1 ≠ 0 ∧ θ.2 ≠ 0) = (Fintype.card F - 1) ^ 2 := by
  have hset : (univ.filter fun θ : F × F => θ.1 ≠ 0 ∧ θ.2 ≠ 0) =
      (univ.filter fun x : F => x ≠ 0) ×ˢ (univ.filter fun x : F => x ≠ 0) := by
    ext θ
    simp [mem_product]
  have hcard : #(univ.filter fun x : F => x ≠ 0) = Fintype.card F - 1 := by
    have : (univ.filter fun x : F => x ≠ 0) = univ.erase 0 := by
      ext x
      simp
    rw [this, card_erase_of_mem (mem_univ 0), card_univ]
  rw [hset, card_product, hcard, pow_two]
section Diag
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (domain : ι ↪ F) (d : ℕ)
noncomputable def nodePoly : F[X] := ∏ i, (X - C (domain i))
noncomputable def lam (Q : F[X]) : F :=
  Q.coeff (d + 3) + (-(nodePoly domain).coeff (d + 3)) * Q.coeff (d + 4) +
    (-(nodePoly domain).coeff (d + 2) + (nodePoly domain).coeff (d + 3) ^ 2) * Q.coeff (d + 5)
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem lam_add (Q R : F[X]) : lam domain d (Q + R) = lam domain d Q + lam domain d R := by
  simp [lam]; ring
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem lam_sub (Q R : F[X]) : lam domain d (Q - R) = lam domain d Q - lam domain d R := by
  simp [lam]; ring
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem lam_C_mul (s : F) (Q : F[X]) : lam domain d (C s * Q) = s * lam domain d Q := by
  simp [lam, coeff_C_mul]; ring
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem node_monic : (nodePoly domain).Monic :=
  monic_prod_of_monic univ _ fun i _ => monic_X_sub_C (domain i)
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem node_natDegree (hn : Fintype.card ι = d + 4) : (nodePoly domain).natDegree = d + 4 := by
  have h := natDegree_prod_of_monic (s := (univ : Finset ι))
    (f := fun i => X - C (domain i)) (fun i _ => monic_X_sub_C _)
  simp only [natDegree_X_sub_C, sum_const, card_univ, hn, smul_eq_mul, mul_one] at h
  exact h
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem node_coeff_d4 (hn : Fintype.card ι = d + 4) : (nodePoly domain).coeff (d + 4) = 1 := by
  have h := (node_monic domain).coeff_natDegree
  rwa [node_natDegree domain d hn] at h
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem node_coeff_d5 (hn : Fintype.card ι = d + 4) : (nodePoly domain).coeff (d + 5) = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [node_natDegree domain d hn]; omega)
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem lam_node (hn : Fintype.card ι = d + 4) : lam domain d (nodePoly domain) = 0 := by
  unfold lam
  rw [node_coeff_d4 domain d hn, node_coeff_d5 domain d hn]
  simp
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem lam_X_node (hn : Fintype.card ι = d + 4) : lam domain d (X * nodePoly domain) = 0 := by
  have h3 : (X * nodePoly domain).coeff (d + 3) = (nodePoly domain).coeff (d + 2) :=
    coeff_X_mul _ _
  have h4 : (X * nodePoly domain).coeff (d + 4) = (nodePoly domain).coeff (d + 3) :=
    coeff_X_mul _ _
  have h5 : (X * nodePoly domain).coeff (d + 5) = (nodePoly domain).coeff (d + 4) :=
    coeff_X_mul _ _
  unfold lam
  rw [h3, h4, h5, node_coeff_d4 domain d hn]
  ring
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem lam_eq_zero_of_natDegree_le {Q : F[X]} (hQ : Q.natDegree ≤ d + 2) :
    lam domain d Q = 0 := by
  have h3 : Q.coeff (d + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h4 : Q.coeff (d + 4) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h5 : Q.coeff (d + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp [lam, h3, h4, h5]
omit [Fintype F] [DecidableEq F] in
theorem eq_C_add_C_mul_X {R : F[X]} (hR : R.natDegree ≤ 1) :
    R = C (R.coeff 0) + C (R.coeff 1) * X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have h0 : R.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [h0]
omit [Fintype F] [DecidableEq F] [DecidableEq ι] in
theorem lam_eq_zero_of_dvd_node (hn : Fintype.card ι = d + 4) {Q : F[X]}
    (hQdeg : Q.natDegree ≤ d + 5) (hdvd : nodePoly domain ∣ Q) : lam domain d Q = 0 := by
  obtain ⟨R, rfl⟩ := hdvd
  by_cases hR : R = 0
  · subst hR
    simp [lam]
  · have hRdeg : R.natDegree ≤ 1 := by
      have hmul := (node_monic domain).natDegree_mul' hR
      rw [node_natDegree domain d hn] at hmul
      omega
    have hReq : nodePoly domain * R =
        C (R.coeff 0) * nodePoly domain + C (R.coeff 1) * (X * nodePoly domain) := by
      conv_lhs => rw [eq_C_add_C_mul_X hRdeg]
      ring
    rw [hReq, lam_add, lam_C_mul, lam_C_mul, lam_node domain d hn, lam_X_node domain d hn]
    simp
omit [Fintype F] [DecidableEq F] [Fintype ι] in
theorem prod_dvd_of_eval_eq_zero (s : Finset ι) (f : ι → F) (hf : Set.InjOn f s) (Q : F[X])
    (hQ : ∀ i ∈ s, Q.eval (f i) = 0) : (∏ i ∈ s, (X - C (f i))) ∣ Q := by
  revert hf Q hQ
  induction s using Finset.induction with
  | empty => intro hf Q hQ; simp
  | insert a s ha ih =>
    intro hf Q hQ
    have hfa : (X - C (f a)) ∣ Q :=
      dvd_iff_isRoot.mpr (hQ a (mem_insert_self a s))
    obtain ⟨Q1, hQ1⟩ := hfa
    have hQ1eval : ∀ i ∈ s, Q1.eval (f i) = 0 := by
      intro i hi
      have h0 : Q.eval (f i) = 0 := hQ i (mem_insert_of_mem hi)
      rw [hQ1] at h0
      simp only [eval_mul, eval_sub, eval_X, eval_C] at h0
      have hne : f i - f a ≠ 0 := by
        refine sub_ne_zero.mpr fun h => ha ?_
        have hia : i = a := hf (mem_insert_of_mem hi) (mem_insert_self a s) h
        rw [← hia]; exact hi
      exact (mul_eq_zero.mp h0).resolve_left hne
    obtain ⟨Q2, hQ2⟩ := ih (Set.InjOn.mono (by intro i hi; exact mem_insert_of_mem hi) hf) Q1 hQ1eval
    refine ⟨Q2, ?_⟩
    rw [prod_insert ha, hQ1, hQ2]
    ring
noncomputable def rowPoly (f : Fin (2 ^ 2) → ι → F) (k : Fin (2 ^ 2)) : F[X] :=
  Lagrange.interpolate univ domain (f k)
omit [Fintype F] [DecidableEq F] in
theorem eval_rowPoly (f : Fin (2 ^ 2) → ι → F) (k : Fin (2 ^ 2)) (i : ι) :
    (rowPoly domain f k).eval (domain i) = f k i :=
  Lagrange.eval_interpolate_at_node _ domain.injective.injOn (mem_univ i)
omit [Fintype F] in
theorem natDegree_rowPoly_le (hn : Fintype.card ι = d + 4) (f : Fin (2 ^ 2) → ι → F)
    (k : Fin (2 ^ 2)) : (rowPoly domain f k).natDegree ≤ d + 3 := by
  have hdeg := Lagrange.degree_interpolate_lt (s := (univ : Finset ι)) (v := domain) (r := f k)
    domain.injective.injOn
  rw [card_univ, hn] at hdeg
  have hnat : (rowPoly domain f k).natDegree < d + 4 := by
    by_cases h0 : rowPoly domain f k = 0
    · rw [h0]; simp
    · exact (natDegree_lt_iff_degree_lt h0).mpr hdeg
  omega
noncomputable def alphaVec (f : Fin (2 ^ 2) → ι → F) : Fin 4 → F :=
  fun k => (rowPoly domain f k).coeff (d + 1)
noncomputable def betaVec (f : Fin (2 ^ 2) → ι → F) : Fin 4 → F :=
  fun k => (rowPoly domain f k).coeff (d + 2)
noncomputable def gammaVec (f : Fin (2 ^ 2) → ι → F) : Fin 4 → F :=
  fun k => (rowPoly domain f k).coeff (d + 3)
def lamK (θ b : F × F) (α β γ : Fin 4 → F) (e1 e2 : F) : F :=
  b.1 * b.2 * rr θ α + e1 * (b.1 * b.2 * rr θ β) + e2 * (b.1 * b.2 * rr θ γ) +
    b.1 * (β 2 + θ.1 * β 3) + b.2 * (β 1 + θ.2 * β 3) +
    e1 * (b.1 * (γ 2 + θ.1 * γ 3) + b.2 * (γ 1 + θ.2 * γ 3)) + γ 3
def lamM (θ b : F × F) (β γ : Fin 4 → F) (e1 : F) : F :=
  b.2 * rr θ β + e1 * b.2 * rr θ γ + (γ 2 + θ.1 * γ 3)
def lamN (θ b : F × F) (β γ : Fin 4 → F) (e1 : F) : F :=
  b.1 * rr θ β + e1 * b.1 * rr θ γ + (γ 1 + θ.2 * γ 3)
def lamVal (θ b a : F × F) (α β γ : Fin 4 → F) (e1 e2 : F) : F :=
  lamK θ b α β γ e1 e2 + lamM θ b β γ e1 * a.1 + lamN θ b β γ e1 * a.2 + rr θ γ * a.1 * a.2
omit [Fintype F] [DecidableEq F] in
theorem coeff_quad (c0 c1 c2 : F) (P : F[X]) (hP : P.natDegree ≤ d + 3) :
    ((C c0 + C c1 * X + C c2 * X ^ 2) * P).coeff (d + 3) =
        c0 * P.coeff (d + 3) + c1 * P.coeff (d + 2) + c2 * P.coeff (d + 1) ∧
      ((C c0 + C c1 * X + C c2 * X ^ 2) * P).coeff (d + 4) =
        c1 * P.coeff (d + 3) + c2 * P.coeff (d + 2) ∧
      ((C c0 + C c1 * X + C c2 * X ^ 2) * P).coeff (d + 5) = c2 * P.coeff (d + 3) := by
  have h4 : P.coeff (d + 4) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h5 : P.coeff (d + 5) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have hx : ∀ m : ℕ, ((C c1 * X) * P).coeff (m + 1) = c1 * P.coeff m := by
    intro m
    have : (C c1 * X) * P = C c1 * (X * P) := by ring
    rw [this, coeff_C_mul, coeff_X_mul]
  have hx2 : ∀ m : ℕ, ((C c2 * X ^ 2) * P).coeff (m + 2) = c2 * P.coeff m := by
    intro m
    have h1 : (C c2 * X ^ 2) * P = C c2 * (X ^ 2 * P) := by ring
    have h2 : (X ^ 2 * P).coeff (m + 2) = P.coeff m := coeff_X_pow_mul P 2 m
    rw [h1, coeff_C_mul, h2]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [add_mul, coeff_add, coeff_C_mul] <;>
    rw [hx, hx2] <;> simp [h4, h5]
omit [Fintype F] [DecidableEq F] in
theorem foldPolynomials_two_eq (c : Fin 2 → F × F × F) (W : Fin (2 ^ 2) → F[X]) :
    ReedSolomon.foldPolynomials 2 c W =
      ReedSolomon.affineMultiplier (c 0).2.1 (c 0).2.2 *
          ReedSolomon.affineMultiplier (c 1).2.1 (c 1).2.2 * W 0 +
        ReedSolomon.affineMultiplier (c 1).2.1 (c 1).2.2 *
          (1 + C (c 0).1 * ReedSolomon.affineMultiplier (c 0).2.1 (c 0).2.2) * W 1 +
        (1 + C (c 1).1 * ReedSolomon.affineMultiplier (c 1).2.1 (c 1).2.2) *
          ReedSolomon.affineMultiplier (c 0).2.1 (c 0).2.2 * W 2 +
        (1 + C (c 1).1 * ReedSolomon.affineMultiplier (c 1).2.1 (c 1).2.2) *
          (1 + C (c 0).1 * ReedSolomon.affineMultiplier (c 0).2.1 (c 0).2.2) * W 3 := by
  delta ReedSolomon.foldPolynomials
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero]
  simp [ReedSolomon.foldRoundPolynomials, ReedSolomon.affineMultiplier, Fin.evens, Fin.odds,
    Fin.tail]
  ring
omit [Fintype F] in
theorem lam_fold (hn : Fintype.card ι = d + 4) (c : Fin 2 → F × F × F)
    (f : Fin (2 ^ 2) → ι → F) :
    lam domain d (ReedSolomon.foldPolynomials 2 c (rowPoly domain f)) =
      lamVal ((c 0).1, (c 1).1) ((c 0).2.2, (c 1).2.2) ((c 0).2.1, (c 1).2.1)
        (alphaVec domain d f) (betaVec domain d f) (gammaVec domain d f)
        (-(nodePoly domain).coeff (d + 3))
        (-(nodePoly domain).coeff (d + 2) + (nodePoly domain).coeff (d + 3) ^ 2) := by
  set θ1 := (c 0).1 with hθ1
  set θ2 := (c 1).1 with hθ2
  set a1 := (c 0).2.1 with ha1
  set a2 := (c 1).2.1 with ha2
  set b1 := (c 0).2.2 with hb1
  set b2 := (c 1).2.2 with hb2
  have hfac0 : ReedSolomon.affineMultiplier a1 b1 * ReedSolomon.affineMultiplier a2 b2 =
      C (a1 * a2) + C (a1 * b2 + a2 * b1) * X + C (b1 * b2) * X ^ 2 := by
    simp [ReedSolomon.affineMultiplier]; ring
  have hfac1 : ReedSolomon.affineMultiplier a2 b2 *
        (1 + C θ1 * ReedSolomon.affineMultiplier a1 b1) =
      C (a2 * (1 + θ1 * a1)) + C (b2 * (1 + θ1 * a1) + a2 * θ1 * b1) * X +
        C (θ1 * b1 * b2) * X ^ 2 := by
    simp [ReedSolomon.affineMultiplier]; ring
  have hfac2 : (1 + C θ2 * ReedSolomon.affineMultiplier a2 b2) *
        ReedSolomon.affineMultiplier a1 b1 =
      C (a1 * (1 + θ2 * a2)) + C (b1 * (1 + θ2 * a2) + a1 * θ2 * b2) * X +
        C (θ2 * b1 * b2) * X ^ 2 := by
    simp [ReedSolomon.affineMultiplier]; ring
  have hfac3 : (1 + C θ2 * ReedSolomon.affineMultiplier a2 b2) *
        (1 + C θ1 * ReedSolomon.affineMultiplier a1 b1) =
      C ((1 + θ2 * a2) * (1 + θ1 * a1)) +
        C (θ2 * b2 * (1 + θ1 * a1) + (1 + θ2 * a2) * θ1 * b1) * X +
        C (θ1 * θ2 * b1 * b2) * X ^ 2 := by
    simp [ReedSolomon.affineMultiplier]; ring
  have hq0 := coeff_quad d (a1 * a2) (a1 * b2 + a2 * b1) (b1 * b2) (rowPoly domain f 0)
    (natDegree_rowPoly_le domain d hn f 0)
  have hq1 := coeff_quad d (a2 * (1 + θ1 * a1)) (b2 * (1 + θ1 * a1) + a2 * θ1 * b1)
    (θ1 * b1 * b2) (rowPoly domain f 1) (natDegree_rowPoly_le domain d hn f 1)
  have hq2 := coeff_quad d (a1 * (1 + θ2 * a2)) (b1 * (1 + θ2 * a2) + a1 * θ2 * b2)
    (θ2 * b1 * b2) (rowPoly domain f 2) (natDegree_rowPoly_le domain d hn f 2)
  have hq3 := coeff_quad d ((1 + θ2 * a2) * (1 + θ1 * a1))
    (θ2 * b2 * (1 + θ1 * a1) + (1 + θ2 * a2) * θ1 * b1) (θ1 * θ2 * b1 * b2)
    (rowPoly domain f 3) (natDegree_rowPoly_le domain d hn f 3)
  rw [foldPolynomials_two_eq, hfac0, hfac1, hfac2, hfac3]
  unfold lam lamVal lamK lamM lamN rr alphaVec betaVec gammaVec
  simp only [coeff_add, hq0.1, hq1.1, hq2.1, hq3.1, hq0.2.1, hq1.2.1, hq2.2.1, hq3.2.1,
    hq0.2.2, hq1.2.2, hq2.2.2, hq3.2.2]
  ring
omit [Fintype F] in
theorem fold_rowPoly_eval (f : Fin (2 ^ 2) → ι → F) (c : Fin 2 → F × F × F) (i : ι) :
    (ReedSolomon.foldPolynomials 2 c (rowPoly domain f)).eval (domain i) =
      ReedSolomon.foldWords domain 2 c f i := by
  rw [eval_foldPolynomials_two, foldWords_two]
  congr 2
  funext k
  exact eval_rowPoly domain f k i
omit [DecidableEq ι] in
theorem eq_univ_of_card_ge (hn : Fintype.card ι = d + 4) (S : Finset ι)
    (hS : d + 2 + 2 ≤ #S) : S = univ := by
  refine eq_univ_of_card S ?_
  have hle := card_le_univ S
  rw [hn] at hle
  omega
omit [Fintype F] in
theorem exc_lam_eq_zero (hn : Fintype.card ι = d + 4) (f : Fin (2 ^ 2) → ι → F)
    (c : Fin 2 → F × F × F)
    (hexc : ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c f) :
    lam domain d (ReedSolomon.foldPolynomials 2 c (rowPoly domain f)) = 0 := by
  obtain ⟨P, hPdeg, S, hS, hScard, -⟩ := hexc
  have hSuniv : S = univ := eq_univ_of_card_ge d hn S hScard
  set G := ReedSolomon.foldPolynomials 2 c (rowPoly domain f) with hG
  have hPnat : P.natDegree ≤ d + 2 := natDegree_le_of_degree_le hPdeg
  have hvanish : ∀ i, (G - P).eval (domain i) = 0 := by
    intro i
    rw [eval_sub, hG, fold_rowPoly_eval, ← hS i (by rw [hSuniv]; exact mem_univ i), sub_self]
  have hdvd : nodePoly domain ∣ (G - P) :=
    prod_dvd_of_eval_eq_zero univ domain domain.injective.injOn (G - P)
      fun i _ => hvanish i
  have hdeg : (G - P).natDegree ≤ d + 5 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    have h := natDegree_foldPolynomials_le c (rowPoly domain f)
      (fun k => natDegree_rowPoly_le domain d hn f k)
    omega
  have hlam := lam_eq_zero_of_dvd_node domain d hn hdeg hdvd
  have hlamP : lam domain d P = 0 := lam_eq_zero_of_natDegree_le domain d hPnat
  rw [lam_sub, hlamP, sub_zero] at hlam
  exact hlam
omit [Fintype F] in
theorem codeword_not_exc (hn : Fintype.card ι = d + 4) (f : Fin (2 ^ 2) → ι → F)
    (hα : alphaVec domain d f = 0) (hβ : betaVec domain d f = 0)
    (hγ : gammaVec domain d f = 0) (c : Fin 2 → F × F × F) :
    ¬ ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c f := by
  have hrowdeg : ∀ k, (rowPoly domain f k).natDegree ≤ d := by
    intro k
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases h1 : m = d + 1
    · subst h1
      have := congrFun hα k
      simpa [alphaVec] using this
    · by_cases h2 : m = d + 2
      · subst h2
        have := congrFun hβ k
        simpa [betaVec] using this
      · by_cases h3 : m = d + 3
        · subst h3
          have := congrFun hγ k
          simpa [gammaVec] using this
        · exact coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (natDegree_rowPoly_le domain d hn f k) (by omega))
  rintro ⟨P, hPdeg, S, hS, hScard, hno⟩
  have hSuniv : S = univ := eq_univ_of_card_ge d hn S hScard
  apply hno
  set G := ReedSolomon.foldPolynomials 2 c (rowPoly domain f) with hG
  have hPG : P = G := by
    have hzero : P - G = 0 := by
      refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (univ.map domain) ?_ ?_
      · have hGdeg : G.degree ≤ ↑(d + 2) := by
          refine degree_le_of_natDegree_le ?_
          have h := natDegree_foldPolynomials_le c (rowPoly domain f) hrowdeg
          omega
        have hle : (P - G).degree ≤ ↑(d + 2) :=
          (degree_sub_le _ _).trans (max_le hPdeg hGdeg)
        refine lt_of_le_of_lt hle ?_
        rw [card_map, card_univ, hn]
        exact_mod_cast (by omega : d + 2 < d + 4)
      · intro y hy
        obtain ⟨i, -, rfl⟩ := mem_map.mp hy
        rw [eval_sub, hG, fold_rowPoly_eval, ← hS i (by rw [hSuniv]; exact mem_univ i),
          sub_self]
    exact sub_eq_zero.mp hzero
  refine ⟨rowPoly domain f, fun k => degree_le_of_natDegree_le (hrowdeg k), hPG.symm, ?_⟩
  have hempty : (S.filter fun i => ∃ k, (rowPoly domain f k).eval (domain i) ≠ f k i) = ∅ :=
    filter_false_of_mem fun i _ ⟨k, hk⟩ => hk (eval_rowPoly domain f k i)
  rw [hempty, card_empty]
  omega
theorem beta_algebra (q : ℕ) (hq : 1 ≤ q) :
    q ^ 2 * (q - 1) ^ 4 ≤ (q - 1) ^ 2 * (q ^ 2 - 1) * (q * (q - 1)) := by
  have h1 : (1 : ℕ) ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have hcast : ((q ^ 2 * (q - 1) ^ 4 : ℕ) : ℤ) ≤
      (((q - 1) ^ 2 * (q ^ 2 - 1) * (q * (q - 1)) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hq, Nat.cast_sub h1]
    have hdiff : (0 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 1) ^ 4 := by positivity
    nlinarith [hdiff]
  exact_mod_cast hcast
attribute [local instance] Classical.propDecidable in
theorem card_exc_add_le (hn : Fintype.card ι = d + 4) (f : Fin (2 ^ 2) → ι → F) :
    #{c : Fin 2 → F × F × F | ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c f} +
      Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 ≤ Fintype.card F ^ 6 := by
  classical
  set α := alphaVec domain d f with hαdef
  set β := betaVec domain d f with hβdef
  set γ := gammaVec domain d f with hγdef
  set e1 := -(nodePoly domain).coeff (d + 3) with he1def
  set e2 := -(nodePoly domain).coeff (d + 2) + (nodePoly domain).coeff (d + 3) ^ 2 with he2def
  by_cases hcode : α = 0 ∧ β = 0 ∧ γ = 0
  · obtain ⟨hα, hβ, hγ⟩ := hcode
    have hempty : (univ.filter fun c : Fin 2 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c f) = ∅ :=
      filter_false_of_mem fun c _ => codeword_not_exc domain d hn f hα hβ hγ c
    rw [hempty, card_empty, zero_add]
    calc Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4
        ≤ Fintype.card F ^ 2 * Fintype.card F ^ 4 :=
          Nat.mul_le_mul_left _ (pow_le_pow_left' (Nat.sub_le _ _) 4)
      _ = Fintype.card F ^ 6 := by ring
  · have hgood_sum : Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 ≤
        ∑ θ : F × F, ∑ b : F × F,
          #(univ.filter fun a : F × F => lamVal θ b a α β γ e1 e2 ≠ 0) := by
      by_cases hγ : γ ≠ 0
      · calc Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4
            = (Fintype.card F - 1) ^ 2 * Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 2 := by ring
          _ ≤ #(univ.filter fun θ : F × F => rr θ γ ≠ 0) * #(univ : Finset (F × F)) *
                (Fintype.card F - 1) ^ 2 := by
              rw [card_univ, Fintype.card_prod]
              exact Nat.mul_le_mul (Nat.mul_le_mul (rr_good_ge hγ) (pow_two _).le) le_rfl
          _ = #(univ.filter fun θ : F × F => rr θ γ ≠ 0) *
                (#(univ : Finset (F × F)) * (Fintype.card F - 1) ^ 2) := by ring
          _ ≤ ∑ θ : F × F, ∑ b : F × F,
                #(univ.filter fun a : F × F => lamVal θ b a α β γ e1 e2 ≠ 0) := by
              refine sum_ge_of_subset _ _ _ fun θ hθ => ?_
              refine sum_ge_of_subset univ _ _ fun b _ => ?_
              have hrr : rr θ γ ≠ 0 := (mem_filter.mp hθ).2
              have h := card_Q_good_ge (k := lamK θ b α β γ e1 e2) (m := lamM θ b β γ e1)
                (n := lamN θ b β γ e1) (r := rr θ γ)
                (fun hcon => hrr hcon.2.2.2)
              have hfilter : (univ.filter fun a : F × F => lamVal θ b a α β γ e1 e2 ≠ 0) =
                  univ.filter fun P : F × F => lamK θ b α β γ e1 e2 + lamM θ b β γ e1 * P.1 +
                    lamN θ b β γ e1 * P.2 + rr θ γ * P.1 * P.2 ≠ 0 :=
                filter_congr fun a _ => Iff.rfl
              rw [hfilter]
              exact h
      · push Not at hγ
        by_cases hβ : β ≠ 0
        · have hSb : #(univ.erase (0, 0) : Finset (F × F)) = Fintype.card F ^ 2 - 1 := by
            rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod]
            ring_nf
          calc Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4
              ≤ (Fintype.card F - 1) ^ 2 * (Fintype.card F ^ 2 - 1) *
                  (Fintype.card F * (Fintype.card F - 1)) :=
                beta_algebra _ Fintype.card_pos
            _ ≤ #(univ.filter fun θ : F × F => rr θ β ≠ 0) *
                  #(univ.erase (0, 0) : Finset (F × F)) *
                  (Fintype.card F * (Fintype.card F - 1)) := by
                rw [hSb]
                exact Nat.mul_le_mul (Nat.mul_le_mul (rr_good_ge hβ) le_rfl) le_rfl
            _ = #(univ.filter fun θ : F × F => rr θ β ≠ 0) *
                  (#(univ.erase (0, 0) : Finset (F × F)) *
                    (Fintype.card F * (Fintype.card F - 1))) := by ring
            _ ≤ ∑ θ : F × F, ∑ b : F × F,
                  #(univ.filter fun a : F × F => lamVal θ b a α β γ e1 e2 ≠ 0) := by
                refine sum_ge_of_subset _ _ _ fun θ hθ => ?_
                refine sum_ge_of_subset (univ.erase (0, 0)) _ _ fun b hb => ?_
                have hrr : rr θ β ≠ 0 := (mem_filter.mp hθ).2
                have hbne : b ≠ (0, 0) := (mem_erase.mp hb).1
                have hlamEq : ∀ a : F × F, lamVal θ b a α β γ e1 e2 =
                    lamK θ b α β γ e1 e2 + (b.2 * rr θ β) * a.1 + (b.1 * rr θ β) * a.2 := by
                  intro a
                  simp [lamVal, lamM, lamN, hγ, rr]
                have hfilter : (univ.filter fun a : F × F => lamVal θ b a α β γ e1 e2 ≠ 0) =
                    univ.filter fun a : F × F =>
                      lamK θ b α β γ e1 e2 + (b.2 * rr θ β) * a.1 + (b.1 * rr θ β) * a.2 ≠ 0 :=
                  filter_congr fun a _ => by rw [hlamEq a]
                rw [hfilter, card_affine_good]
                intro ⟨hm, hn'⟩
                apply hbne
                have hb2 : b.2 = 0 := (mul_eq_zero.mp hm).resolve_right hrr
                have hb1 : b.1 = 0 := (mul_eq_zero.mp hn').resolve_right hrr
                exact Prod.ext hb1 hb2
        · push Not at hβ
          have hα : α ≠ 0 := fun hα => hcode ⟨hα, hβ, hγ⟩
          calc Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4
              = (Fintype.card F - 1) ^ 2 * (Fintype.card F - 1) ^ 2 * Fintype.card F ^ 2 := by
                ring
            _ ≤ #(univ.filter fun θ : F × F => rr θ α ≠ 0) *
                  #(univ.filter fun b : F × F => b.1 ≠ 0 ∧ b.2 ≠ 0) * Fintype.card F ^ 2 := by
                rw [card_ne_pair]
                exact Nat.mul_le_mul (Nat.mul_le_mul (rr_good_ge hα) le_rfl) le_rfl
            _ = #(univ.filter fun θ : F × F => rr θ α ≠ 0) *
                  (#(univ.filter fun b : F × F => b.1 ≠ 0 ∧ b.2 ≠ 0) * Fintype.card F ^ 2) := by
                ring
            _ ≤ ∑ θ : F × F, ∑ b : F × F,
                  #(univ.filter fun a : F × F => lamVal θ b a α β γ e1 e2 ≠ 0) := by
                refine sum_ge_of_subset _ _ _ fun θ hθ => ?_
                refine sum_ge_of_subset _ _ _ fun b hb => ?_
                have hrr : rr θ α ≠ 0 := (mem_filter.mp hθ).2
                obtain ⟨hb1, hb2⟩ := (mem_filter.mp hb).2
                have hlamEq : ∀ a : F × F, lamVal θ b a α β γ e1 e2 = b.1 * b.2 * rr θ α := by
                  intro a
                  simp [lamVal, lamK, lamM, lamN, hβ, hγ, rr]
                have hfilter : (univ.filter fun a : F × F => lamVal θ b a α β γ e1 e2 ≠ 0) =
                    univ :=
                  filter_true_of_mem fun a _ => by
                    rw [hlamEq a]
                    exact mul_ne_zero (mul_ne_zero hb1 hb2) hrr
                rw [hfilter, card_univ, Fintype.card_prod, ← pow_two]
    have hgood : Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 ≤
        #(univ.filter fun c : Fin 2 → F × F × F =>
          lamVal (chEquiv c).1 (chEquiv c).2.1 (chEquiv c).2.2 α β γ e1 e2 ≠ 0) := by
      exact le_trans hgood_sum (le_of_eq (card_ch_filter _).symm)
    have hexc_le : #{c : Fin 2 → F × F × F |
          ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c f} ≤
        #(univ.filter fun c : Fin 2 → F × F × F =>
          lamVal (chEquiv c).1 (chEquiv c).2.1 (chEquiv c).2.2 α β γ e1 e2 = 0) := by
      refine card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, ?_⟩
      have h := exc_lam_eq_zero domain d hn f c (mem_filter.mp hc).2
      rw [lam_fold domain d hn c f] at h
      exact h
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 → F × F × F)))
      (p := fun c => lamVal (chEquiv c).1 (chEquiv c).2.1 (chEquiv c).2.2 α β γ e1 e2 = 0)
    rw [card_univ, card_challenges] at htot
    have htot' : #(univ.filter fun c : Fin 2 → F × F × F =>
          lamVal (chEquiv c).1 (chEquiv c).2.1 (chEquiv c).2.2 α β γ e1 e2 = 0) +
        #(univ.filter fun c : Fin 2 → F × F × F =>
          lamVal (chEquiv c).1 (chEquiv c).2.1 (chEquiv c).2.2 α β γ e1 e2 ≠ 0) =
        Fintype.card F ^ 6 := htot
    omega
def famStar : Fin (2 ^ 2) → ι → F := fun k i => ![0, 0, 0, 1] k * (domain i) ^ (d + 1)
omit [Fintype F] [DecidableEq F] in
theorem rowPoly_famStar (hn : Fintype.card ι = d + 4) (k : Fin (2 ^ 2)) :
    rowPoly domain (famStar domain d) k = C (![0, 0, 0, 1] k) * X ^ (d + 1) := by
  unfold rowPoly
  symm
  refine Lagrange.eq_interpolate_of_eval_eq (famStar domain d k) domain.injective.injOn ?_ ?_
  · refine lt_of_le_of_lt (degree_le_of_natDegree_le (natDegree_C_mul_X_pow_le _ _)) ?_
    rw [card_univ, hn]
    exact_mod_cast (by omega : d + 1 < d + 4)
  · intro i _
    simp [famStar]
omit [Fintype F] [DecidableEq F] in
theorem alpha_famStar (hn : Fintype.card ι = d + 4) :
    alphaVec domain d (famStar domain d) = ![0, 0, 0, 1] := by
  funext k
  simp [alphaVec, rowPoly_famStar domain d hn k]
omit [Fintype F] [DecidableEq F] in
theorem beta_famStar (hn : Fintype.card ι = d + 4) :
    betaVec domain d (famStar domain d) = 0 := by
  funext k
  simp [betaVec, rowPoly_famStar domain d hn k, coeff_C_mul, coeff_X_pow]
omit [Fintype F] [DecidableEq F] in
theorem gamma_famStar (hn : Fintype.card ι = d + 4) :
    gammaVec domain d (famStar domain d) = 0 := by
  funext k
  simp [gammaVec, rowPoly_famStar domain d hn k, coeff_C_mul, coeff_X_pow]
omit [Fintype F] in
theorem exc_famStar_iff (hn : Fintype.card ι = d + 4) (c : Fin 2 → F × F × F) :
    ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c (famStar domain d) ↔
      (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 = 0 := by
  constructor
  · intro hexc
    by_contra hne
    have h := exc_lam_eq_zero domain d hn (famStar domain d) c hexc
    rw [lam_fold domain d hn c (famStar domain d), alpha_famStar domain d hn,
      beta_famStar domain d hn, gamma_famStar domain d hn] at h
    have heq : lamVal ((c 0).1, (c 1).1) ((c 0).2.2, (c 1).2.2) ((c 0).2.1, (c 1).2.1)
        ![0, 0, 0, 1] 0 0 (-(nodePoly domain).coeff (d + 3))
        (-(nodePoly domain).coeff (d + 2) + (nodePoly domain).coeff (d + 3) ^ 2) =
        (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 := by
      simp [lamVal, lamK, lamM, lamN, rr]
      ring
    rw [heq] at h
    exact hne h
  · intro hzero
    set θ1 := (c 0).1 with hθ1
    set θ2 := (c 1).1 with hθ2
    set a1 := (c 0).2.1 with ha1
    set a2 := (c 1).2.1 with ha2
    set b1 := (c 0).2.2 with hb1
    set b2 := (c 1).2.2 with hb2
    set P : F[X] := C (1 + θ1 * a1 + θ2 * a2 + θ1 * θ2 * a1 * a2) * X ^ (d + 1) +
      C (θ1 * b1 + θ2 * b2 + θ1 * θ2 * (a1 * b2 + a2 * b1)) * X ^ (d + 2) with hPdef
    have hPdeg : P.degree ≤ ↑(d + 2) := by
      refine degree_le_of_natDegree_le ?_
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · exact natDegree_C_mul_X_pow_le _ _
    have hAgree : ∀ i, P.eval (domain i) =
        ReedSolomon.foldWords domain 2 c (famStar domain d) i := by
      intro i
      rw [foldWords_two]
      simp only [hPdef, eval_add, eval_mul, eval_C, eval_pow, eval_X, famStar, gv]
      simp
      linear_combination -(domain i) ^ (d + 3) * hzero
    refine ⟨P, hPdeg, univ, fun i _ => hAgree i, by rw [card_univ, hn], ?_⟩
    rintro ⟨W, hWdeg, -, hloss⟩
    have hKcard : d + 2 ≤ #(univ.filter fun i => ∀ k, (W k).eval (domain i) =
        famStar domain d k i) := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset ι))
        (p := fun i => ∃ k, (W k).eval (domain i) ≠ famStar domain d k i)
      rw [card_univ, hn] at htot
      have hfilter : (univ.filter fun i => ¬ ∃ k, (W k).eval (domain i) ≠
            famStar domain d k i) =
          univ.filter fun i => ∀ k, (W k).eval (domain i) = famStar domain d k i :=
        filter_congr fun i _ => by push Not; exact Iff.rfl
      rw [hfilter] at htot
      omega
    set K := univ.filter fun i => ∀ k, (W k).eval (domain i) = famStar domain d k i with hKdef
    have hW3 : X ^ (d + 1) - W 3 = 0 := by
      refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (K.map domain) ?_ ?_
      · have hle : (X ^ (d + 1) - W 3).degree ≤ ↑(d + 1) := by
          refine (degree_sub_le _ _).trans (max_le ?_ ?_)
          · rw [degree_X_pow]
          · exact hWdeg 3 |>.trans (by exact_mod_cast (by omega : d ≤ d + 1))
        refine lt_of_le_of_lt hle ?_
        rw [card_map]
        exact_mod_cast (by omega : d + 1 < #K)
      · intro y hy
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
        have hiK : ∀ k, (W k).eval (domain i) = famStar domain d k i :=
          (mem_filter.mp hi).2
        rw [eval_sub, eval_pow, eval_X, hiK 3]
        simp [famStar]
    have hEq : X ^ (d + 1) = W 3 := sub_eq_zero.mp hW3
    have hdeg3 := hWdeg 3
    rw [← hEq, degree_X_pow] at hdeg3
    have : d + 1 ≤ d := by exact_mod_cast hdeg3
    omega
attribute [local instance] Classical.propDecidable in
theorem card_exc_famStar_add (hn : Fintype.card ι = d + 4) :
    #{c : Fin 2 → F × F × F |
        ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c (famStar domain d)} +
      Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 = Fintype.card F ^ 6 := by
  classical
  have hgood : #(univ.filter fun c : Fin 2 → F × F × F =>
        (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 ≠ 0) =
      Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 := by
    have h1 : #(univ.filter fun c : Fin 2 → F × F × F =>
          (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 ≠ 0) =
        ∑ θ : F × F, ∑ b : F × F,
          #(univ.filter fun a : F × F => θ.1 * θ.2 * b.1 * b.2 ≠ 0) :=
      card_ch_filter (fun θ b _a => θ.1 * θ.2 * b.1 * b.2)
    rw [h1]
    have hacount : ∀ θ b : F × F,
        #(univ.filter fun a : F × F => θ.1 * θ.2 * b.1 * b.2 ≠ 0) =
          if (θ.1 ≠ 0 ∧ θ.2 ≠ 0) ∧ (b.1 ≠ 0 ∧ b.2 ≠ 0) then Fintype.card F ^ 2 else 0 := by
      intro θ b
      by_cases hcond : (θ.1 ≠ 0 ∧ θ.2 ≠ 0) ∧ (b.1 ≠ 0 ∧ b.2 ≠ 0)
      · rw [ite_eq_left hcond]
        have hfilter : (univ.filter fun a : F × F => θ.1 * θ.2 * b.1 * b.2 ≠ 0) = univ :=
          filter_true_of_mem fun a _ =>
            mul_ne_zero (mul_ne_zero (mul_ne_zero hcond.1.1 hcond.1.2) hcond.2.1) hcond.2.2
        rw [hfilter, card_univ, Fintype.card_prod]
        ring
      · rw [ite_eq_right hcond]
        have hfilter : (univ.filter fun a : F × F => θ.1 * θ.2 * b.1 * b.2 ≠ 0) = ∅ := by
          refine filter_false_of_mem fun a _ hne => hcond ?_
          constructor <;> constructor <;>
            intro hzero <;> apply hne <;> rw [hzero] <;> simp
        rw [hfilter, card_empty]
    rw [sum_congr rfl fun θ _ => sum_congr rfl fun b _ => hacount θ b]
    have hinner : ∀ θ : F × F,
        (∑ b : F × F, if (θ.1 ≠ 0 ∧ θ.2 ≠ 0) ∧ (b.1 ≠ 0 ∧ b.2 ≠ 0)
          then Fintype.card F ^ 2 else 0) =
          if θ.1 ≠ 0 ∧ θ.2 ≠ 0 then (Fintype.card F - 1) ^ 2 * Fintype.card F ^ 2 else 0 := by
      intro θ
      by_cases hθ : θ.1 ≠ 0 ∧ θ.2 ≠ 0
      · rw [ite_eq_left hθ]
        have : (∑ b : F × F, if (θ.1 ≠ 0 ∧ θ.2 ≠ 0) ∧ (b.1 ≠ 0 ∧ b.2 ≠ 0)
              then Fintype.card F ^ 2 else 0) =
            ∑ b : F × F, if b.1 ≠ 0 ∧ b.2 ≠ 0 then Fintype.card F ^ 2 else 0 :=
          sum_congr rfl fun b _ => by by_cases hb : b.1 ≠ 0 ∧ b.2 ≠ 0 <;> simp [hθ, hb]
        rw [this, ← sum_filter, sum_const, smul_eq_mul, card_ne_pair]
      · rw [ite_eq_right hθ]
        exact sum_eq_zero fun b _ => ite_eq_right fun hcon => hθ hcon.1
    rw [sum_congr rfl fun θ _ => hinner θ]
    have houter : (∑ θ : F × F, if θ.1 ≠ 0 ∧ θ.2 ≠ 0
          then (Fintype.card F - 1) ^ 2 * Fintype.card F ^ 2 else 0) =
        (Fintype.card F - 1) ^ 2 * ((Fintype.card F - 1) ^ 2 * Fintype.card F ^ 2) := by
      rw [← sum_filter, sum_const, smul_eq_mul, card_ne_pair]
    rw [houter]
    ring
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 → F × F × F)))
    (p := fun c => (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 = 0)
  rw [card_univ, card_challenges] at htot
  have hexcfilter : (univ.filter fun c : Fin 2 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c (famStar domain d)) =
      univ.filter fun c : Fin 2 → F × F × F => (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 = 0 :=
    filter_congr fun c _ => exc_famStar_iff domain d hn c
  rw [hexcfilter]
  have htot' : #(univ.filter fun c : Fin 2 → F × F × F =>
        (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 = 0) +
      #(univ.filter fun c : Fin 2 → F × F × F =>
        (c 0).1 * (c 1).1 * (c 0).2.2 * (c 1).2.2 ≠ 0) = Fintype.card F ^ 6 := htot
  omega
end Diag
theorem result : ∀ (d : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι : Type)
    [Fintype ι] (domain : ι ↪ F), Fintype.card ι = d + 4 →
    ReedSolomon.foldingMcaError domain 2 d (d + 2) =
      ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ 4 / (Fintype.card F : ℝ) ^ 4) := by
  intro d F _ _ _ ι _ domain hn
  classical
  have hq4 : 4 ≤ Fintype.card F := by
    have hle : Fintype.card ι ≤ Fintype.card F :=
      Fintype.card_le_of_injective domain domain.injective
    omega
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card F)
  have heq : (1 - ((Fintype.card F : ℝ) - 1) ^ 4 / (Fintype.card F : ℝ) ^ 4) *
        (Fintype.card F : ℝ) ^ 6 =
      (Fintype.card F : ℝ) ^ 6 - (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 := by
    field_simp
  have hcastM : ((Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 := by
    push_cast [Nat.cast_sub hq1]
    ring
  refine le_antisymm ?_ ?_
  · unfold ReedSolomon.foldingMcaError
    refine iSup_le fun f => ENNReal.ofReal_le_ofReal ?_
    have hcount := card_exc_add_le domain d hn f
    have hcountR : (#{c : Fin 2 → F × F × F |
          ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c f} : ℝ) +
        (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 ≤
        (Fintype.card F : ℝ) ^ 6 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast [hcastM] at h
      convert h using 2
    rw [show 3 * 2 = 6 from rfl, div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ 6),
      heq]
    linarith
  · refine le_trans ?_ (ReedSolomon.le_foldingMcaError domain 2 d (d + 2) (famStar domain d))
    refine ENNReal.ofReal_le_ofReal ?_
    have hcount := card_exc_famStar_add domain d hn
    have hcountR : (#{c : Fin 2 → F × F × F |
          ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c (famStar domain d)} : ℝ) +
        (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 =
        (Fintype.card F : ℝ) ^ 6 := by
      have h : ((#{c : Fin 2 → F × F × F |
            ReedSolomon.IsFoldingExceptional domain d (d + 2) 2 c (famStar domain d)} +
          Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 : ℕ) : ℝ) =
          ((Fintype.card F ^ 6 : ℕ) : ℝ) := by exact_mod_cast hcount
      push_cast [hcastM] at h
      convert h using 2
    rw [show 3 * 2 = 6 from rfl, le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ 6),
      heq]
    linarith
end FoldDiag
