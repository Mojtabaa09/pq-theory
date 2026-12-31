import ArkLib.Data.CodingTheory.Basic.ParityCheck
import ArkLib.Data.CodingTheory.ListDecodability
import ArkLib.Data.CodingTheory.InterleavedCode
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.Complex -- CHECKPOINT: see README (import gate)

namespace InterPc2Exact
open Finset Polynomial
variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  {t e : ℕ} {H : Fin 2 → Module.Dual F (ι → F)}
private abbrev Mat (F : Type) (t : ℕ) := Fin 2 → Fin t → F
private abbrev qC (F : Type) [Fintype F] : ℂ := Fintype.card F
private abbrev Qc (F : Type) [Fintype F] (t : ℕ) : ℂ := (Fintype.card F : ℂ) ^ t
private def det (a b : Fin 2 → F) : F := a 0 * b 1 - a 1 * b 0
private def perp (a : Fin 2 → F) : Fin 2 → F := ![-a 1, a 0]
private def col (H : Fin 2 → Module.Dual F (ι → F)) (i : ι) : Fin 2 → F :=
  ![H 0 (Pi.single i 1), H 1 (Pi.single i 1)]
private def syn (H : Fin 2 → Module.Dual F (ι → F)) (D : ι → Fin t → F) : Mat F t :=
  fun r k => H r (fun i => D i k)
private def wt (D : ι → Fin t → F) : ℕ := (univ.filter fun i => D i ≠ 0).card
private def Ncnt (H : Fin 2 → Module.Dual F (ι → F)) (e : ℕ) (S : Mat F t) : ℕ :=
  (univ.filter fun D => wt D ≤ e ∧ syn H D = S).card
private def dot {κ : Type} [Fintype κ] (x y : κ → F) : F := ∑ k, x k * y k
private def dotMat (U S : Mat F t) : F := ∑ r, dot (U r) (S r)
private def orth (a : Fin 2 → F) (U : Mat F t) : Prop :=
  ∀ k, a 0 * U 0 k + a 1 * U 1 k = 0
private def gOf (H : Fin 2 → Module.Dual F (ι → F)) (u : Fin 2 → F) : ℕ :=
  (univ.filter fun i => det (col H i) u = 0).card
private def zOf (H : Fin 2 → Module.Dual F (ι → F)) : ℕ :=
  (univ.filter fun i => col H i = 0).card
private def gU (H : Fin 2 → Module.Dual F (ι → F)) (U : Mat F t) : ℕ :=
  (univ.filter fun i => orth (col H i) U).card
private def gSt (H : Fin 2 → Module.Dual F (ι → F)) (u : Fin 2 → F) : ℕ :=
  (univ.filter fun i => H 0 (Pi.single i 1) * u 1 = H 1 (Pi.single i 1) * u 0).card
private def zSt (H : Fin 2 → Module.Dual F (ι → F)) : ℕ :=
  (univ.filter fun i => H 0 (Pi.single i 1) = 0 ∧ H 1 (Pi.single i 1) = 0).card
private def Pg (Q : ℤ) (n e g : ℕ) : ℤ := ∑ a ∈ range (e + 1), ∑ b ∈ range (a + 1),
  (g.choose b : ℤ) * (Q - 1) ^ b * ((n - g).choose (a - b) : ℤ) * (-1 : ℤ) ^ (a - b)
private def PgC (F ι : Type) [Fintype F] [Fintype ι] (t e g : ℕ) : ℂ :=
  (Pg ((Fintype.card F : ℤ) ^ t) (Fintype.card ι) e g : ℂ)
private def Aprime (t e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℂ :=
  ∑ a ∈ univ.filter (· ≠ 0), PgC F ι t e (gOf H a)
private def Adef (Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℤ :=
  ∑ u ∈ univ.filter (· ≠ 0), Pg Q n e (gSt H u)
private def M0def (q Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℤ :=
  (q - 1) * Pg Q n e n + (Q - 1) * Adef Q n e H + (q - 1) * (Q - 1) * (Q - q) * Pg Q n e (zSt H)
private def M1def (q Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) (u : Fin 2 → F) : ℤ :=
  (q - 1) * Pg Q n e n - Adef Q n e H + (q - 1) * Q * Pg Q n e (gSt H u)
    + (q - 1) * (q - Q) * Pg Q n e (zSt H)
private def M2def (q Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℤ :=
  (q - 1) * Pg Q n e n - Adef Q n e H + (q - 1) * q * Pg Q n e (zSt H)
private def Ddef (q Q : ℤ) : ℤ := (q - 1) * Q ^ 2
private def outer (a : Fin 2 → F) (w : Fin t → F) : Mat F t := fun r k => a r * w k
private def wOf (a : Fin 2 → F) (U : Mat F t) : Fin t → F :=
  fun k => if a 0 ≠ 0 then U 1 k / a 0 else -U 0 k / a 1
private def PhiVal (t : ℕ) (a : Fin 2 → F) (S : Mat F t) : ℂ :=
  if ∀ k, det a (fun r => S r k) = 0 then Qc F t - 1 else -1

private lemma col_apply (r : Fin 2) (i : ι) : col H i r = H r (Pi.single i 1) := by
  fin_cases r <;> simp [col]
private lemma gSt_eq (u : Fin 2 → F) : gSt H u = gOf H u := by
  unfold gSt gOf; congr 1; ext i; simp [det, col, sub_eq_zero]
private lemma zSt_eq : zSt H = zOf H := by
  unfold zSt zOf; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1⟩; funext r; fin_cases r <;> simp [col, h0, h1]
  · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [col] at h0 h1; exact ⟨h0, h1⟩
private lemma syn_eq_sum (D : ι → Fin t → F) (r : Fin 2) (k : Fin t) :
    syn H D r k = ∑ i, D i k * col H i r := by
  have hD : (fun i => D i k) = ∑ i, D i k • Pi.single i (1 : F) := by
    rw [← Fintype.sum_pi_single (fun i => D i k)]
    apply sum_congr rfl; intro i _; ext j
    by_cases h : j = i <;> simp [Pi.single_apply, h, mul_comm]
  simp only [syn, hD, map_sum, map_smul, smul_eq_mul, ← col_apply, mul_comm]
private lemma dotMat_syn (U : Mat F t) (D : ι → Fin t → F) :
    dotMat U (syn H D) = ∑ i, dot (fun k => col H i 0 * U 0 k + col H i 1 * U 1 k) (D i) := by
  calc dotMat U (syn H D) = ∑ r, ∑ k, ∑ i, U r k * (D i k * col H i r) := by
        simp [dotMat, dot, syn_eq_sum, mul_sum]
    _ = ∑ r, ∑ i, ∑ k, U r k * (D i k * col H i r) :=
        sum_congr rfl fun r _ => sum_comm
    _ = ∑ i, ∑ r, ∑ k, U r k * (D i k * col H i r) := sum_comm
    _ = ∑ i, ∑ k, ∑ r, U r k * (D i k * col H i r) :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, dot (fun k => col H i 0 * U 0 k + col H i 1 * U 1 k) (D i) := by
        apply sum_congr rfl; intro i _; unfold dot
        apply sum_congr rfl; intro k _; rw [Fin.sum_univ_two]; ring
private lemma dotMat_sub (U S T : Mat F t) :
    dotMat U (S - T) = dotMat U S - dotMat U T := by
  simp [dotMat, dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
private lemma wt_eq_sum (D : ι → Fin t → F) :
    wt D = ∑ i, if D i = 0 then 0 else 1 := by
  unfold wt; rw [card_filter]
  apply sum_congr rfl; intro i _; by_cases h : D i = 0 <;> simp [h]
private lemma gU_zero : gU H (0 : Mat F t) = Fintype.card ι := by simp [gU, orth]
private lemma orth_zero_right (x : Fin 2 → F) : orth x (0 : Mat F t) := by
  intro k; simp
private lemma exists_coord_ne {a : Fin 2 → F} (ha : a ≠ 0) : ∃ r, a r ≠ 0 := by
  by_contra hc; apply ha; funext r; by_contra hr; exact hc ⟨r, hr⟩

private lemma det_self (a : Fin 2 → F) : det a a = 0 := by unfold det; ring
private lemma det_neg_comm (x y : Fin 2 → F) : det x y = -det y x := by
  unfold det; ring
private lemma exists_smul {x a : Fin 2 → F} (ha : a ≠ 0) (h : det x a = 0) :
    ∃ λ : F, x = λ • a := by
  by_cases h0 : a 0 ≠ 0
  · refine ⟨x 0 / a 0, ?_⟩; funext r; fin_cases r
    · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
    · simp only [det] at h; simp [Pi.smul_apply, smul_eq_mul]
      field_simp; linear_combination -h
  · have h1 : a 1 ≠ 0 := by
      intro hh; apply ha; funext r; fin_cases r <;> simp_all
    refine ⟨x 1 / a 1, ?_⟩; funext r; fin_cases r
    · simp only [det] at h; simp [Pi.smul_apply, smul_eq_mul]
      field_simp; linear_combination h
    · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1]
private lemma det_eq_zero_of_orth {x y : Fin 2 → F} {U : Mat F t} (hU : U ≠ 0)
    (hx : orth x U) (hy : orth y U) : det x y = 0 := by
  obtain ⟨r, k, hrk⟩ : ∃ r k, U r k ≠ 0 := by
    by_contra hc; apply hU; funext r k
    by_contra hr; exact hc ⟨r, k, hr⟩
  have e0 : det x y * U 0 k = 0 := by
    unfold det; linear_combination (y 1) * (hx k) - (x 1) * (hy k)
  have e1 : det x y * U 1 k = 0 := by
    unfold det; linear_combination (x 0) * (hy k) - (y 0) * (hx k)
  fin_cases r
  · exact (mul_eq_zero.mp e0).resolve_right (by simpa using hrk)
  · exact (mul_eq_zero.mp e1).resolve_right (by simpa using hrk)
private lemma det_trans {x a b : Fin 2 → F} (ha : a ≠ 0)
    (h1 : det x a = 0) (h2 : det b a = 0) : det x b = 0 := by
  obtain ⟨λ, rfl⟩ := exists_smul ha h1
  obtain ⟨μ, rfl⟩ := exists_smul ha h2
  simp [det, Pi.smul_apply, smul_eq_mul]; ring
private lemma orth_smul {a : Fin 2 → F} {U : Mat F t} (λ : F) (h : orth a U) :
    orth (λ • a) U := by
  intro k; simp [Pi.smul_apply, smul_eq_mul]
  linear_combination λ * (h k)
private lemma card_parallel {a₀ : Fin 2 → F} (ha₀ : a₀ ≠ 0) :
    (univ.filter fun a => a ≠ 0 ∧ det a a₀ = 0).card = Fintype.card F - 1 := by
  have hset : univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0)
      = (univ.erase 0).image (fun λ : F => λ • a₀) := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, ne_eq]
    constructor
    · rintro ⟨ha, hd⟩; obtain ⟨λ, rfl⟩ := exists_smul ha₀ hd
      refine ⟨λ, ⟨?_, mem_univ λ⟩, rfl⟩
      intro hλ; apply ha; simp [hλ]
    · rintro ⟨λ, ⟨hλ, -⟩, rfl⟩
      refine ⟨fun h => ha₀ ((smul_eq_zero.mp h).resolve_left hλ), ?_⟩
      simp [det, Pi.smul_apply, smul_eq_mul]; ring
  rw [hset, card_image_of_injective]
  · simp [card_erase_of_mem (mem_univ (0 : F))]
  · intro λ μ h; obtain ⟨r, hr⟩ := exists_coord_ne ha₀
    have hr' := congrFun h r
    simp [Pi.smul_apply, smul_eq_mul] at hr'
    exact mul_right_cancel₀ hr hr'
private lemma gOf_inv {a a₀ : Fin 2 → F} (ha : a ≠ 0) (ha₀ : a₀ ≠ 0)
    (hd : det a a₀ = 0) : gOf H a = gOf H a₀ := by
  unfold gOf; congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact det_trans ha h (by rw [det_neg_comm, hd, neg_zero])
  · intro h; exact det_trans ha₀ h hd
private lemma card_ne_zero_C :
    ((univ.filter (· ≠ (0 : Fin 2 → F))).card : ℂ) = qC F ^ 2 - 1 := by
  have h1 : (univ.filter (· ≠ (0 : Fin 2 → F))) = univ.erase 0 := by
    ext a; simp [and_comm]
  have h2 : Fintype.card (Fin 2 → F) = Fintype.card F ^ 2 := by
    simp [Fintype.card_fun]
  rw [h1, card_erase_of_mem (mem_univ 0), card_univ, h2]
  have hq : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos
  rw [Nat.cast_sub hq]; push_cast; ring

private lemma exists_primitive : ∃ χ : AddChar F ℂ, χ.IsPrimitive :=
  ⟨AddChar.FiniteField.primitiveChar_to_Complex F,
   AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F⟩
private lemma chi_sum (χ : AddChar F ℂ) {κ : Type} [Fintype κ] (f : κ → F) :
    χ (∑ k, f k) = ∏ k, χ (f k) := by
  have key : ∀ s : Finset κ, χ (∑ k ∈ s, f k) = ∏ k ∈ s, χ (f k) := by
    intro s; induction s using Finset.induction with
    | empty => simp [AddChar.map_zero_eq_one]
    | insert a s has ih =>
        rw [sum_insert has, prod_insert has, AddChar.map_add_eq_mul, ih]
  exact key univ
private lemma sum_chi_eq_zero (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) :
    ∑ v : F, χ v = 0 := by
  have hne : χ ≠ 1 := by
    have h1 := hχ 1 one_ne_zero
    intro h; apply h1; ext x; simp [AddChar.mulShift_apply, h]
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := by
    by_contra hc; push_neg at hc; apply hne; ext x; simp [hc x]
  have hshift : χ a * ∑ v : F, χ v = ∑ v : F, χ v := by
    rw [mul_sum]
    have hterm : (∑ v : F, χ a * χ v) = ∑ v : F, χ (a + v) :=
      sum_congr rfl fun v _ => by rw [← AddChar.map_add_eq_mul]
    rw [hterm]
    exact Fintype.sum_equiv (Equiv.addLeft a) (fun v => χ (a + v)) χ
      (fun v => rfl)
  have hzero : (χ a - 1) * ∑ v : F, χ v = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)
private lemma orth_one (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (s : F) :
    (∑ u : F, χ (u * s)) = if s = 0 then qC F else 0 := by
  by_cases hs : s = 0
  · simp [hs, AddChar.map_zero_eq_one]
  · rw [if_neg hs]
    exact (Fintype.sum_equiv (Equiv.mulRight₀ s hs) (fun u => χ (u * s)) χ
      (fun u => rfl)).trans (sum_chi_eq_zero χ hχ)
private lemma orth_sum (χ : AddChar F ℂ) (hχ : χ.IsPrimitive)
    {κ : Type} [Fintype κ] (T : κ → F) :
    (∑ x : κ → F, χ (dot x T))
      = if T = 0 then (qC F) ^ Fintype.card κ else 0 := by
  have hfactor : ∀ x : κ → F, χ (dot x T) = ∏ k, χ (x k * T k) :=
    fun x => chi_sum χ (fun k => x k * T k)
  rw [sum_congr rfl (fun x _ => hfactor x), ← Fintype.prod_sum]
  simp_rw [orth_one χ hχ]
  by_cases hT : T = 0
  · simp [hT]
  · rw [if_neg hT]
    obtain ⟨k, hk⟩ : ∃ k, T k ≠ 0 := by
      by_contra hc; apply hT; funext k; by_contra hr; exact hc ⟨k, hr⟩
    exact prod_eq_zero (mem_univ k) (if_neg hk)
private lemma orth_vec (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (v : Fin t → F) :
    (∑ w : Fin t → F, χ (dot w v)) = if v = 0 then Qc F t else 0 := by
  have h := orth_sum χ hχ v; simpa using h
private lemma orth_vec_neg (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (v : Fin t → F) :
    (∑ w : Fin t → F, χ (-dot w v)) = if v = 0 then Qc F t else 0 := by
  have hneg : ∀ w : Fin t → F, -dot w v = dot w (-v) := by
    intro w; simp [dot, mul_neg, sum_neg_distrib]
  rw [sum_congr rfl (fun w _ => by rw [hneg w]), orth_vec χ hχ]
  simp
private lemma sum_ne_chi (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (v : Fin t → F) :
    (∑ w ∈ univ.erase (0 : Fin t → F), χ (dot w v))
      = if v = 0 then Qc F t - 1 else -1 := by
  have htot := orth_vec χ hχ v
  rw [← add_sum_erase univ (fun w => χ (dot w v)) (mem_univ 0)] at htot
  simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero,
    AddChar.map_zero_eq_one] at htot
  by_cases hv : v = 0 <;> simp [hv] at htot ⊢ <;> linear_combination htot
private lemma orth_mat (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (S : Mat F t) :
    (∑ U : Mat F t, χ (-dotMat U S)) = if S = 0 then Qc F t ^ 2 else 0 := by
  have hfactor : ∀ U : Mat F t,
      χ (-dotMat U S) = ∏ r, χ (-dot (U r) (S r)) := by
    intro U; unfold dotMat
    rw [← sum_neg_distrib]; exact chi_sum χ (fun r => -dot (U r) (S r))
  rw [sum_congr rfl (fun U _ => hfactor U), ← Fintype.prod_sum]
  simp_rw [orth_vec_neg χ hχ]
  by_cases hS : S = 0
  · simp [hS, Fin.prod_univ_two]; ring
  · rw [if_neg hS]
    obtain ⟨r, hr⟩ : ∃ r, S r ≠ 0 := by
      by_contra hc; apply hS; funext r; by_contra hr; exact hc ⟨r, hr⟩
    exact prod_eq_zero (mem_univ r) (if_neg hr)
private lemma orth_mat_pos (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (T : Mat F t) :
    (∑ U : Mat F t, χ (dotMat U T)) = if T = 0 then Qc F t ^ 2 else 0 := by
  have h := orth_mat χ hχ (-T)
  have hneg : ∀ U : Mat F t, -dotMat U (-T) = dotMat U T := by
    intro U; simp [dotMat, dot, Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [sum_congr rfl (fun U _ => by rw [hneg U])] at h
  simpa using h

private lemma coeff_one_add (c : ℤ) (g b : ℕ) :
    ((1 + C c * X) ^ g : ℤ[X]).coeff b = g.choose b * c ^ b := by
  induction g generalizing b with
  | zero => cases b <;> simp
  | succ g ih =>
    cases b with
    | zero => simp [coeff_zero_eq_eval_zero]
    | succ b =>
      rw [pow_succ', add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul,
        coeff_X_mul, ih (b + 1), ih b, Nat.choose_succ_succ]
      push_cast; ring
private lemma Pg_eq_coeff (Q : ℤ) (n e g : ℕ) :
    Pg Q n e g = ∑ a ∈ range (e + 1),
      ((1 + C (Q - 1) * X) ^ g * (1 - X) ^ (n - g) : ℤ[X]).coeff a := by
  have h1 : (1 - X : ℤ[X]) = 1 + C (-1) * X := by simp; ring
  unfold Pg; apply sum_congr rfl; intro a _
  rw [h1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ]
  apply sum_congr rfl; intro b _
  rw [coeff_one_add, coeff_one_add]; ring
private lemma gen_id (φ : ι → (Fin t → F) → ℂ) (hφ : ∀ i, φ i 0 = 1) :
    (∑ D : ι → Fin t → F, C (∏ i, φ i (D i)) * X ^ wt D)
      = ∏ i, (1 + C (∑ d ∈ univ.erase 0, φ i d) * X) := by
  symm
  calc ∏ i, (1 + C (∑ d ∈ univ.erase 0, φ i d) * X)
      = ∏ i, ∑ d, C (φ i d) * X ^ (if d = 0 then 0 else 1) := by
        apply prod_congr rfl; intro i _
        rw [← add_sum_erase univ (fun d => C (φ i d) * X ^ (if d = 0 then 0 else 1))
          (mem_univ 0)]
        have herase : (∑ d ∈ univ.erase (0 : Fin t → F),
              C (φ i d) * X ^ (if d = 0 then 0 else 1))
            = C (∑ d ∈ univ.erase 0, φ i d) * X := by
          rw [← sum_mul, ← map_sum]
          apply sum_congr rfl; intro d hd
          simp [mem_erase.mp hd |>.1]
        rw [herase]; simp [hφ i]
    _ = ∑ D : ι → Fin t → F, ∏ i, C (φ i (D i)) * X ^ (if D i = 0 then 0 else 1) :=
        Fintype.prod_sum _
    _ = ∑ D : ι → Fin t → F, C (∏ i, φ i (D i)) * X ^ wt D := by
        apply sum_congr rfl; intro D _
        rw [prod_mul_distrib, ← map_prod, ← prod_pow_eq_pow_sum, ← wt_eq_sum]
private lemma coeff_sum_extract (φ : ι → (Fin t → F) → ℂ) :
    (∑ a ∈ range (e + 1),
      (∑ D : ι → Fin t → F, C (∏ i, φ i (D i)) * X ^ wt D).coeff a)
      = ∑ D ∈ univ.filter (fun D => wt D ≤ e), ∏ i, φ i (D i) := by
  simp_rw [coeff_sum, coeff_C_mul_X_pow]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl; intro D _
  by_cases h : wt D ≤ e
  · rw [if_pos h, sum_ite_eq']
    simp [Nat.lt_succ_iff.mpr h]
  · rw [if_neg h]; apply sum_eq_zero; intro a ha
    rw [if_neg]; intro heq; apply h; rw [← heq]
    exact Nat.lt_succ.mp (mem_range.mp ha)
private lemma inner_eq_P (χ : AddChar F ℂ) (hχ : χ.IsPrimitive) (U : Mat F t) :
    (∑ D ∈ univ.filter (fun D => wt D ≤ e), χ (dotMat U (syn H D)))
      = PgC F ι t e (gU H U) := by
  set w : ι → Fin t → F :=
    fun i k => col H i 0 * U 0 k + col H i 1 * U 1 k with hw
  set φ : ι → (Fin t → F) → ℂ := fun i d => χ (dot (w i) d) with hφdef
  have hφ0 : ∀ i, φ i 0 = 1 := by
    intro i; simp [hφdef, dot, AddChar.map_zero_eq_one]
  have hphase : ∀ D : ι → Fin t → F,
      χ (dotMat U (syn H D)) = ∏ i, φ i (D i) := by
    intro D; rw [dotMat_syn, chi_sum]; rfl
  have hc : ∀ i, (∑ d ∈ univ.erase 0, φ i d)
      = if orth (col H i) U then Qc F t - 1 else -1 := by
    intro i; rw [show (∑ d ∈ univ.erase 0, φ i d)
        = ∑ d ∈ univ.erase 0, χ (dot (w i) d) from rfl, sum_ne_chi χ hχ]
    by_cases ho : orth (col H i) U
    · rw [if_pos ho, if_pos]; funext k; exact ho k
    · rw [if_neg ho, if_neg]; intro hw0; apply ho; intro k
      have := congrFun hw0 k; simpa [hw] using this
  have hprod : (∏ i, (1 + C (∑ d ∈ univ.erase 0, φ i d) * X))
      = (1 + C (Qc F t - 1) * X) ^ gU H U
        * (1 - X) ^ (Fintype.card ι - gU H U) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i => orth (col H i) U)
      (fun i => 1 + C (∑ d ∈ univ.erase 0, φ i d) * X)]
    have hgood : (∏ i ∈ univ.filter (fun i => orth (col H i) U),
          (1 + C (∑ d ∈ univ.erase 0, φ i d) * X))
        = (1 + C (Qc F t - 1) * X) ^ gU H U := by
      rw [prod_congr rfl (fun i hi => by
        rw [hc i, if_pos (mem_filter.mp hi).2] : ∀ i ∈ univ.filter
          (fun i => orth (col H i) U),
          (1 + C (∑ d ∈ univ.erase 0, φ i d) * X)
            = 1 + C (Qc F t - 1) * X), prod_const]
      rfl
    have hbad : (∏ i ∈ univ.filter (fun i => ¬ orth (col H i) U),
          (1 + C (∑ d ∈ univ.erase 0, φ i d) * X))
        = (1 - X) ^ (Fintype.card ι - gU H U) := by
      have hcard : (univ.filter (fun i => ¬ orth (col H i) U)).card
          = Fintype.card ι - gU H U := by
        have hsplit := card_filter_add_card_filter_not univ
          (fun i => orth (col H i) U)
        simp only [card_univ] at hsplit
        unfold gU; omega
      rw [prod_congr rfl (fun i hi => by
        rw [hc i, if_neg (mem_filter.mp hi).2]
        simp : ∀ i ∈ univ.filter (fun i => ¬ orth (col H i) U),
          (1 + C (∑ d ∈ univ.erase 0, φ i d) * X) = 1 - X),
        prod_const, hcard]
    rw [hgood, hbad]
  have hcoeff : PgC F ι t e (gU H U)
      = ∑ a ∈ range (e + 1),
        ((1 + C (Qc F t - 1) * X) ^ gU H U
          * (1 - X) ^ (Fintype.card ι - gU H U) : ℂ[X]).coeff a := by
    unfold PgC
    rw [Pg_eq_coeff]
    rw [Int.cast_sum]
    apply sum_congr rfl; intro a _
    have hmap : ((1 + C (Qc F t - 1) * X) ^ gU H U
          * (1 - X) ^ (Fintype.card ι - gU H U) : ℂ[X])
        = (((1 + C (((Fintype.card F : ℤ) ^ t) - 1) * X) ^ gU H U
          * (1 - X) ^ (Fintype.card ι - gU H U) : ℤ[X]).map
          (Int.castRingHom ℂ)) := by
      simp [map_mul, map_pow, map_add, map_sub, map_one, map_X, map_C]
      push_cast; ring_nf
    rw [hmap, coeff_map]; rfl
  rw [hcoeff, ← hprod, ← gen_id φ hφ0, coeff_sum_extract φ]
  apply sum_congr rfl; intro D _; exact hphase D

private def R1 (U : Mat F t) : Prop := U ≠ 0 ∧ ∃ a ≠ 0, orth a U
private def R2 (U : Mat F t) : Prop := U ≠ 0 ∧ ∀ a ≠ 0, ¬ orth a U
private lemma orth_of_det {a a₀ : Fin 2 → F} {U : Mat F t} (ha₀ : a₀ ≠ 0)
    (hd : det a a₀ = 0) (h : orth a₀ U) : orth a U := by
  obtain ⟨λ, rfl⟩ := exists_smul ha₀ hd; exact orth_smul λ h
private lemma swap_count (G : Mat F t → ℂ) :
    (∑ a ∈ univ.filter (· ≠ 0),
      ∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), G U)
    = (qC F - 1) * ∑ U ∈ univ.filter R1, G U := by
  have key : ∀ U : Mat F t,
      (∑ a : Fin 2 → F, if a ≠ 0 ∧ U ≠ 0 ∧ orth a U then G U else 0)
      = if R1 U then (qC F - 1) * G U else 0 := by
    intro U
    by_cases hU : R1 U
    · obtain ⟨hUne, a₀, ha₀, horth⟩ := hU
      rw [if_pos hU, ← sum_filter]
      have hset : univ.filter (fun a => a ≠ 0 ∧ U ≠ 0 ∧ orth a U)
          = univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0) := by
        ext a; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨ha, -, ho⟩
          exact ⟨ha, det_eq_zero_of_orth hUne ho horth⟩
        · rintro ⟨ha, hd⟩
          exact ⟨ha, hUne, orth_of_det ha₀ hd horth⟩
      rw [hset, sum_const, card_parallel ha₀, nsmul_eq_mul]
      have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Nat.cast_sub hq]; push_cast; ring
    · rw [if_neg hU]; apply sum_eq_zero; intro a _
      rw [if_neg]; rintro ⟨ha, hUne, ho⟩; exact hU ⟨hUne, a, ha, ho⟩
  calc (∑ a ∈ univ.filter (· ≠ 0),
        ∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), G U)
      = ∑ a : Fin 2 → F, ∑ U : Mat F t,
          if a ≠ 0 ∧ U ≠ 0 ∧ orth a U then G U else 0 := by
        simp only [sum_filter]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro U _
        by_cases ha : a ≠ 0 <;> by_cases hU : U ≠ 0 ∧ orth a U <;>
          simp [ha, hU, and_assoc]
    _ = ∑ U : Mat F t, ∑ a : Fin 2 → F,
          if a ≠ 0 ∧ U ≠ 0 ∧ orth a U then G U else 0 := sum_comm
    _ = ∑ U : Mat F t, if R1 U then (qC F - 1) * G U else 0 :=
        sum_congr rfl fun U _ => key U
    _ = (qC F - 1) * ∑ U ∈ univ.filter R1, G U := by
        rw [mul_sum, sum_filter]
        apply sum_congr rfl; intro U _
        by_cases hU : R1 U <;> simp [hU]
private lemma perp_ne {a : Fin 2 → F} (ha : a ≠ 0) : perp a ≠ 0 := by
  intro h; apply ha; funext r; fin_cases r
  · have := congrFun h 1; simpa [perp] using this
  · have := congrFun h 0; simpa [perp] using this
private lemma a1_ne_of_a0_eq {a : Fin 2 → F} (ha : a ≠ 0) (h0 : ¬ a 0 ≠ 0) :
    a 1 ≠ 0 := by
  intro hh; apply ha; funext r; fin_cases r <;> simp_all
private lemma outer_wOf {a : Fin 2 → F} (ha : a ≠ 0) {U : Mat F t}
    (hU : orth a U) : outer (perp a) (wOf a U) = U := by
  funext r k; fin_cases r <;> simp only [outer, perp, wOf,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · by_cases h0 : a 0 ≠ 0
    · rw [if_pos h0]; field_simp; linear_combination -(hU k)
    · rw [if_neg h0, neg_div, neg_mul, div_mul_cancel₀ _ (a1_ne_of_a0_eq ha h0)]
  · by_cases h0 : a 0 ≠ 0
    · rw [if_pos h0, mul_div_cancel₀ _ h0]
    · rw [if_neg h0]; simp only [not_not] at h0
      have hk := hU k; rw [h0, zero_mul, zero_add] at hk
      rw [h0, zero_mul]
      exact ((mul_eq_zero.mp hk).resolve_left (a1_ne_of_a0_eq ha (by simp [h0]))).symm
private lemma wOf_outer {a : Fin 2 → F} (ha : a ≠ 0) (w : Fin t → F) :
    wOf a (outer (perp a) w) = w := by
  funext k; simp only [wOf, outer, perp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons]
  by_cases h0 : a 0 ≠ 0
  · rw [if_pos h0, mul_div_cancel_left₀ _ h0]
  · rw [if_neg h0]; field_simp [a1_ne_of_a0_eq ha h0]
private lemma orth_outer {a : Fin 2 → F} (w : Fin t → F) :
    orth a (outer (perp a) w) := by
  intro k; simp [outer, perp]; ring
private lemma dotMat_outer (a : Fin 2 → F) (w : Fin t → F) (S : Mat F t) :
    dotMat (outer (perp a) w) S = dot w (fun k => det a (fun r => S r k)) := by
  unfold dotMat dot det
  rw [Fin.sum_univ_two, ← sum_add_distrib]
  apply sum_congr rfl; intro k _
  simp [outer, perp]; ring
private lemma Phi (χ : AddChar F ℂ) (hχ : χ.IsPrimitive)
    {a : Fin 2 → F} (ha : a ≠ 0) (S : Mat F t) :
    (∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), χ (-dotMat U S))
      = PhiVal t a S := by
  have hbij : (∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), χ (-dotMat U S))
      = ∑ w ∈ univ.filter (· ≠ 0),
          χ (-dot w (fun k => det a (fun r => S r k))) := by
    apply sum_bij' (fun U _ => wOf a U) (fun w _ => outer (perp a) w)
    · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU ⊢
      intro hw; apply hU.1
      have h1 : outer (perp a) (wOf a U) = 0 := by rw [hw]; funext r k; simp [outer]
      rw [outer_wOf ha hU.2] at h1; exact h1
    · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢
      refine ⟨?_, orth_outer w⟩
      intro houter; apply hw
      have := congrArg (wOf a) houter
      rw [wOf_outer ha] at this
      funext k; have hk := congrFun this k; simpa [wOf] using hk
    · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU
      exact outer_wOf ha hU.2
    · intro w _; exact wOf_outer ha w
    · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU
      rw [← outer_wOf ha hU.2, dotMat_outer]
  rw [hbij]
  have hfilter : univ.filter (· ≠ (0 : Fin t → F)) = univ.erase 0 := by
    ext w; simp [and_comm]
  rw [hfilter]
  have hneg : ∀ w : Fin t → F,
      -dot w (fun k => det a (fun r => S r k))
        = dot w (-(fun k => det a (fun r => S r k))) := by
    intro w; simp [dot, mul_neg, sum_neg_distrib]
  rw [sum_congr rfl (fun w _ => by rw [hneg w]), sum_ne_chi χ hχ]
  unfold PhiVal
  by_cases hv : ∀ k, det a (fun r => S r k) = 0
  · rw [if_pos hv, if_pos]; funext k; simp [hv k]
  · rw [if_neg hv, if_neg]; intro hzero; apply hv; intro k
    have := congrFun hzero k; simpa using this
private lemma gU_eq_gOf {a : Fin 2 → F} (ha : a ≠ 0) {U : Mat F t}
    (hU : U ≠ 0) (horth : orth a U) : gU H U = gOf H a := by
  unfold gU gOf; congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro ho; exact det_eq_zero_of_orth hU ho horth
  · intro hd; exact orth_of_det ha hd horth
private lemma gU_eq_zOf {U : Mat F t} (hU : ∀ a ≠ 0, ¬ orth a U) :
    gU H U = zOf H := by
  unfold gU zOf; congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro ho; by_contra hc; exact hU (col H i) hc ho
  · intro hc; rw [hc]; exact orth_zero_right 0
