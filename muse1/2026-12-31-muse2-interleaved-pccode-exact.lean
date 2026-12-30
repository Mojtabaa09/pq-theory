import ArkLib.Data.CodingTheory.Basic.ParityCheck
import ArkLib.Data.CodingTheory.ListDecodability
import ArkLib.Data.CodingTheory.InterleavedCode
import Mathlib.Tactic

open Finset

namespace InterPcExact

/-- Zero-coordinate weight factor. -/
def Zf (q z r : ℕ) : ℤ :=
  ∑ b ∈ range (r + 1), (z.choose b : ℤ) * ((q : ℤ) - 1) ^ b

/-- Numerator of the zero-syndrome count on `m` nonzero coordinates. -/
def NA (q m a : ℕ) : ℤ :=
  (m.choose a : ℤ) * (((q : ℤ) - 1) ^ a + ((q : ℤ) - 1) * (-1) ^ a)

/-- Numerator of a nonzero-syndrome count on `m` nonzero coordinates. -/
def NB (q m a : ℕ) : ℤ :=
  (m.choose a : ℤ) * (((q : ℤ) - 1) ^ a - (-1) ^ a)

/-- Closed form `A` (zero syndrome), as an integer. -/
def FA (q m z e : ℕ) : ℤ :=
  ∑ a ∈ range (e + 1), (NA q m a / (q : ℤ)) * Zf q z (e - a)

/-- Closed form `B` (nonzero syndrome), as an integer. -/
def FB (q m z e : ℕ) : ℤ :=
  ∑ a ∈ range (e + 1), (NB q m a / (q : ℤ)) * Zf q z (e - a)

lemma dvd_NA (q m a : ℕ) : (q : ℤ) ∣ NA q m a := by
  have h : (q : ℤ) ∣ ((q : ℤ) - 1) ^ a - (-1) ^ a := by
    have := sub_dvd_pow_sub_pow ((q : ℤ) - 1) (-1) a
    convert this using 1
    ring
  obtain ⟨k, hk⟩ := h
  refine ⟨(m.choose a : ℤ) * (k + (-1) ^ a), ?_⟩
  unfold NA
  have : ((q : ℤ) - 1) ^ a = (q : ℤ) * k + (-1) ^ a := by linear_combination hk
  rw [this]
  ring

lemma dvd_NB (q m a : ℕ) : (q : ℤ) ∣ NB q m a := by
  have h : (q : ℤ) ∣ ((q : ℤ) - 1) ^ a - (-1) ^ a := by
    have := sub_dvd_pow_sub_pow ((q : ℤ) - 1) (-1) a
    convert this using 1
    ring
  obtain ⟨k, hk⟩ := h
  refine ⟨(m.choose a : ℤ) * k, ?_⟩
  unfold NB
  have : ((q : ℤ) - 1) ^ a = (q : ℤ) * k + (-1) ^ a := by linear_combination hk
  rw [this]
  ring

lemma q_mul_FA {q : ℕ} (_hq : q ≠ 0) (m z e : ℕ) :
    (q : ℤ) * FA q m z e = ∑ a ∈ range (e + 1), NA q m a * Zf q z (e - a) := by
  unfold FA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, Int.mul_ediv_cancel' (dvd_NA q m a)]

lemma q_mul_FB {q : ℕ} (_hq : q ≠ 0) (m z e : ℕ) :
    (q : ℤ) * FB q m z e = ∑ a ∈ range (e + 1), NB q m a * Zf q z (e - a) := by
  unfold FB
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, Int.mul_ediv_cancel' (dvd_NB q m a)]

lemma Zf_zero (q z : ℕ) : Zf q z 0 = 1 := by simp [Zf]

lemma Zf_succ_z (q z r : ℕ) :
    Zf q (z + 1) r = Zf q z r + ((q : ℤ) - 1) * (if r = 0 then 0 else Zf q z (r - 1)) := by
  rcases r with _ | r
  · simp [Zf]
  · rw [ite_eq_right (by omega : r + 1 ≠ 0)]
    show Zf q (z + 1) (r + 1) = Zf q z (r + 1) + ((q : ℤ) - 1) * Zf q z r
    unfold Zf
    rw [Finset.sum_range_succ']
    have h1 : (∑ b ∈ range (r + 1), ((z + 1).choose (b + 1) : ℤ) * ((q : ℤ) - 1) ^ (b + 1))
        = (∑ b ∈ range (r + 1), (z.choose (b + 1) : ℤ) * ((q : ℤ) - 1) ^ (b + 1))
          + ((q : ℤ) - 1) * ∑ b ∈ range (r + 1), (z.choose b : ℤ) * ((q : ℤ) - 1) ^ b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Nat.choose_succ_succ']
      push_cast
      ring
    rw [h1]
    have h2 : (∑ x ∈ range (r + 1 + 1), (z.choose x : ℤ) * ((q : ℤ) - 1) ^ x)
        = 1 + ∑ b ∈ range (r + 1), (z.choose (b + 1) : ℤ) * ((q : ℤ) - 1) ^ (b + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    rw [h2]
    simp only [Nat.choose_zero_right, pow_zero, mul_one, Nat.cast_one]
    ring

lemma NA_succ_m {q m a : ℕ} (ha : 1 ≤ a) :
    NA q (m + 1) a = NA q m a + ((q : ℤ) - 1) * NB q m (a - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  show NA q (m + 1) (a + 1) = NA q m (a + 1) + ((q : ℤ) - 1) * NB q m a
  unfold NA NB
  rw [Nat.choose_succ_succ']
  push_cast
  ring

lemma NB_succ_m {q m a : ℕ} (ha : 1 ≤ a) :
    NB q (m + 1) a = NB q m a + NA q m (a - 1)
      + ((q : ℤ) - 2) * NB q m (a - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  show NB q (m + 1) (a + 1) = NB q m (a + 1) + NA q m a + ((q : ℤ) - 2) * NB q m a
  unfold NA NB
  rw [Nat.choose_succ_succ']
  push_cast
  ring

/-- Shift helper: sum over `a ≤ e` of `g (a-1) * Z (e-a)` with `a ≥ 1`. -/
lemma sum_shift {q z e : ℕ} (he : 1 ≤ e) (g : ℕ → ℤ) :
    (∑ a ∈ range (e + 1), (if a = 0 then 0 else g (a - 1) * Zf q z (e - a)))
      = ∑ a ∈ range e, g a * Zf q z (e - 1 - a) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  show (∑ a ∈ range (e + 1 + 1), (if a = 0 then 0 else g (a - 1) * Zf q z (e + 1 - a)))
      = ∑ a ∈ range (e + 1), g a * Zf q z (e - a)
  rw [Finset.sum_range_succ']
  simp only [↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : a + 1 - 1 = a := rfl
  have h2 : e + 1 - (a + 1) = e - a := by omega
  rw [h1, h2, ite_eq_right (by omega : a + 1 ≠ 0)]

lemma FA_succ_z {q : ℕ} (hq : q ≠ 0) {m z e : ℕ} (he : 1 ≤ e) :
    FA q m (z + 1) e = FA q m z e + ((q : ℤ) - 1) * FA q m z (e - 1) := by
  apply Int.eq_of_mul_eq_mul_left (a := (q : ℤ)) (by exact_mod_cast hq)
  rw [q_mul_FA hq, mul_add, q_mul_FA hq, ← mul_assoc, mul_comm (q : ℤ) ((q : ℤ) - 1),
    mul_assoc, q_mul_FA hq, Finset.mul_sum]
  have her : e - 1 + 1 = e := by omega
  rw [her]
  have hsum : (∑ a ∈ range e, NA q m a * Zf q (z + 1) (e - a))
      = (∑ a ∈ range e, NA q m a * Zf q z (e - a))
        + ∑ a ∈ range e, ((q : ℤ) - 1) * (NA q m a * Zf q z (e - 1 - a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    have h1 : e - a ≠ 0 := by omega
    have h2 : e - 1 - a = e - a - 1 := by omega
    rw [Zf_succ_z, ite_eq_right h1, ← h2]
    ring
  have hlast : NA q m e * Zf q (z + 1) (e - e) = NA q m e * Zf q z (e - e) := by
    simp [Zf_zero]
  rw [Finset.sum_range_succ]
  rw [Finset.sum_range_succ]
  linear_combination hsum + hlast


lemma FB_succ_z {q : ℕ} (hq : q ≠ 0) {m z e : ℕ} (he : 1 ≤ e) :
    FB q m (z + 1) e = FB q m z e + ((q : ℤ) - 1) * FB q m z (e - 1) := by
  apply Int.eq_of_mul_eq_mul_left (a := (q : ℤ)) (by exact_mod_cast hq)
  rw [q_mul_FB hq, mul_add, q_mul_FB hq, ← mul_assoc, mul_comm (q : ℤ) ((q : ℤ) - 1),
    mul_assoc, q_mul_FB hq, Finset.mul_sum]
  have her : e - 1 + 1 = e := by omega
  rw [her]
  have hsum : (∑ a ∈ range e, NB q m a * Zf q (z + 1) (e - a))
      = (∑ a ∈ range e, NB q m a * Zf q z (e - a))
        + ∑ a ∈ range e, ((q : ℤ) - 1) * (NB q m a * Zf q z (e - 1 - a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    have h1 : e - a ≠ 0 := by omega
    have h2 : e - 1 - a = e - a - 1 := by omega
    rw [Zf_succ_z, ite_eq_right h1, ← h2]
    ring
  have hlast : NB q m e * Zf q (z + 1) (e - e) = NB q m e * Zf q z (e - e) := by
    simp [Zf_zero]
  rw [Finset.sum_range_succ]
  rw [Finset.sum_range_succ]
  linear_combination hsum + hlast


lemma FA_succ_m {q : ℕ} (hq : q ≠ 0) {m z e : ℕ} (he : 1 ≤ e) :
    FA q (m + 1) z e = FA q m z e + ((q : ℤ) - 1) * FB q m z (e - 1) := by
  apply Int.eq_of_mul_eq_mul_left (a := (q : ℤ)) (by exact_mod_cast hq)
  rw [q_mul_FA hq, mul_add, q_mul_FA hq, ← mul_assoc, mul_comm (q : ℤ) ((q : ℤ) - 1),
    mul_assoc, q_mul_FB hq, Finset.mul_sum]
  have hterm : ∀ a ∈ range (e + 1), NA q (m + 1) a * Zf q z (e - a)
      = NA q m a * Zf q z (e - a)
        + (if a = 0 then 0 else ((q : ℤ) - 1) * (NB q m (a - 1) * Zf q z (e - a))) := by
    intro a _
    by_cases ha : a = 0
    · subst ha
      simp [NA]
    · rw [ite_eq_right ha, NA_succ_m (Nat.one_le_iff_ne_zero.mpr ha)]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  have her : e - 1 + 1 = e := by omega
  rw [her]
  have hfac : (∑ a ∈ range (e + 1),
        (if a = 0 then 0 else ((q : ℤ) - 1) * (NB q m (a - 1) * Zf q z (e - a))))
      = ((q : ℤ) - 1) * ∑ a ∈ range (e + 1),
          (if a = 0 then 0 else NB q m (a - 1) * Zf q z (e - a)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a = 0
    · simp [ha]
    · rw [ite_eq_right ha, ite_eq_right ha]
  rw [hfac, sum_shift he (fun a => NB q m a), Finset.mul_sum]

lemma FB_succ_m {q : ℕ} (hq : q ≠ 0) {m z e : ℕ} (he : 1 ≤ e) :
    FB q (m + 1) z e = FB q m z e + FA q m z (e - 1)
      + ((q : ℤ) - 2) * FB q m z (e - 1) := by
  apply Int.eq_of_mul_eq_mul_left (a := (q : ℤ)) (by exact_mod_cast hq)
  rw [q_mul_FB hq, mul_add, mul_add, q_mul_FB hq, q_mul_FA hq, ← mul_assoc,
    mul_comm (q : ℤ) ((q : ℤ) - 2), mul_assoc, q_mul_FB hq, Finset.mul_sum]
  have hterm : ∀ a ∈ range (e + 1), NB q (m + 1) a * Zf q z (e - a)
      = NB q m a * Zf q z (e - a)
        + (if a = 0 then 0 else NA q m (a - 1) * Zf q z (e - a))
        + (if a = 0 then 0 else ((q : ℤ) - 2) * (NB q m (a - 1) * Zf q z (e - a))) := by
    intro a _
    by_cases ha : a = 0
    · subst ha
      simp [NB]
    · rw [ite_eq_right ha, ite_eq_right ha, NB_succ_m (Nat.one_le_iff_ne_zero.mpr ha)]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have her : e - 1 + 1 = e := by omega
  congr 1
  · rw [her, sum_shift he (fun a => NA q m a)]
  · rw [her]
    have hfac : (∑ a ∈ range (e + 1),
          (if a = 0 then 0 else ((q : ℤ) - 2) * (NB q m (a - 1) * Zf q z (e - a))))
        = ((q : ℤ) - 2) * ∑ a ∈ range (e + 1),
            (if a = 0 then 0 else NB q m (a - 1) * Zf q z (e - a)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a = 0
      · simp [ha]
      · rw [ite_eq_right ha, ite_eq_right ha]
    rw [hfac, sum_shift he (fun a => NB q m a), Finset.mul_sum]

lemma FA_zero_e {q : ℕ} (hq : 2 ≤ q) (m z : ℕ) : FA q m z 0 = 1 := by
  have hNA : NA q m 0 = (q : ℤ) := by simp [NA]
  unfold FA
  simp [hNA, Zf_zero, Int.ediv_self (show (q : ℤ) ≠ 0 by exact_mod_cast (by omega : q ≠ 0))]

lemma FB_zero_e (q m z : ℕ) : FB q m z 0 = 0 := by
  unfold FB NB Zf
  simp

lemma Zf_nonneg {q : ℕ} (hq : 1 ≤ q) (z r : ℕ) : 0 ≤ Zf q z r := by
  unfold Zf
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg (by positivity)
  apply pow_nonneg
  have : (1 : ℤ) ≤ q := by exact_mod_cast hq
  linarith

lemma NA_nonneg {q : ℕ} (hq : 2 ≤ q) (m a : ℕ) : 0 ≤ NA q m a := by
  have hw : (1 : ℤ) ≤ (q : ℤ) - 1 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    linarith
  unfold NA
  rcases Nat.even_or_odd a with he | ho
  · rw [he.neg_one_pow]
    have h1 : (0 : ℤ) ≤ ((q : ℤ) - 1) ^ a := pow_nonneg (by linarith) a
    have h2 : (0 : ℤ) ≤ (m.choose a : ℤ) := by positivity
    nlinarith [mul_nonneg h2 h1, mul_nonneg h2 (show (0:ℤ) ≤ (q:ℤ)-1 by linarith)]
  · rw [ho.neg_one_pow]
    have ha : 1 ≤ a := ho.pos
    have hpow : (q : ℤ) - 1 ≤ ((q : ℤ) - 1) ^ a := by
      calc (q : ℤ) - 1 = ((q : ℤ) - 1) ^ 1 := by ring
      _ ≤ ((q : ℤ) - 1) ^ a := pow_le_pow_right₀ hw ha
    have h2 : (0 : ℤ) ≤ (m.choose a : ℤ) := by positivity
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr hpow)]

lemma NB_nonneg {q : ℕ} (hq : 2 ≤ q) (m a : ℕ) : 0 ≤ NB q m a := by
  have hw : (1 : ℤ) ≤ (q : ℤ) - 1 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq
    linarith
  unfold NB
  rcases Nat.even_or_odd a with he | ho
  · rw [he.neg_one_pow]
    have hpow : (1 : ℤ) ≤ ((q : ℤ) - 1) ^ a := one_le_pow₀ hw
    have h2 : (0 : ℤ) ≤ (m.choose a : ℤ) := by positivity
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr hpow)]
  · rw [ho.neg_one_pow]
    have h1 : (0 : ℤ) ≤ ((q : ℤ) - 1) ^ a := pow_nonneg (by linarith) a
    have h2 : (0 : ℤ) ≤ (m.choose a : ℤ) := by positivity
    nlinarith [mul_nonneg h2 h1]

lemma FA_nonneg {q : ℕ} (hq : 2 ≤ q) (m z e : ℕ) : 0 ≤ FA q m z e := by
  unfold FA
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg _ (Zf_nonneg (by omega) z (e - a))
  apply Int.ediv_nonneg (NA_nonneg hq m a)
  positivity

lemma FB_nonneg {q : ℕ} (hq : 2 ≤ q) (m z e : ℕ) : 0 ≤ FB q m z e := by
  unfold FB
  apply Finset.sum_nonneg
  intro a _
  apply mul_nonneg _ (Zf_nonneg (by omega) z (e - a))
  apply Int.ediv_nonneg (NB_nonneg hq m a)
  positivity

lemma FB_zero_m (q z e : ℕ) : FB q 0 z e = 0 := by
  unfold FB NB
  apply Finset.sum_eq_zero
  intro a _
  rcases a with _ | a
  · simp
  · simp


variable {ι F V : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
  [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F V]

/-- Weight of `f` on the coordinate set `s`. -/
def wt (s : Finset ι) (f : ι → V) : ℕ :=
  ∑ j ∈ s, if f j ≠ 0 then 1 else 0

/-- Syndrome of `f` on `s` for coordinate weights `h`. -/
def syn (h : ι → F) (s : Finset ι) (f : ι → V) : V :=
  ∑ j ∈ s, h j • f j

/-- Number of `f` supported in `s`, of weight `≤ e` on `s`, with syndrome `t`. -/
def Cnt (h : ι → F) (s : Finset ι) (e : ℕ) (t : V) : ℕ :=
  (Finset.univ.filter fun f : ι → V =>
    (∀ j ∉ s, f j = 0) ∧ wt s f ≤ e ∧ syn h s f = t).card

lemma wt_update_notMem {s : Finset ι} {i : ι} (hi : i ∉ s) (f : ι → V) (x : V) :
    wt s (Function.update f i x) = wt s f := by
  unfold wt
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (fun (h : j = i) => hi (h ▸ hj))]

lemma syn_update_notMem {h : ι → F} {s : Finset ι} {i : ι} (hi : i ∉ s)
    (f : ι → V) (x : V) :
    syn h s (Function.update f i x) = syn h s f := by
  unfold syn
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (fun (h : j = i) => hi (h ▸ hj))]

lemma wt_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (f : ι → V) :
    wt (insert i s) f = (if f i ≠ 0 then 1 else 0) + wt s f := by
  unfold wt
  rw [Finset.sum_insert hi]

lemma syn_insert {h : ι → F} {s : Finset ι} {i : ι} (hi : i ∉ s) (f : ι → V) :
    syn h (insert i s) f = h i • f i + syn h s f := by
  unfold syn
  rw [Finset.sum_insert hi]

lemma cnt_insert {h : ι → F} {s : Finset ι} {i : ι} (hi : i ∉ s) {e : ℕ} (he : 1 ≤ e) (t : V) :
    Cnt h (insert i s) e t
      = ∑ x : V, Cnt h s (e - if x = 0 then 0 else 1) (t - h i • x) := by
  unfold Cnt
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f : ι → V => f i)
    (t := Finset.univ) (fun f _ => Finset.mem_univ (f i))]
  refine Finset.sum_congr rfl fun x _ => ?_
  apply Finset.card_nbij' (fun f => Function.update f i 0)
    (fun g => Function.update g i x)
  · intro f hf
    obtain ⟨hleft, hfi⟩ := Finset.mem_filter.mp hf
    obtain ⟨-, hsupp, hwt, hsyn⟩ := Finset.mem_filter.mp hleft
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · dsimp only
        rw [Function.update_of_ne hji]
        exact hsupp j (by simp [hji, hj])
    · rw [wt_update_notMem hi]
      rw [wt_insert hi, hfi] at hwt
      by_cases hx : x = 0
      · simp [hx] at hwt ⊢; exact hwt
      · simp [hx] at hwt ⊢; omega
    · rw [syn_update_notMem hi]
      rw [syn_insert hi, hfi] at hsyn
      rw [← hsyn]; abel
  · intro g hg
    obtain ⟨-, hsupp, hwt, hsyn⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, by simp⟩
    · intro j hj
      rw [Finset.mem_insert, not_or] at hj
      dsimp only
      rw [Function.update_of_ne hj.1]
      exact hsupp j hj.2
    · rw [wt_insert hi, wt_update_notMem hi]
      simp only [Function.update_self]
      by_cases hx : x = 0
      · simp [hx] at hwt ⊢; exact hwt
      · simp [hx] at hwt ⊢; omega
    · rw [syn_insert hi, syn_update_notMem hi]
      simp only [Function.update_self]
      rw [hsyn]; abel
  · intro f hf
    obtain ⟨-, hfi⟩ := Finset.mem_filter.mp hf
    funext j
    by_cases hji : j = i
    · subst hji; simp [hfi]
    · dsimp only
      rw [Function.update_of_ne hji, Function.update_of_ne hji]
  · intro g hg
    obtain ⟨-, hsupp, -, -⟩ := Finset.mem_filter.mp hg
    funext j
    by_cases hji : j = i
    · subst hji; dsimp only; simp [hsupp j hi]
    · dsimp only
      rw [Function.update_of_ne hji, Function.update_of_ne hji]

lemma Zf_zero_z (q r : ℕ) : Zf q 0 r = 1 := by
  unfold Zf
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b _ hb
    have : Nat.choose 0 b = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)
    simp [this]
  · simp

lemma FA_zero_zero {q : ℕ} (hq : 2 ≤ q) (e : ℕ) : FA q 0 0 e = 1 := by
  unfold FA
  rw [Finset.sum_eq_single 0]
  · simp [NA, Zf_zero_z, Int.ediv_self (show (q : ℤ) ≠ 0 by exact_mod_cast (by omega : q ≠ 0))]
  · intro a _ ha
    have : Nat.choose 0 a = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha)
    simp [NA, this]
  · simp

lemma cnt_zero_e {h : ι → F} (s : Finset ι) (t : V) :
    Cnt h s 0 t = if t = 0 then 1 else 0 := by
  unfold Cnt
  by_cases ht : t = 0
  · rw [ite_eq_left ht]
    apply Finset.card_eq_one.mpr
    refine ⟨0, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hsupp, hwt, -⟩
      funext j
      simp only [Pi.zero_apply]
      by_cases hj : j ∈ s
      · by_contra hne
        have : 1 ≤ wt s f := by
          unfold wt
          exact le_trans (by simp [hne])
            (Finset.single_le_sum (fun k _ => Nat.zero_le _) hj)
        omega
      · exact hsupp j hj
    · rintro rfl
      simp [wt, syn, ht]
  · rw [if_neg ht]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hsupp, hwt, hsyn⟩ := hf
    have hf0 : f = 0 := by
      funext j
      simp only [Pi.zero_apply]
      by_cases hj : j ∈ s
      · by_contra hne
        have : 1 ≤ wt s f := by
          unfold wt
          exact le_trans (by simp [hne])
            (Finset.single_le_sum (fun k _ => Nat.zero_le _) hj)
        omega
      · exact hsupp j hj
    rw [hf0] at hsyn
    simp [syn] at hsyn
    exact ht hsyn.symm


lemma sum_split_zero (g : V → ℤ) (c : ℤ) (hc : ∀ x : V, x ≠ 0 → g x = c) :
    (∑ x : V, g x) = g 0 + ((Fintype.card V : ℤ) - 1) * c := by
  have hq : 1 ≤ Fintype.card V := Fintype.card_pos
  have h := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : V))
  rw [← h]
  congr 1
  rw [Finset.sum_congr rfl (fun x hx => hc x (Finset.mem_erase.mp hx).1),
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : V)),
    Finset.card_univ, nsmul_eq_mul]
  congr 1
  have : ((Fintype.card V - 1 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 1 := by
    rw [Nat.cast_sub hq]; simp
  rw [this]

lemma sum_split_two (hq : 2 ≤ Fintype.card V) {x0 : V} (hx0 : x0 ≠ 0) (g : V → ℤ) (c : ℤ)
    (hc : ∀ x : V, x ≠ 0 → x ≠ x0 → g x = c) :
    (∑ x : V, g x) = g 0 + g x0 + ((Fintype.card V : ℤ) - 2) * c := by
  have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : V))
  have hx0mem : x0 ∈ Finset.univ.erase (0 : V) :=
    Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x0⟩
  have h2 := Finset.add_sum_erase (Finset.univ.erase (0 : V)) g hx0mem
  rw [← h1, ← h2]
  have hcard : ((Finset.univ.erase (0 : V)).erase x0).card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem hx0mem, Finset.card_erase_of_mem (Finset.mem_univ (0 : V)),
      Finset.card_univ]
    omega
  rw [Finset.sum_congr rfl (fun x hx => hc x
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      (Finset.mem_erase.mp hx).1),
    Finset.sum_const, hcard, nsmul_eq_mul]
  have hcast : ((Fintype.card V - 2 : ℕ) : ℤ) = (Fintype.card V : ℤ) - 2 := by
    rw [Nat.cast_sub hq]; simp
  rw [hcast]
  ring

lemma cnt_empty {h : ι → F} (e : ℕ) (t : V) :
    Cnt h ∅ e t = if t = 0 then 1 else 0 := by
  unfold Cnt
  by_cases ht : t = 0
  · rw [ite_eq_left ht]
    apply Finset.card_eq_one.mpr
    refine ⟨0, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hsupp, -, -⟩
      funext j
      simp only [Pi.zero_apply]
      exact hsupp j (Finset.notMem_empty j)
    · rintro rfl
      simp [wt, syn, ht]
  · rw [ite_eq_right ht]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    obtain ⟨-, hsupp, -, hsyn⟩ := Finset.mem_filter.mp hf
    have hf0 : f = 0 := by
      funext j
      simp only [Pi.zero_apply]
      exact hsupp j (Finset.notMem_empty j)
    rw [hf0] at hsyn
    simp [syn] at hsyn
    exact ht hsyn.symm

lemma cnt_eq (hV : 2 ≤ Fintype.card V) (h : ι → F) (s : Finset ι) (e : ℕ) (t : V) :
    (Cnt h s e t : ℤ)
      = if t = 0
        then FA (Fintype.card V) (s.filter fun i => h i ≠ 0).card
              (s.filter fun i => h i = 0).card e
        else FB (Fintype.card V) (s.filter fun i => h i ≠ 0).card
              (s.filter fun i => h i = 0).card e := by
  have hq2 : 2 ≤ Fintype.card V := hV
  induction s using Finset.induction generalizing e t with
  | empty =>
      simp [cnt_empty, FA_zero_zero hq2, FB_zero_m]
  | insert i s hi ih =>
      by_cases he0 : e = 0
      · subst he0
        simp [cnt_zero_e, FA_zero_e hq2, FB_zero_e]
      · have he : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
        rw [cnt_insert hi he t]
        push_cast
        by_cases hhi : h i = 0
        · have hm : ((insert i s).filter fun j => h j ≠ 0).card
              = (s.filter fun j => h j ≠ 0).card := by
            rw [Finset.filter_insert]
            simp [hhi]
          have hz : ((insert i s).filter fun j => h j = 0).card
              = (s.filter fun j => h j = 0).card + 1 := by
            rw [Finset.filter_insert]
            simp [hhi, Finset.card_insert_of_notMem
              (fun hm => hi (Finset.mem_filter.mp hm).1)]
          rw [hm, hz]
          by_cases ht : t = 0
          · rw [ite_eq_left ht]
            have hterm : ∀ x : V,
                (Cnt h s (e - if x = 0 then 0 else 1) (t - h i • x) : ℤ)
                  = if x = 0
                    then FA (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card e
                    else FA (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card (e - 1) := by
              intro x
              rw [ih]
              by_cases hx : x = 0
              · simp [hx, ht, hhi]
              · simp [hx, ht, hhi]
            rw [Finset.sum_congr rfl (fun x _ => hterm x),
              sum_split_zero _ _ (fun x hx => ite_eq_right hx)]
            simp only [ite_eq_left rfl, ite_true]
            rw [FA_succ_z (by omega : Fintype.card V ≠ 0) he]
          · rw [ite_eq_right ht]
            have hterm : ∀ x : V,
                (Cnt h s (e - if x = 0 then 0 else 1) (t - h i • x) : ℤ)
                  = if x = 0
                    then FB (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card e
                    else FB (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card (e - 1) := by
              intro x
              rw [ih]
              by_cases hx : x = 0
              · simp [hx, ht, hhi]
              · simp [hx, ht, hhi]
            rw [Finset.sum_congr rfl (fun x _ => hterm x),
              sum_split_zero _ _ (fun x hx => ite_eq_right hx)]
            simp only [ite_eq_left rfl, ite_true]
            rw [FB_succ_z (by omega : Fintype.card V ≠ 0) he]
        · have hm : ((insert i s).filter fun j => h j ≠ 0).card
              = (s.filter fun j => h j ≠ 0).card + 1 := by
            rw [Finset.filter_insert]
            simp [hhi, Finset.card_insert_of_notMem
              (fun hm => hi (Finset.mem_filter.mp hm).1)]
          have hz : ((insert i s).filter fun j => h j = 0).card
              = (s.filter fun j => h j = 0).card := by
            rw [Finset.filter_insert]
            simp [hhi]
          rw [hm, hz]
          by_cases ht : t = 0
          · rw [ite_eq_left ht]
            have hterm : ∀ x : V,
                (Cnt h s (e - if x = 0 then 0 else 1) (t - h i • x) : ℤ)
                  = if x = 0
                    then FA (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card e
                    else FB (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card (e - 1) := by
              intro x
              rw [ih]
              by_cases hx : x = 0
              · simp [hx, ht]
              · have hne : t - h i • x ≠ 0 := by
                  rw [ht, zero_sub, neg_ne_zero]
                  exact smul_ne_zero hhi hx
                simp [hx, hne]
            rw [Finset.sum_congr rfl (fun x _ => hterm x),
              sum_split_zero _ _ (fun x hx => ite_eq_right hx)]
            simp only [ite_eq_left rfl, ite_true]
            rw [FA_succ_m (by omega : Fintype.card V ≠ 0) he]
          · rw [ite_eq_right ht]
            set x0 : V := (h i)⁻¹ • t with hx0def
            have hx0 : x0 ≠ 0 := smul_ne_zero (inv_ne_zero hhi) ht
            have hterm : ∀ x : V,
                (Cnt h s (e - if x = 0 then 0 else 1) (t - h i • x) : ℤ)
                  = if x = 0
                    then FB (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card e
                    else if x = x0
                    then FA (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card (e - 1)
                    else FB (Fintype.card V) (s.filter fun j => h j ≠ 0).card
                          (s.filter fun j => h j = 0).card (e - 1) := by
              intro x
              rw [ih]
              by_cases hx : x = 0
              · simp [hx, ht]
              · by_cases hxx : x = x0
                · have hzero : t - h i • x = 0 := by
                    rw [hxx, hx0def, smul_smul, mul_inv_cancel₀ hhi, one_smul, sub_self]
                  have hzero' : t - h i • x0 = 0 := by rw [← hxx]; exact hzero
                  simp [hx, hxx, hx0, hzero']
                · have hne : t - h i • x ≠ 0 := by
                    intro hcon
                    apply hxx
                    have h1 : h i • x = t := by
                      have := sub_eq_zero.mp hcon; exact this.symm
                    rw [hx0def, ← h1, smul_smul, inv_mul_cancel₀ hhi, one_smul]
                  simp [hx, hxx, hne]
            rw [Finset.sum_congr rfl (fun x _ => hterm x),
              sum_split_two hV hx0 _ _ (fun x hx hxx => by rw [ite_eq_right hx, ite_eq_right hxx])]
            simp only [ite_eq_left rfl, ite_true, ite_eq_right hx0]
            rw [FB_succ_m (by omega : Fintype.card V ≠ 0) he]



/-- Row syndromes of an interleaved word. -/
def synVec {t : ℕ} (H : Fin 1 → Module.Dual F (ι → F)) (Y : ι → (Fin t → F)) :
    Fin t → F :=
  fun k => H 0 (fun i => Y i k)

lemma syn_univ_eq {t : ℕ} (H : Fin 1 → Module.Dual F (ι → F)) (Y : ι → (Fin t → F)) :
    syn (fun i => H 0 (Pi.single i 1)) Finset.univ Y = synVec H Y := by
  funext k
  have hterm : ∀ i : ι, H 0 (Pi.single i 1) * Y i k = H 0 (Pi.single i (Y i k)) := by
    intro i
    have h1 : Pi.single i (Y i k) = Y i k • Pi.single i (1 : F) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne (Ne.symm hji)]
    rw [h1, map_smul]
    simp [mul_comm]
  unfold syn synVec
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), ← map_sum]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply]

lemma synVec_add {t : ℕ} (H : Fin 1 → Module.Dual F (ι → F))
    (Y Z : ι → (Fin t → F)) : synVec H (Y + Z) = synVec H Y + synVec H Z := by
  funext k
  simp only [synVec, Pi.add_apply]
  rw [← map_add]
  congr 1

lemma synVec_sub {t : ℕ} (H : Fin 1 → Module.Dual F (ι → F))
    (Y Z : ι → (Fin t → F)) : synVec H (Y - Z) = synVec H Y - synVec H Z := by
  funext k
  simp only [synVec, Pi.sub_apply]
  rw [← map_sub]
  congr 1

lemma mem_pcCode_one {H : Fin 1 → Module.Dual F (ι → F)} {c : ι → F} :
    c ∈ CodingTheory.pcCode 1 H ↔ H 0 c = 0 := by
  unfold CodingTheory.pcCode
  rw [Submodule.mem_iInf]
  constructor
  · intro h
    exact h 0
  · intro h i
    have : i = 0 := Subsingleton.elim i 0
    subst this
    exact h

lemma mem_inter {t : ℕ} {H : Fin 1 → Module.Dual F (ι → F)} {c : ι → (Fin t → F)} :
    c ∈ Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι (CodingTheory.pcCode 1 H)
      ↔ synVec H c = 0 := by
  show (∀ k, (fun i => c i k) ∈ CodingTheory.pcCode 1 H) ↔ synVec H c = 0
  constructor
  · intro h
    funext k
    have hk := mem_pcCode_one.mp (h k)
    unfold synVec
    simpa using hk
  · intro h k
    rw [mem_pcCode_one]
    have hk := congr_fun h k
    unfold synVec at hk
    simpa using hk

lemma wt_univ_sub (y c : ι → V) :
    wt Finset.univ (c - y) = hammingDist y c := by
  unfold wt hammingDist
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : y i = c i
  · simp [h, sub_eq_zero.mpr h.symm]
  · have h2 : c i - y i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp [h, h2]

lemma center_card {t : ℕ} {H : Fin 1 → Module.Dual F (ι → F)}
    (y : ι → (Fin t → F)) (e : ℕ) (hn : 1 ≤ Fintype.card ι) :
    (Code.closeCodewordsRel
        ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 1 H) : Submodule F (ι → (Fin t → F))) :
            Set (ι → (Fin t → F)))
        y ((e : ℝ) / Fintype.card ι)).encard
      = (Cnt (fun i => H 0 (Pi.single i 1)) Finset.univ e (-(synVec H y)) : ℕ∞) := by
  classical
  have hset : Code.closeCodewordsRel
        ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 1 H) : Submodule F (ι → (Fin t → F))) :
            Set (ι → (Fin t → F)))
        y ((e : ℝ) / Fintype.card ι)
      = ↑(Finset.univ.filter fun c : ι → (Fin t → F) =>
          c ∈ Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
              (CodingTheory.pcCode 1 H) ∧
          (Code.relHammingDist y c : ℝ) ≤ (e : ℝ) / Fintype.card ι) := by
    ext c
    rw [Code.mem_closeCodewordsRel_iff]
    simp [SetLike.mem_coe]
  rw [hset, Set.encard_coe_eq_coe_finsetCard]
  congr 1
  unfold Cnt
  apply Finset.card_nbij' (fun c => c - y) (fun d => y + d)
  · intro c hc
    obtain ⟨-, hcC, hdist⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => by simp at hj, ?_, ?_⟩
    · rw [wt_univ_sub]
      rw [Code.relHammingDist_coe] at hdist
      have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
      have := (div_le_div_iff_of_pos_right hnR).mp hdist
      exact_mod_cast this
    · rw [syn_univ_eq, synVec_sub, mem_inter.mp hcC]
      simp
  · intro d hd
    obtain ⟨-, -, hwt, hsyn⟩ := Finset.mem_filter.mp hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [mem_inter, synVec_add]
      have hd2 : synVec H d = -(synVec H y) := by
        rw [← syn_univ_eq]; exact hsyn
      rw [hd2]; simp
    · rw [Code.relHammingDist_coe]
      have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
      rw [div_le_div_iff_of_pos_right hnR]
      have hwt' : hammingDist y (y + d) ≤ e := by
        have h1 : wt Finset.univ ((y + d) - y) = hammingDist y (y + d) :=
          wt_univ_sub y (y + d)
        rw [add_sub_cancel_left] at h1
        rw [← h1]; exact hwt
      exact_mod_cast hwt'
  · intro c _
    simp
  · intro d _
    simp

theorem result (t : ℕ) (ht : 1 ≤ t) (H : Fin 1 → Module.Dual F (ι → F)) (e : ℕ) (s : Finset ι)
    (hs : ∀ i, i ∈ s ↔ H 0 (Pi.single i 1) = 0)
    (hn : 1 ≤ Fintype.card ι) :
    Code.Lambda
        ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 1 H)) : Set (ι → (Fin t → F)))
        ((e : ℝ) / Fintype.card ι)
      = ((max
          (∑ a ∈ Finset.range (e + 1),
            (((Fintype.card ι - s.card).choose a : ℤ)
                * ((((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ a
                  + (((Fintype.card F ^ t : ℕ) : ℤ) - 1) * (-1) ^ a)
              / ((Fintype.card F ^ t : ℕ) : ℤ))
            * ∑ b ∈ Finset.range (e - a + 1),
                (s.card.choose b : ℤ)
                  * (((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ b)
          (∑ a ∈ Finset.range (e + 1),
            (((Fintype.card ι - s.card).choose a : ℤ)
                * ((((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ a - (-1) ^ a)
              / ((Fintype.card F ^ t : ℕ) : ℤ))
            * ∑ b ∈ Finset.range (e - a + 1),
                (s.card.choose b : ℤ)
                  * (((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ b)).toNat : ℕ∞) := by
  classical
  show Code.Lambda
        ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 1 H) : Submodule F (ι → (Fin t → F))) :
            Set (ι → (Fin t → F)))
        ((e : ℝ) / Fintype.card ι) = _
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hQ2 : 2 ≤ Fintype.card F ^ t :=
    le_trans (Nat.le_self_pow (by omega) 2) (Nat.pow_le_pow_left hq2 t)
  have hcardV : Fintype.card (Fin t → F) = Fintype.card F ^ t := by
    simp [Fintype.card_fun]
  set M := (Finset.univ.filter fun i => H 0 (Pi.single i 1) ≠ 0).card with hMdef
  set Z := s.card with hZdef
  have hs_eq : s = Finset.univ.filter fun i => H 0 (Pi.single i 1) = 0 := by
    ext i
    simp [hs]
  have hMZ : M + Z = Fintype.card ι := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset ι)) (p := fun i => H 0 (Pi.single i 1) ≠ 0)
    rw [Finset.card_univ] at h
    have hfilter : (Finset.univ.filter fun i => ¬ H 0 (Pi.single i 1) ≠ 0)
        = Finset.univ.filter fun i => H 0 (Pi.single i 1) = 0 := by
      apply Finset.filter_congr
      intro i _
      simp
    rw [hfilter, ← hs_eq] at h
    exact h
  have hM : M = Fintype.card ι - Z := by omega
  have hRHS : ((max
          (∑ a ∈ Finset.range (e + 1),
            (((Fintype.card ι
                - s.card).choose a : ℤ)
                * ((((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ a
                  + (((Fintype.card F ^ t : ℕ) : ℤ) - 1) * (-1) ^ a)
              / ((Fintype.card F ^ t : ℕ) : ℤ))
            * ∑ b ∈ Finset.range (e - a + 1),
                (s.card.choose b : ℤ)
                  * (((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ b)
          (∑ a ∈ Finset.range (e + 1),
            (((Fintype.card ι
                - s.card).choose a : ℤ)
                * ((((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ a - (-1) ^ a)
              / ((Fintype.card F ^ t : ℕ) : ℤ))
            * ∑ b ∈ Finset.range (e - a + 1),
                (s.card.choose b : ℤ)
                  * (((Fintype.card F ^ t : ℕ) : ℤ) - 1) ^ b)).toNat : ℕ∞)
      = ((max (FA (Fintype.card F ^ t) M Z e)
          (FB (Fintype.card F ^ t) M Z e)).toNat : ℕ∞) := by
    unfold FA FB NA NB Zf
    rw [hM]
  rw [hRHS]
  have hA : 0 ≤ FA (Fintype.card F ^ t) M Z e := FA_nonneg hQ2 M Z e
  have hB : 0 ≤ FB (Fintype.card F ^ t) M Z e := FB_nonneg hQ2 M Z e
  have hcenter : ∀ y : ι → (Fin t → F),
      (Code.closeCodewordsRel
          ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
            (CodingTheory.pcCode 1 H) : Submodule F (ι → (Fin t → F))) :
              Set (ι → (Fin t → F)))
          y ((e : ℝ) / Fintype.card ι)).encard
        = if synVec H y = 0
          then ((FA (Fintype.card F ^ t) M Z e).toNat : ℕ∞)
          else ((FB (Fintype.card F ^ t) M Z e).toNat : ℕ∞) := by
    intro y
    rw [center_card y e hn]
    have hcnt := cnt_eq (V := Fin t → F) (by rw [hcardV]; exact hQ2)
      (fun i => H 0 (Pi.single i 1)) Finset.univ e (-(synVec H y))
    rw [hcardV, ← hs_eq] at hcnt
    by_cases hy : synVec H y = 0
    · rw [ite_eq_left hy]
      rw [ite_eq_left (by simp [hy])] at hcnt
      congr 1
      have h2 : ((FA (Fintype.card F ^ t) M Z e).toNat : ℤ)
          = FA (Fintype.card F ^ t) M Z e := Int.toNat_of_nonneg hA
      exact_mod_cast hcnt.trans h2.symm
    · rw [ite_eq_right hy]
      rw [ite_eq_right (by simp [hy])] at hcnt
      congr 1
      have h2 : ((FB (Fintype.card F ^ t) M Z e).toNat : ℤ)
          = FB (Fintype.card F ^ t) M Z e := Int.toNat_of_nonneg hB
      exact_mod_cast hcnt.trans h2.symm
  apply le_antisymm
  · rw [Code.Lambda_le_iff_forall_encard_le]
    intro y
    rw [hcenter y]
    by_cases hy : synVec H y = 0
    · rw [ite_eq_left hy]
      exact_mod_cast Int.toNat_le_toNat (le_max_left _ _)
    · rw [ite_eq_right hy]
      exact_mod_cast Int.toNat_le_toNat (le_max_right _ _)
  · by_cases hle : FB (Fintype.card F ^ t) M Z e ≤ FA (Fintype.card F ^ t) M Z e
    · have hmax : max (FA (Fintype.card F ^ t) M Z e) (FB (Fintype.card F ^ t) M Z e)
          = FA (Fintype.card F ^ t) M Z e := max_eq_left hle
      rw [hmax]
      have h0 := Code.encard_closeCodewordsRel_le_Lambda
        ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 1 H) : Submodule F (ι → (Fin t → F))) :
            Set (ι → (Fin t → F)))
        ((e : ℝ) / Fintype.card ι) (0 : ι → (Fin t → F))
      rw [hcenter 0] at h0
      have hsyn0 : synVec H (0 : ι → (Fin t → F)) = 0 := by
        funext k
        unfold synVec
        convert map_zero (H 0) using 2
      rwa [ite_eq_left hsyn0] at h0
    · have hmax : max (FA (Fintype.card F ^ t) M Z e) (FB (Fintype.card F ^ t) M Z e)
          = FB (Fintype.card F ^ t) M Z e := max_eq_right (le_of_not_ge hle)
      rw [hmax]
      have hMpos : 0 < M := by
        by_contra hcon
        push Not at hcon
        interval_cases M
        · rw [FB_zero_m] at hle
          exact hle hA
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hMpos
      rw [Finset.mem_filter] at hi
      have h0 := Code.encard_closeCodewordsRel_le_Lambda
        ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 1 H) : Submodule F (ι → (Fin t → F))) :
            Set (ι → (Fin t → F)))
        ((e : ℝ) / Fintype.card ι) (Pi.single i 1)
      rw [hcenter (Pi.single i 1)] at h0
      have hsyn : synVec H (Pi.single i (1 : Fin t → F)) ≠ 0 := by
        intro hcon
        apply hi.2
        have hk := congr_fun hcon ⟨0, ht⟩
        unfold synVec at hk
        simp only [Pi.zero_apply] at hk
        rw [← hk]
        congr 1
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne (Ne.symm hji)]
      rwa [ite_eq_right hsyn] at h0

end InterPcExact
