import ArkLib.Data.CodingTheory.ProximityGap.Errors
open Finset
namespace AffineK2

def w (r x y : ℕ) : ℕ := min (r * (r - 1)) ((x + y) * (x + y - 1))

def ps {α : Type} [DecidableEq α] (r : ℕ) (L : Finset α) (x : α → ℕ) : ℕ :=
  ∑ a ∈ L, ∑ b ∈ L, if a = b then 0 else w r (x a) (x b)

lemma off_eq {α : Type} [DecidableEq α] (L : Finset α) (f : α → α → ℤ) :
    (∑ a ∈ L, ∑ b ∈ L, if a = b then (0 : ℤ) else f a b)
    = (∑ a ∈ L, ∑ b ∈ L, f a b) - (∑ a ∈ L, f a a) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.add_sum_erase L (fun b => f a b) ha]
  have h1 : (∑ b ∈ L, if a = b then (0 : ℤ) else f a b) = ∑ b ∈ L.erase a, f a b := by
    have h2 : (∑ b ∈ L, if a = b then (0 : ℤ) else f a b)
        = ∑ b ∈ L, if b ≠ a then f a b else 0 :=
      Finset.sum_congr rfl fun b _ => by by_cases h : a = b <;> simp [h, eq_comm]
    rw [h2, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun b _ => rfl
    ext b; simp [Finset.mem_erase, and_comm]
  rw [h1]; ring

lemma unc_id {α : Type} [DecidableEq α] (L : Finset α) (x : α → ℕ) :
    (∑ a ∈ L, ∑ b ∈ L, if a = b then (0 : ℤ)
      else ((x a + x b : ℕ) : ℤ) * (((x a + x b : ℕ) : ℤ) - 1))
    = 2 * (((#L : ℤ) - 2) * (∑ a ∈ L, (x a : ℤ) ^ 2)
      + (∑ a ∈ L, (x a : ℤ)) ^ 2 - ((#L : ℤ) - 1) * (∑ a ∈ L, (x a : ℤ))) := by
  have htotal : (∑ a ∈ L, ∑ b ∈ L, ((x a : ℤ) + (x b : ℤ)) * ((x a : ℤ) + (x b : ℤ) - 1))
      = 2 * (#L : ℤ) * (∑ a ∈ L, (x a : ℤ) ^ 2) + 2 * (∑ a ∈ L, (x a : ℤ)) ^ 2
        - 2 * (#L : ℤ) * (∑ a ∈ L, (x a : ℤ)) := by
    have hterm : ∀ a ∈ L, ∀ b ∈ L, ((x a : ℤ) + (x b : ℤ)) * ((x a : ℤ) + (x b : ℤ) - 1)
        = (x a : ℤ) ^ 2 + (x b : ℤ) ^ 2 + 2 * (x a : ℤ) * (x b : ℤ) - (x a : ℤ) - (x b : ℤ) :=
      fun a _ b _ => by ring
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hdiag : (∑ a ∈ L, ((x a : ℤ) + (x a : ℤ)) * ((x a : ℤ) + (x a : ℤ) - 1))
      = 4 * (∑ a ∈ L, (x a : ℤ) ^ 2) - 2 * (∑ a ∈ L, (x a : ℤ)) := by
    have hterm : ∀ a ∈ L, ((x a : ℤ) + (x a : ℤ)) * ((x a : ℤ) + (x a : ℤ) - 1)
        = 4 * (x a : ℤ) ^ 2 - 2 * (x a : ℤ) := fun a _ => by ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcast : ∀ a b : α, ((x a + x b : ℕ) : ℤ) * (((x a + x b : ℕ) : ℤ) - 1)
      = ((x a : ℤ) + (x b : ℤ)) * ((x a : ℤ) + (x b : ℤ) - 1) := by
    intro a b; push_cast; ring
  have hLHS : (∑ a ∈ L, ∑ b ∈ L, if a = b then (0 : ℤ)
        else ((x a + x b : ℕ) : ℤ) * (((x a + x b : ℕ) : ℤ) - 1))
      = ∑ a ∈ L, ∑ b ∈ L, if a = b then (0 : ℤ)
        else ((x a : ℤ) + (x b : ℤ)) * ((x a : ℤ) + (x b : ℤ) - 1) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      by_cases h : a = b <;> simp [h]
  rw [hLHS, off_eq L (fun a b => ((x a : ℤ) + (x b : ℤ)) * ((x a : ℤ) + (x b : ℤ) - 1)),
    htotal, hdiag]
  ring

lemma ps_lower {α : Type} [DecidableEq α] (L : Finset α) (x : α → ℕ) {r : ℕ}
    (hr : 1 ≤ r) (hx1 : ∀ a ∈ L, 1 ≤ x a) (hxr : ∀ a ∈ L, x a < r)
    (hsum : r ≤ ∑ a ∈ L, x a) :
    2 * r * (r - 1) ≤ ps r L x := by
  by_cases hex : ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ r * (r - 1) ≤ (x a + x b) * (x a + x b - 1)
  · obtain ⟨a, ha, b, hb, hab, hcap⟩ := hex
    have hwab : w r (x a) (x b) = r * (r - 1) := min_eq_left hcap
    have hwba : w r (x b) (x a) = r * (r - 1) := by
      unfold w; rw [add_comm (x b) (x a)]; exact min_eq_left hcap
    have hsub : ({a, b} : Finset α) ⊆ L := by
      intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> assumption
    have hle : (∑ a' ∈ ({a, b} : Finset α), ∑ b' ∈ L, if a' = b' then 0 else w r (x a') (x b'))
        ≤ ps r L x :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun a' _ _ => Nat.zero_le _
    rw [Finset.sum_pair hab] at hle
    have h1 : w r (x a) (x b) ≤ ∑ b' ∈ L, if a = b' then 0 else w r (x a) (x b') := by
      have := Finset.single_le_sum (f := fun b' => if a = b' then 0 else w r (x a) (x b'))
        (fun b' _ => Nat.zero_le _) hb
      rwa [ite_eq_right hab] at this
    have h2 : w r (x b) (x a) ≤ ∑ b' ∈ L, if b = b' then 0 else w r (x b) (x b') := by
      have := Finset.single_le_sum (f := fun b' => if b = b' then 0 else w r (x b) (x b'))
        (fun b' _ => Nat.zero_le _) ha
      rwa [ite_eq_right (Ne.symm hab)] at this
    have hww : 2 * r * (r - 1) = w r (x a) (x b) + w r (x b) (x a) := by
      rw [hwab, hwba]; ring
    omega
  · push Not at hex
    have ht : 2 ≤ #L := by
      by_contra hlt
      have ht01 : #L = 0 ∨ #L = 1 := by omega
      rcases ht01 with h0 | h1
      · rw [Finset.card_eq_zero] at h0; subst h0; simp at hsum; omega
      · obtain ⟨a, haL⟩ := Finset.card_eq_one.mp h1
        subst haL; simp at hsum
        have := hxr a (by simp); omega
    have hps : (ps r L x : ℤ)
        = 2 * (((#L : ℤ) - 2) * (∑ a ∈ L, (x a : ℤ) ^ 2)
          + (∑ a ∈ L, (x a : ℤ)) ^ 2 - ((#L : ℤ) - 1) * (∑ a ∈ L, (x a : ℤ))) := by
      rw [← unc_id L x]
      unfold ps
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hab : a = b
      · simp [hab]
      · have hlt := hex a ha b hb hab
        have hw : w r (x a) (x b) = (x a + x b) * (x a + x b - 1) :=
          min_eq_right (le_of_lt hlt)
        rw [ite_eq_right hab, ite_eq_right hab, hw]
        have hpos : 1 ≤ x a + x b := by have := hx1 a ha; omega
        push_cast [Nat.cast_sub hpos]; ring
    have hQm : (∑ a ∈ L, (x a : ℤ)) ≤ ∑ a ∈ L, (x a : ℤ) ^ 2 := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h1 : (1 : ℤ) ≤ (x a : ℤ) := by exact_mod_cast hx1 a ha
      nlinarith only [sq_nonneg ((x a : ℤ) - 1), h1]
    have hm : (r : ℤ) ≤ ∑ a ∈ L, (x a : ℤ) := by
      have h : ((∑ a ∈ L, x a : ℕ) : ℤ) = ∑ a ∈ L, (x a : ℤ) := by push_cast; ring
      rw [← h]; exact_mod_cast hsum
    have hgoal : ((2 * r * (r - 1) : ℕ) : ℤ) ≤ (ps r L x : ℤ) := by
      rw [hps]
      have hcast : ((2 * r * (r - 1) : ℕ) : ℤ) = 2 * (r : ℤ) * ((r : ℤ) - 1) := by
        push_cast [Nat.cast_sub hr]; ring
      rw [hcast]
      have htZ : (2 : ℤ) ≤ (#L : ℤ) := by exact_mod_cast ht
      have hrZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
      nlinarith only [mul_nonneg (show (0 : ℤ) ≤ (#L : ℤ) - 2 by omega)
          (show (0 : ℤ) ≤ (∑ a ∈ L, (x a : ℤ) ^ 2) - (∑ a ∈ L, (x a : ℤ)) by omega),
        mul_nonneg (show (0 : ℤ) ≤ (∑ a ∈ L, (x a : ℤ)) - r by omega)
          (show (0 : ℤ) ≤ (∑ a ∈ L, (x a : ℤ)) + r - 1 by omega),
        hm, hQm]
    exact_mod_cast hgoal

lemma arith_gen (r s K D : ℤ) (hr : 4 ≤ r) (hs : 1 ≤ s) (hsr : s < r) (hK : 1 ≤ K)
    (hbad : ¬ (r = 4 ∧ s = 3)) :
    4 * (-s * D ^ 2 + s * (K * r + s + 2) * D + (K * r + s) ^ 2 - (2 * s + 1) * (K * r + s))
      ≤ 2 * r * (r - 1) * (K * (K * r + s + 2) + 1) := by
  have hdec : 2 * r * (r - 1) * (K * (K * r + s + 2) + 1)
      - 4 * (-s * D ^ 2 + s * (K * r + s + 2) * D + (K * r + s) ^ 2 - (2 * s + 1) * (K * r + s))
      = (K - 1) ^ 2 * r ^ 2 * ((r - 1 - s) + r - 5)
        + (K - 1) * (-2 * (r - 1 - s) ^ 2 * r + 4 * (r - 1 - s) * r ^ 2
          + 2 * (r - 1 - s) * r + 2 * r ^ 3 - 10 * r ^ 2 + 4 * r)
        + ((r - 1 - s) ^ 3 - 5 * (r - 1 - s) ^ 2 * r + 3 * (r - 1 - s) ^ 2
          + 6 * (r - 1 - s) * r ^ 2 - 4 * (r - 1 - s) * r + 3 * (r - 1 - s) - r + 1)
        + s * (2 * D - (K * r + s) - 2) ^ 2 := by ring
  rw [← sub_nonneg, hdec]
  by_cases hr4 : r = 4
  · subst hr4
    by_cases hs3 : s = 3
    · exact absurd ⟨rfl, hs3⟩ hbad
    · have hs2 : s ≤ 2 := by omega
      interval_cases s <;> nlinarith only [sq_nonneg (2 * D - (K * 4 + 1) - 2),
        sq_nonneg (2 * D - (K * 4 + 2) - 2), sq_nonneg (K - 1), sq_nonneg (D - 2 * K), hK,
        mul_nonneg (show (0 : ℤ) ≤ K - 1 by omega) (show (0 : ℤ) ≤ K - 1 by omega)]
  · have hr5 : 5 ≤ r := by omega
    by_cases hK1 : K = 1
    · subst hK1
      by_cases hd : r - 1 - s = 0
      · have hs' : s = r - 1 := by omega
        subst hs'
        have hδ : (2 * D - (1 * r + (r - 1)) - 2) ^ 2 ≥ 1 := by
          have hne : 2 * D - (1 * r + (r - 1)) - 2 ≠ 0 := by omega
          by_cases h : 1 ≤ 2 * D - (1 * r + (r - 1)) - 2
          · nlinarith only [mul_nonneg
              (show (0 : ℤ) ≤ 2 * D - (1 * r + (r - 1)) - 2 - 1 by omega)
              (show (0 : ℤ) ≤ 2 * D - (1 * r + (r - 1)) - 2 + 1 by omega)]
          · nlinarith only [mul_nonneg
              (show (0 : ℤ) ≤ -(2 * D - (1 * r + (r - 1)) - 2) - 1 by omega)
              (show (0 : ℤ) ≤ -(2 * D - (1 * r + (r - 1)) - 2) + 1 by omega)]
        nlinarith only [hδ, hr5, mul_nonneg (show (0 : ℤ) ≤ r - 1 by omega)
          (show (0 : ℤ) ≤ (2 * D - (1 * r + (r - 1)) - 2) ^ 2 - 1 by omega)]
      · have hC : 0 ≤ (r - 1 - s) ^ 3 - 5 * (r - 1 - s) ^ 2 * r + 3 * (r - 1 - s) ^ 2
            + 6 * (r - 1 - s) * r ^ 2 - 4 * (r - 1 - s) * r + 3 * (r - 1 - s) - r + 1 := by
          nlinarith only [mul_nonneg (show (0 : ℤ) ≤ r - 1 - s - 1 by omega)
              (show (0 : ℤ) ≤ r ^ 2 by positivity),
            mul_nonneg (show (0 : ℤ) ≤ r - 1 - s by omega) (show (0 : ℤ) ≤ r - 5 by omega),
            sq_nonneg (r - 1 - s), sq_nonneg r, hr5, hs, hsr, hd]
        nlinarith only [hC, mul_nonneg (show (0 : ℤ) ≤ s by omega)
          (sq_nonneg (2 * D - (1 * r + s) - 2))]
    · have hK2 : 2 ≤ K := by omega
      have hB : 0 ≤ -2 * (r - 1 - s) ^ 2 * r + 4 * (r - 1 - s) * r ^ 2
          + 2 * (r - 1 - s) * r + 2 * r ^ 3 - 10 * r ^ 2 + 4 * r := by
        nlinarith only [mul_nonneg (show (0 : ℤ) ≤ r - 1 - s by omega)
            (show (0 : ℤ) ≤ r - 5 by omega),
          mul_nonneg (show (0 : ℤ) ≤ r - 5 by omega) (show (0 : ℤ) ≤ r ^ 2 by positivity),
          sq_nonneg (r - 1 - s), sq_nonneg r, hr5, hs, hsr]
      have hBC : 0 ≤ (-2 * (r - 1 - s) ^ 2 * r + 4 * (r - 1 - s) * r ^ 2
            + 2 * (r - 1 - s) * r + 2 * r ^ 3 - 10 * r ^ 2 + 4 * r)
          + ((r - 1 - s) ^ 3 - 5 * (r - 1 - s) ^ 2 * r + 3 * (r - 1 - s) ^ 2
            + 6 * (r - 1 - s) * r ^ 2 - 4 * (r - 1 - s) * r + 3 * (r - 1 - s) - r + 1) := by
        nlinarith only [mul_nonneg (show (0 : ℤ) ≤ r - 1 - s by omega)
            (show (0 : ℤ) ≤ r - 5 by omega),
          mul_nonneg (show (0 : ℤ) ≤ r - 5 by omega) (show (0 : ℤ) ≤ r ^ 2 by positivity),
          sq_nonneg (r - 1 - s), sq_nonneg r, hr5, hs, hsr]
      nlinarith only [hB, hBC,
        mul_nonneg (show (0 : ℤ) ≤ (K - 1) ^ 2 * r ^ 2 by positivity)
          (show (0 : ℤ) ≤ (r - 1 - s) + r - 5 by omega),
        mul_nonneg (show (0 : ℤ) ≤ K - 2 by omega) hB,
        mul_nonneg (show (0 : ℤ) ≤ s by omega) (sq_nonneg (2 * D - (K * r + s) - 2))]

lemma arith_r4 (K D m Q : ℤ) (hK : 1 ≤ K) (hm : m = 4 * K + 3)
    (hb : 0 ≤ 4 * m - 3 * D - Q) (hc : 0 ≤ 2 * D + Q - 3 * m)
    (hD : D ≤ m) (hD2 : m ≤ 3 * D) (hQ : m ≤ Q) :
    60 * D ^ 2 + 48 * D * Q - 168 * D * m + 36 * D + 7 * Q ^ 2 - 58 * Q * m
      + 10 * Q + 115 * m ^ 2 - 50 * m
      ≤ 24 * (K * (m + 2) + 1) := by
  set a := 6 * D + Q - 5 * m with ha_def
  set b := 4 * m - 3 * D - Q with hb_def
  set c := 2 * D + Q - 3 * m with hc_def
  have hbc_eq : b + c = m - D := by ring
  have hG : 24 * (K * (m + 2) + 1)
      - (60 * D ^ 2 + 48 * D * Q - 168 * D * m + 36 * D + 7 * Q ^ 2 - 58 * Q * m
        + 10 * Q + 115 * m ^ 2 - 50 * m)
      = -24 * D ^ 2 + 36 * D * a + 24 * D + 96 * K ^ 2 - 48 * K * a + 120 * K
        - 7 * a ^ 2 - 46 * a + 24 := by
    rw [ha_def]; linear_combination 12 * (-6 * D + 2 * K - Q + 5 * m) * hm
  rw [← sub_nonneg, hG]
  by_cases hbc : b + c = 0
  · have hb0 : b = 0 := by omega
    have hDm : D = m := by omega
    have hQm : Q = m := by omega
    have ha_eq : a = 2 * m := by rw [ha_def, hDm, hQm]; ring
    rw [hDm, ha_eq]
    nlinarith only [sq_nonneg K, hK, hm]
  · have hGa : 0 ≤ 2 * D ^ 2 - 8 * D * K - 10 * D + 8 * K ^ 2 + 26 * K + 12 := by
      nlinarith only [sq_nonneg (D - 2 * K - 2), sq_nonneg (D - 2 * K - 3), hK]
    have hGb : 0 ≤ 21 * D ^ 2 - 120 * D * K - 96 * D + 176 * K ^ 2 + 280 * K + 99 := by
      by_cases hK1 : K = 1
      · subst hK1
        have hm7 : m = 7 := by omega
        have hDlo : 3 ≤ D := by omega
        have hDhi : D ≤ 7 := by omega
        interval_cases D <;> norm_num
      · nlinarith only [sq_nonneg (21 * D - 60 * K - 48), sq_nonneg (K - 2), hK, hK1]
    have hid : (b + c) * (-24 * D ^ 2 + 36 * D * a + 24 * D + 96 * K ^ 2 - 48 * K * a
          + 120 * K - 7 * a ^ 2 - 46 * a + 24)
        = 4 * b * (2 * D ^ 2 - 8 * D * K - 10 * D + 8 * K ^ 2 + 26 * K + 12)
          + c * (21 * D ^ 2 - 120 * D * K - 96 * D + 176 * K ^ 2 + 280 * K + 99)
          + 7 * b * c * (b + c) := by
      rw [ha_def, hb_def, hc_def]
      linear_combination -(108 * D ^ 2 - 88 * D * K + 34 * D * Q - 212 * D * m - 26 * D
        - 36 * K * Q + 124 * K * m - 21 * Q * m - 17 * Q + 91 * m ^ 2 + 43 * m) * hm
    have hpos : 0 < b + c := by omega
    nlinarith only [hid, hGa, hGb, hb, hc, hpos,
      mul_nonneg hb hGa, mul_nonneg hc hGb,
      mul_nonneg (mul_nonneg hb hc) (show (0 : ℤ) ≤ b + c by omega)]

def p2 (u v : ℤ) : ℤ :=
  24 * (u ^ 2 + v ^ 2) + 115 * u * v - 84 * (u + v) + 60 + 7 * u ^ 2 * v ^ 2
    - 29 * u * v * (u + v)

lemma profile {α : Type} [DecidableEq α] (L : Finset α) (x : α → ℕ) {r K σ : ℕ}
    (hr : 4 ≤ r) (hσ : σ < r) (hK : 1 ≤ K) (hσ1 : 1 ≤ σ)
    (hx1 : ∀ a ∈ L, 1 ≤ x a) (hxσ : ∀ a ∈ L, x a ≤ σ)
    (hm : ∑ a ∈ L, x a = K * r + σ) :
    ps r L x ≤ r * (r - 1) * (K * ((K * r + σ) + 2) + 1) := by
  set D : ℤ := (#L : ℤ) with hDdef
  set mm : ℤ := ∑ a ∈ L, (x a : ℤ) with hmmdef
  set QQ : ℤ := ∑ a ∈ L, (x a : ℤ) ^ 2 with hQQdef
  have hmZ : mm = (K : ℤ) * r + σ := by
    rw [hmmdef, ← Nat.cast_sum, hm]; push_cast; ring
  have htarget : ((r * (r - 1) * (K * ((K * r + σ) + 2) + 1) : ℕ) : ℤ)
      = (r : ℤ) * ((r : ℤ) - 1) * ((K : ℤ) * (mm + 2) + 1) := by
    rw [hmZ]; push_cast [Nat.cast_sub (show 1 ≤ r by omega)]; ring
  suffices h : (ps r L x : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 1) * ((K : ℤ) * (mm + 2) + 1) by
    rw [← htarget] at h; exact_mod_cast h
  by_cases hbadcase : r = 4 ∧ σ = 3
  · obtain ⟨rfl, rfl⟩ := hbadcase
    have hx123 : ∀ a ∈ L, x a = 1 ∨ x a = 2 ∨ x a = 3 := by
      intro a ha; have h1 := hx1 a ha; have h2 := hxσ a ha; omega
    have hwP : ∀ a ∈ L, ∀ b ∈ L, 2 * ((w 4 (x a) (x b) : ℕ) : ℤ)
        = p2 (x a : ℤ) (x b : ℤ) := by
      intro a ha b hb
      rcases hx123 a ha with h1 | h1 | h1 <;> rcases hx123 b hb with h2 | h2 | h2 <;>
        rw [h1, h2] <;> norm_num [w, p2]
    have h2ps_eq : 2 * (ps 4 L x : ℤ)
        = (∑ a ∈ L, ∑ b ∈ L, p2 (x a : ℤ) (x b : ℤ))
          - ∑ a ∈ L, p2 (x a : ℤ) (x a : ℤ) := by
      rw [← off_eq L (fun a b => p2 (x a : ℤ) (x b : ℤ))]
      unfold ps
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      by_cases hab : a = b
      · simp [hab]
      · rw [ite_eq_right hab, ite_eq_right hab]; exact hwP a ha b hb
    have htotal : (∑ a ∈ L, ∑ b ∈ L, p2 (x a : ℤ) (x b : ℤ))
        = 48 * D * QQ + 115 * mm ^ 2 - 168 * D * mm + 60 * D ^ 2 + 7 * QQ ^ 2
          - 58 * QQ * mm := by
      have hterm : ∀ a ∈ L, ∀ b ∈ L, p2 (x a : ℤ) (x b : ℤ)
          = 24 * ((x a : ℤ) ^ 2 + (x b : ℤ) ^ 2) + 115 * (x a : ℤ) * (x b : ℤ)
            - 84 * ((x a : ℤ) + (x b : ℤ)) + 60 + 7 * (x a : ℤ) ^ 2 * (x b : ℤ) ^ 2
            - 29 * ((x a : ℤ) ^ 2 * (x b : ℤ) + (x a : ℤ) * (x b : ℤ) ^ 2) :=
        fun a _ b _ => by unfold p2; ring
      rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb,
        hDdef, hmmdef, hQQdef]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    have hdiag : (∑ a ∈ L, p2 (x a : ℤ) (x a : ℤ)) = -10 * QQ + 50 * mm - 36 * D := by
      have hterm : ∀ a ∈ L, p2 (x a : ℤ) (x a : ℤ)
          = -10 * (x a : ℤ) ^ 2 + 50 * (x a : ℤ) - 36 := by
        intro a ha
        rcases hx123 a ha with h | h | h <;> rw [h] <;> norm_num [p2]
      rw [Finset.sum_congr rfl hterm, hDdef, hmmdef, hQQdef]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have h2ps : 2 * (ps 4 L x : ℤ)
        = 60 * D ^ 2 + 48 * D * QQ - 168 * D * mm + 36 * D + 7 * QQ ^ 2 - 58 * QQ * mm
          + 10 * QQ + 115 * mm ^ 2 - 50 * mm := by
      rw [h2ps_eq, htotal, hdiag]; ring
    have hb : 0 ≤ 4 * mm - 3 * D - QQ := by
      have hsum : (∑ a ∈ L, (4 * (x a : ℤ) - 3 - (x a : ℤ) ^ 2)) = 4 * mm - 3 * D - QQ := by
        rw [hDdef, hmmdef, hQQdef]
        simp only [Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [← hsum]
      refine Finset.sum_nonneg fun a ha => ?_
      rcases hx123 a ha with h | h | h <;> rw [h] <;> norm_num
    have hc : 0 ≤ 2 * D + QQ - 3 * mm := by
      have hsum : (∑ a ∈ L, ((x a : ℤ) ^ 2 - 3 * (x a : ℤ) + 2)) = 2 * D + QQ - 3 * mm := by
        rw [hDdef, hmmdef, hQQdef]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [← hsum]
      refine Finset.sum_nonneg fun a ha => ?_
      rcases hx123 a ha with h | h | h <;> rw [h] <;> norm_num
    have hDle : D ≤ mm := by
      rw [hDdef, hmmdef, ← Nat.cast_sum]
      have h : #L ≤ ∑ a ∈ L, x a := by
        calc #L = ∑ _a ∈ L, 1 := by simp
          _ ≤ ∑ a ∈ L, x a := Finset.sum_le_sum fun a ha => hx1 a ha
      exact_mod_cast h
    have hmD : mm ≤ 3 * D := by
      rw [hDdef, hmmdef, ← Nat.cast_sum]
      have h : ∑ a ∈ L, x a ≤ 3 * #L := by
        calc ∑ a ∈ L, x a ≤ ∑ _a ∈ L, 3 :=
              Finset.sum_le_sum fun a ha => hxσ a ha
          _ = 3 * #L := by simp [Finset.sum_const, mul_comm]
      have hZ : ((∑ a ∈ L, x a : ℕ) : ℤ) ≤ ((3 * #L : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at hZ ⊢; linarith
    have hQ : mm ≤ QQ := by
      rw [hmmdef, hQQdef]
      refine Finset.sum_le_sum fun a ha => ?_
      have h1 : (1 : ℤ) ≤ (x a : ℤ) := by exact_mod_cast hx1 a ha
      nlinarith only [sq_nonneg ((x a : ℤ) - 1), h1]
    have harith := arith_r4 (K : ℤ) D mm QQ (by exact_mod_cast hK)
      (by linear_combination hmZ) hb hc hDle hmD hQ
    push_cast
    nlinarith only [h2ps, harith]
  · have hps_le : (ps r L x : ℤ)
        ≤ 2 * ((D - 2) * QQ + mm ^ 2 - (D - 1) * mm) := by
      have h := unc_id L x
      rw [hDdef, hmmdef, hQQdef]
      rw [← h]
      unfold ps
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      by_cases hab : a = b
      · simp [hab]
      · rw [ite_eq_right hab, ite_eq_right hab]
        have hwle : w r (x a) (x b) ≤ (x a + x b) * (x a + x b - 1) := min_le_right _ _
        have hpos : 1 ≤ x a + x b := by have := hx1 a ha; omega
        have hcast : ((w r (x a) (x b) : ℕ) : ℤ)
            ≤ (((x a + x b) * (x a + x b - 1) : ℕ) : ℤ) := by exact_mod_cast hwle
        refine le_trans hcast (le_of_eq ?_)
        push_cast [Nat.cast_sub hpos]; ring
    have hQbound : QQ ≤ ((σ : ℤ) + 1) * mm - σ * D := by
      have hnonneg : 0 ≤ ∑ a ∈ L, ((x a : ℤ) - 1) * ((σ : ℤ) - (x a : ℤ)) := by
        refine Finset.sum_nonneg fun a ha => ?_
        have h1 : (1 : ℤ) ≤ (x a : ℤ) := by exact_mod_cast hx1 a ha
        have h2 : (x a : ℤ) ≤ (σ : ℤ) := by exact_mod_cast hxσ a ha
        exact mul_nonneg (by omega) (by omega)
      have hsum : (∑ a ∈ L, ((x a : ℤ) - 1) * ((σ : ℤ) - (x a : ℤ)))
          = -QQ + ((σ : ℤ) + 1) * mm - σ * D := by
        have hterm : ∀ a ∈ L, ((x a : ℤ) - 1) * ((σ : ℤ) - (x a : ℤ))
            = -((x a : ℤ) ^ 2) + ((σ : ℤ) + 1) * (x a : ℤ) - σ :=
          fun a _ => by ring
        rw [Finset.sum_congr rfl hterm, hDdef, hmmdef, hQQdef]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib]
        ring
      omega
    have hmmσ : mm ≤ σ * D := by
      rw [hDdef, hmmdef, ← Nat.cast_sum]
      have h : ∑ a ∈ L, x a ≤ σ * #L := by
        calc ∑ a ∈ L, x a ≤ ∑ _a ∈ L, σ :=
              Finset.sum_le_sum fun a ha => hxσ a ha
          _ = σ * #L := by simp [Finset.sum_const, mul_comm]
      have hZ : ((∑ a ∈ L, x a : ℕ) : ℤ) ≤ ((σ * #L : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at hZ ⊢; linarith
    have hD2 : (2 : ℤ) ≤ D := by
      by_contra hlt
      push Not at hlt
      have hσD : (σ : ℤ) * D ≤ σ := by
        have hσ0 : (0 : ℤ) ≤ σ := by exact_mod_cast Nat.zero_le σ
        have hD1 : D ≤ 1 := by omega
        nlinarith only [mul_le_mul_of_nonneg_left hD1 hσ0]
      have hKr : (r : ℤ) ≤ (K : ℤ) * r := by
        have hr0 : (0 : ℤ) ≤ r := by exact_mod_cast Nat.zero_le r
        have hKZ : (1 : ℤ) ≤ K := by exact_mod_cast hK
        nlinarith only [mul_nonneg (show (0 : ℤ) ≤ (K : ℤ) - 1 by omega) hr0]
      have hrZ : (4 : ℤ) ≤ r := by exact_mod_cast hr
      omega
    have hF : (ps r L x : ℤ)
        ≤ 2 * (-(σ : ℤ) * D ^ 2 + σ * (mm + 2) * D + mm ^ 2 - (2 * σ + 1) * mm) := by
      have hmul : (D - 2) * QQ ≤ (D - 2) * (((σ : ℤ) + 1) * mm - σ * D) :=
        mul_le_mul_of_nonneg_left hQbound (by omega)
      nlinarith only [hps_le, hmul]
    have harith := arith_gen (r : ℤ) (σ : ℤ) (K : ℤ) D
      (by exact_mod_cast hr) (by exact_mod_cast hσ1) (by exact_mod_cast hσ)
      (by exact_mod_cast hK)
      (by intro h; apply hbadcase; constructor; exact_mod_cast h.1; exact_mod_cast h.2)
    rw [← hmZ] at harith
    nlinarith only [hF, harith]

lemma ps_filter {α : Type} [DecidableEq α] (r : ℕ) (L : Finset α) (x : α → ℕ)
    (P : α → Prop) [DecidablePred P] :
    ps r (L.filter P) x
    = ∑ a ∈ L, ∑ b ∈ L, if a ≠ b ∧ P a ∧ P b then w r (x a) (x b) else 0 := by
  unfold ps
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : P a
  · rw [ite_eq_left ha, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : P b
    · rw [ite_eq_left hb]
      by_cases hab : a = b <;> simp [hab, ha, hb]
    · rw [ite_eq_right hb]; simp [hb]
  · rw [ite_eq_right ha]
    exact (Finset.sum_eq_zero fun b _ => by simp [ha]).symm

open B_3970
section Plane
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem plane_aux : ∀ m : ℕ, ∀ {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)
    {r K σ : ℕ}, 4 ≤ r → σ < r → Fintype.card I = m → m = K * r + σ
    → m + 2 ≤ 2 * Fintype.card F
    → #(univ.filter fun p => r ≤ OddLoss.mu D Cv p) ≤ K * Fintype.card F := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
    intro I _ D Cv r K σ hr hσ hcard hm hmq
    by_cases hK0 : K = 0
    · subst hK0
      simp only [zero_mul, zero_add] at hm
      have hmu_le : ∀ p : F × F, OddLoss.mu D Cv p ≤ m := by
        intro p
        unfold OddLoss.mu
        calc #(univ.filter fun i => OddLoss.pr (D i) p = Cv i) ≤ #univ :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = m := by rw [Finset.card_univ, hcard]
      have hempty : (univ.filter fun p => r ≤ OddLoss.mu D Cv p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _
        have h1 := hmu_le p
        omega
      rw [hempty]; simp
    · have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK0
      set L : Finset (Option F × F) := univ.image fun i => (D i, Cv i) with hLdef
      set x : Option F × F → ℕ := fun ℓ => OddLoss.ml D Cv ℓ.1 ℓ.2 with hxdef
      have hx_eq : ∀ ℓ : Option F × F,
          x ℓ = #(univ.filter fun i => (D i, Cv i) = ℓ) := by
        intro ℓ
        rw [hxdef]
        unfold OddLoss.ml
        congr 1
      have hx1 : ∀ ℓ ∈ L, 1 ≤ x ℓ := by
        intro ℓ hℓ
        rw [hLdef] at hℓ
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hℓ
        rw [hx_eq]
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      have hsumx : ∑ ℓ ∈ L, x ℓ = m := by
        have h := Finset.card_eq_sum_card_image (fun i => (D i, Cv i)) (univ : Finset I)
        rw [Finset.card_univ, hcard, ← hLdef] at h
        rw [h]
        exact Finset.sum_congr rfl fun ℓ _ => hx_eq ℓ
      have hmu : ∀ p : F × F, OddLoss.mu D Cv p
          = ∑ ℓ ∈ L, if OddLoss.pr ℓ.1 p = ℓ.2 then x ℓ else 0 := by
        intro p
        unfold OddLoss.mu
        have h := Finset.card_eq_sum_card_fiberwise
          (s := univ.filter fun i => OddLoss.pr (D i) p = Cv i) (t := L)
          (f := fun i => (D i, Cv i))
          (by intro i _
              rw [hLdef]
              exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        rw [h]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        by_cases hℓp : OddLoss.pr ℓ.1 p = ℓ.2
        · rw [ite_eq_left hℓp, hx_eq]
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨-, hi⟩; exact hi
          · intro hi
            refine ⟨?_, hi⟩
            have h1 := congrArg Prod.fst hi
            have h2 := congrArg Prod.snd hi
            simp only [] at h1 h2
            rw [h1, h2]; exact hℓp
        · rw [ite_eq_right hℓp]
          apply Finset.card_eq_zero.mpr
          rw [Finset.filter_eq_empty_iff]
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          intro hfi
          apply hℓp
          have h1 := congrArg Prod.fst hfi
          have h2 := congrArg Prod.snd hfi
          simp only [] at h1 h2
          rw [← h1, ← h2]; exact hi
      by_cases hheavy : ∃ ℓ ∈ L, σ < x ℓ
      · obtain ⟨ℓ, hℓL, hℓx⟩ := hheavy
        have hxpos : 1 ≤ x ℓ := hx1 ℓ hℓL
        have hxle : x ℓ ≤ m := by
          rw [← hsumx]
          exact Finset.single_le_sum (fun ℓ' _ => Nat.zero_le _) hℓL
        have hm'card : Fintype.card {i : I // (D i, Cv i) ≠ ℓ} = m - x ℓ := by
          have h1 : Fintype.card {i : I // (D i, Cv i) = ℓ} = x ℓ := by
            rw [Fintype.card_subtype]; exact (hx_eq ℓ).symm
          have h2 := Fintype.card_subtype_compl (fun i : I => (D i, Cv i) = ℓ)
          rw [hcard, h1] at h2
          exact h2
        have hm'lt : Fintype.card {i : I // (D i, Cv i) ≠ ℓ} < m := by omega
        set K' : ℕ := Fintype.card {i : I // (D i, Cv i) ≠ ℓ} / r with hK'def
        set σ' : ℕ := Fintype.card {i : I // (D i, Cv i) ≠ ℓ} % r with hσ'def
        have hσ' : σ' < r := Nat.mod_lt _ (by omega)
        have hm'eq : Fintype.card {i : I // (D i, Cv i) ≠ ℓ} = K' * r + σ' := by
          rw [hK'def, hσ'def, mul_comm]
          exact (Nat.div_add_mod _ _).symm
        have hK'lt : K' < K := by
          by_contra hle
          push Not at hle
          have h1 : K * r ≤ K' * r := Nat.mul_le_mul_right r hle
          omega
        have hIH := IH (Fintype.card {i : I // (D i, Cv i) ≠ ℓ}) hm'lt (fun j : {i : I // (D i, Cv i) ≠ ℓ} => D j.1) (fun j : {i : I // (D i, Cv i) ≠ ℓ} => Cv j.1)
          hr hσ' rfl hm'eq (by omega)
        set H : Finset (F × F) := univ.filter fun p => r ≤ OddLoss.mu D Cv p with hHdef
        have hsplitH : #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)
            + #(H.filter fun p => ¬ OddLoss.pr ℓ.1 p = ℓ.2) = #H :=
          Finset.card_filter_add_card_filter_not (fun p => OddLoss.pr ℓ.1 p = ℓ.2)
        have hon : #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2) ≤ Fintype.card F := by
          calc #(H.filter fun p => OddLoss.pr ℓ.1 p = ℓ.2)
              ≤ #(OddLoss.fib ℓ.1 ℓ.2) :=
                Finset.card_le_card fun p hp => by
                  simp only [Finset.mem_filter] at hp
                  rw [OddLoss.mem_fib]; exact hp.2
            _ = Fintype.card F := OddLoss.card_fib _ _
        have hoff : #(H.filter fun p => ¬ OddLoss.pr ℓ.1 p = ℓ.2)
            ≤ K' * Fintype.card F := by
          refine le_trans (Finset.card_le_card ?_) hIH
          intro p hp
          simp only [hHdef, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨hhigh, hoffp⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmu_eq : OddLoss.mu (fun j : {i : I // (D i, Cv i) ≠ ℓ} => D j.1) (fun j : {i : I // (D i, Cv i) ≠ ℓ} => Cv j.1) p
              = OddLoss.mu D Cv p := by
            unfold OddLoss.mu
            have h1 : #(univ.filter fun j : {i : I // (D i, Cv i) ≠ ℓ} => OddLoss.pr (D j.1) p = Cv j.1)
                = #(univ.filter fun i : I => (D i, Cv i) ≠ ℓ
                    ∧ OddLoss.pr (D i) p = Cv i) := by
              refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact ⟨j.2, hj⟩
              · intro j1 _ j2 _ h
                exact Subtype.ext h
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                exact ⟨⟨i, hi.1⟩, by simp [hi.2], rfl⟩
            rw [h1]
            congr 1
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨-, hpr⟩; exact hpr
            · intro hpr
              refine ⟨?_, hpr⟩
              intro hfi
              apply hoffp
              have h1 := congrArg Prod.fst hfi
              have h2 := congrArg Prod.snd hfi
              simp only [] at h1 h2
              rw [← h1, ← h2]; exact hpr
          rw [hmu_eq]; exact hhigh
        have hmul : (K' + 1) * Fintype.card F ≤ K * Fintype.card F :=
          Nat.mul_le_mul_right _ (by omega)
        have hexpand : (K' + 1) * Fintype.card F
            = K' * Fintype.card F + Fintype.card F := by ring
        show #H ≤ K * Fintype.card F
        omega
      · push Not at hheavy
        have hxσ : ∀ ℓ ∈ L, x ℓ ≤ σ := hheavy
        have hσ1 : 1 ≤ σ := by
          have hKr : 4 ≤ K * r := by
            calc 4 ≤ r := hr
              _ ≤ K * r := Nat.le_mul_of_pos_left r (by omega)
          have hmpos : 0 < m := by omega
          have hIpos : 0 < Fintype.card I := by omega
          obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp hIpos
          have hℓL : (D i, Cv i) ∈ L := by
            rw [hLdef]
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
          have h1 := hx1 _ hℓL
          have h2 := hxσ _ hℓL
          omega
        set H : Finset (F × F) := univ.filter fun p => r ≤ OddLoss.mu D Cv p with hHdef
        have hlower : ∑ _p ∈ H, 2 * r * (r - 1)
            ≤ ∑ p ∈ H, ps r (L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) x := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [hHdef, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ps_lower _ x (by omega) (fun ℓ hℓ => hx1 ℓ (Finset.mem_filter.mp hℓ).1)
            (fun ℓ hℓ => by
              have h1 := hxσ ℓ (Finset.mem_filter.mp hℓ).1
              omega) ?_
          have hsupport : ∑ ℓ ∈ L.filter (fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2), x ℓ
              = OddLoss.mu D Cv p := by
            rw [hmu p, Finset.sum_filter]
          omega
        have hdouble : ∑ p ∈ H, ps r (L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) x
            ≤ ps r L x := by
          have hrewrite : ∀ p : F × F,
              ps r (L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) x
              = ∑ a ∈ L, ∑ b ∈ L, if a ≠ b ∧ OddLoss.pr a.1 p = a.2
                  ∧ OddLoss.pr b.1 p = b.2 then w r (x a) (x b) else 0 :=
            fun p => ps_filter r L x _
          rw [Finset.sum_congr rfl fun p _ => hrewrite p]
          have hswap : (∑ p ∈ H, ∑ a ∈ L, ∑ b ∈ L,
                if a ≠ b ∧ OddLoss.pr a.1 p = a.2 ∧ OddLoss.pr b.1 p = b.2
                  then w r (x a) (x b) else 0)
              = ∑ a ∈ L, ∑ b ∈ L, ∑ p ∈ H,
                if a ≠ b ∧ OddLoss.pr a.1 p = a.2 ∧ OddLoss.pr b.1 p = b.2
                  then w r (x a) (x b) else 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
          rw [hswap]
          unfold ps
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          by_cases hab : a = b
          · subst hab; simp
          · rw [ite_eq_right hab]
            have hcard1 : #(H.filter fun p => a ≠ b ∧ OddLoss.pr a.1 p = a.2
                ∧ OddLoss.pr b.1 p = b.2) ≤ 1 := by
              rw [Finset.card_le_one]
              intro p hp p' hp'
              simp only [Finset.mem_filter] at hp hp'
              obtain ⟨-, -, hpa, hpb⟩ := hp
              obtain ⟨-, -, hp'a, hp'b⟩ := hp'
              by_contra hne
              have hsub_a : OddLoss.pr a.1 (p - p') = 0 := by
                have h := OddLoss.pr_sub a.1 p p'
                rw [hpa, hp'a] at h
                simpa using h.symm
              have hsub_b : OddLoss.pr b.1 (p - p') = 0 := by
                have h := OddLoss.pr_sub b.1 p p'
                rw [hpb, hp'b] at h
                simpa using h.symm
              have hdir_a : a.1 = OddLoss.dirOf (p - p') :=
                (OddLoss.pr_eq_zero_iff (sub_ne_zero.mpr hne) a.1).mp hsub_a
              have hdir_b : b.1 = OddLoss.dirOf (p - p') :=
                (OddLoss.pr_eq_zero_iff (sub_ne_zero.mpr hne) b.1).mp hsub_b
              have h1 : a.1 = b.1 := by rw [hdir_a, hdir_b]
              have h2 : a.2 = b.2 := by rw [← hpa, h1, hpb]
              exact hab (Prod.ext h1 h2)
            calc (∑ p ∈ H, if a ≠ b ∧ OddLoss.pr a.1 p = a.2
                    ∧ OddLoss.pr b.1 p = b.2 then w r (x a) (x b) else 0)
                = #(H.filter fun p => a ≠ b ∧ OddLoss.pr a.1 p = a.2
                    ∧ OddLoss.pr b.1 p = b.2) * w r (x a) (x b) := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
              _ ≤ 1 * w r (x a) (x b) := Nat.mul_le_mul_right _ hcard1
              _ = w r (x a) (x b) := one_mul _
        have hprof : ps r L x ≤ r * (r - 1) * (K * ((K * r + σ) + 2) + 1) :=
          profile L x hr hσ hK hσ1 hx1 hxσ (by rw [hsumx, hm])
        have hN : 2 * r * (r - 1) * #H
            ≤ r * (r - 1) * (K * ((K * r + σ) + 2) + 1) := by
          calc 2 * r * (r - 1) * #H = ∑ _p ∈ H, 2 * r * (r - 1) := by
                rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ p ∈ H, ps r (L.filter fun ℓ => OddLoss.pr ℓ.1 p = ℓ.2) x := hlower
            _ ≤ ps r L x := hdouble
            _ ≤ r * (r - 1) * (K * ((K * r + σ) + 2) + 1) := hprof
        have hcancel : 2 * #H ≤ K * ((K * r + σ) + 2) + 1 := by
          have hpos : 0 < r * (r - 1) := Nat.mul_pos (by omega) (by omega)
          refine le_of_mul_le_mul_left ?_ hpos
          calc r * (r - 1) * (2 * #H) = 2 * r * (r - 1) * #H := by ring
            _ ≤ r * (r - 1) * (K * ((K * r + σ) + 2) + 1) := hN
        have hKq : K * ((K * r + σ) + 2) ≤ 2 * (K * Fintype.card F) := by
          have hm2 : (K * r + σ) + 2 ≤ 2 * Fintype.card F := by omega
          calc K * ((K * r + σ) + 2) ≤ K * (2 * Fintype.card F) :=
                Nat.mul_le_mul_left K hm2
            _ = 2 * (K * Fintype.card F) := by ring
        show #H ≤ K * Fintype.card F
        omega

theorem plane_upper_k2 {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)
    {r K σ : ℕ} (hr : 4 ≤ r) (hσ : σ < r)
    (hm : Fintype.card I = K * r + σ)
    (hmq : Fintype.card I + 2 ≤ 2 * Fintype.card F) :
    #(univ.filter fun p => r ≤ OddLoss.mu D Cv p) ≤ K * Fintype.card F :=
  plane_aux (Fintype.card I) D Cv hr hσ rfl hm hmq

end Plane

end AffineK2

open Finset CoreDefinitions ProximityGap

-- Exact caError = K/q in the K>=2, r>=4 sub-band of #3970's open band
-- (t+1 = K*r+sigma, r = t+1-e, 1<=sigma<r, q<t+1, t+3<=2q, ell>=2;
-- no oddness needed). Limitations: r=3 not covered by this PR;
-- (r,sigma)=(3,2), K>=2 remains open.
theorem result {ι : Type} [Fintype ι] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (δf δi : NNReal) (ℓ : ℕ) (C : LinearCode ι F) (e t q : ℕ)
    (ε : ENNReal)
    (he : e = ⌊(δf : ℝ) * Fintype.card ι⌋₊) (ht : t = ⌊(δi : ℝ) * Fintype.card ι⌋₊)
    (hq : q = Fintype.card F)
    (hε : ε = caError (AffineSpaceGenerator F ℓ) (C : Set (ι → F)) δf δi)
    (hℓ : 2 ≤ ℓ) (hlt : e < t)
    (hd : (ℓ + 2) * e < Code.dist (C : Set (ι → F)))
    (hd2 : 2 * t + 2 ≤ Code.dist (C : Set (ι → F)))
    (K σ : ℕ) (_hK : 2 ≤ K) (hr : 4 ≤ t + 1 - e)
    (hm : t + 1 = K * (t + 1 - e) + σ) (hσ1 : 1 ≤ σ) (hσ : σ < t + 1 - e)
    (hqm : q < t + 1) (hmq : t + 3 ≤ 2 * q) :
    ε = (K : ENNReal) / (q : ENNReal) := by
  have R := B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.result
    δf δi ℓ C e t q ε he ht hq hε (by omega) hlt hd hd2
  obtain ⟨h1, h2, -, -, -, -⟩ := R
  have hqF : Fintype.card F = q := hq.symm
  have hqpos : 0 < q := hqF ▸ Fintype.card_pos
  have hdiv : (t + 1) / (t + 1 - e) = K := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have hexpand : (K + 1) * (t + 1 - e) = K * (t + 1 - e) + (t + 1 - e) := by ring
      omega
  have hKq : K < q := by
    by_contra h
    push Not at h
    have h1 : q * (t + 1 - e) ≤ K * (t + 1 - e) := Nat.mul_le_mul_right _ h
    have h2 : 4 * q ≤ q * (t + 1 - e) := by
      calc 4 * q = q * 4 := by ring
        _ ≤ q * (t + 1 - e) := Nat.mul_le_mul_left q hr
    omega
  have hmin : min ((t + 1) / (t + 1 - e)) q = K := by
    rw [hdiv]; exact min_eq_left (le_of_lt hKq)
  rw [hmin] at h2
  refine le_antisymm ?_ h2
  rw [h1]
  refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => ?_
  rw [← Nat.cast_pow]
  refine B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.nat_div_le
    _ _ _ _ (pow_pos hqpos ℓ) hqpos ?_
  obtain ⟨u, v, huv⟩ := B_3970.OddLoss.exists_uv' a ha (Or.inr (by
    rw [Fintype.card_fin, hqF]
    nlinarith only [hqm, hmq, sq_nonneg (q - 1)]))
  have hfb := B_3970.OddLoss.fibre_bound (r := t + 1 - e) (X := K * q) a b u v huv
    (fun D Cv => by
      have hplane := AffineK2.plane_upper_k2 (F := F) D Cv hr hσ
        (by rw [Fintype.card_fin]; exact hm)
        (by rw [Fintype.card_fin, hqF]; omega)
      rwa [hqF] at hplane)
  rw [hqF] at hfb
  refine Nat.le_of_mul_le_mul_right (a := _ * q) ?_ hqpos
  calc _ = _ * q ^ 2 := by ring
    _ ≤ K * q * q ^ ℓ := hfb
    _ = _ := by ring
