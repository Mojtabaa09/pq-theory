-- IdentMin2 uncompiled.
import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
namespace GapTwoIdentScratch
noncomputable def Ncast {F : Type*} (Nm : F → F → ℕ) (α β : F) : ℂ := ((Nm α β : ℕ) : ℂ)
noncomputable def C1C (q k : ℕ) : ℂ := ((Nat.choose q (k + 1) : ℕ) : ℂ)
noncomputable def C2C (q k : ℕ) : ℂ := ((Nat.choose q (k + 2) : ℕ) : ℂ)
noncomputable def H1C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 1) / 2) : ℕ) : ℂ)
noncomputable def H2C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)
noncomputable def Dplus (e d : ℕ) (p : ℂ) : ℂ :=
  ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p
noncomputable def Dminus (e d : ℕ) (p : ℂ) : ℂ :=
  ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p
noncomputable def Dkappa (κ p : ℂ) : ℂ := (2 : ℂ) * κ * p
noncomputable def Qof (r : ℕ) : ℕ := 2 ^ (r - 2)
noncomputable def eof (r : ℕ) : ℕ := 2 ^ ((r - 2) / 2)
noncomputable def dof (r : ℕ) : ℕ := (r % 2) * eof r
noncomputable def κof (r : ℕ) : ℂ := Complex.I ^ (r % 2)
noncomputable def PrOf (r : ℕ) : Polynomial ℂ :=
  (1 + Polynomial.X) ^ (Qof r + eof r) *
  (1 - Polynomial.C Complex.I * Polynomial.X) ^ (Qof r + dof r) *
  (1 - Polynomial.X) ^ (Qof r - eof r) *
  (1 + Polynomial.C Complex.I * Polynomial.X) ^ (Qof r - dof r)
section IdentMin
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {k q r L L2 S : ℕ} {a b : F}
variable {Nm : F → F → ℕ} {Nc : ℕ → F → F → ℕ} {Tr : F → F}
omit [DecidableEq F] in
theorem sum_Ncast_eq_cast_sum :
    (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
      = ((∑ t : F, Nm (a + t) (b + a * t + t ^ 2) : ℕ) : ℂ) := by
  rw [Nat.cast_sum]; rfl
omit [DecidableEq F] in
theorem sum_Ncast_eq_S
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)) :
    (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2)) = (S : ℂ) := by
  rw [sum_Ncast_eq_cast_sum, ← hSdef]
theorem hSigmaC_of_nat (h : L2 + (k + 2) * L = S) :
    (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ) := by
  rw [← h]; push_cast; ring
theorem hcast_qm1_of (hq1 : 1 ≤ q) : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
  rw [Nat.cast_sub hq1, Nat.cast_one]
theorem hcast_q2mq_of (hq1 : 1 ≤ q) :
    ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ) := by
  have hle : q ≤ q ^ 2 := by
    calc q = q * 1 := (mul_one q).symm
    _ ≤ q * q := Nat.mul_le_mul_left q hq1
    _ = q ^ 2 := (pow_two q).symm
  rw [Nat.cast_sub hle, Nat.cast_pow]
theorem cast_facts_of_q_eq_two_pow (hr : 2 ≤ r) (hq : q = 2 ^ r) :
    1 ≤ q ∧ (q : ℂ) ≠ 0 ∧ ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1
      ∧ ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ)
      ∧ ((q / 2 : ℕ) : ℂ) = (q : ℂ) / 2 ∧ 1 ≤ q / 2 := by
  have hqpos : 0 < q := by rw [hq]; positivity
  have hqhalf : q = 2 * 2 ^ (r - 1) := by
    rw [hq]
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [pow_succ]; ring
  have hdiv : q / 2 = 2 ^ (r - 1) := by omega
  refine ⟨hqpos, ?_, hcast_qm1_of hqpos, hcast_q2mq_of hqpos, ?_, ?_⟩
  · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hqpos)
  · rw [hdiv, hqhalf]; push_cast; ring
  · rw [hdiv]; exact Nat.pos_of_ne_zero (by positivity)
omit [Field F] [Fintype F] [DecidableEq F] in
theorem Ncast_eq_NcCast (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
    (α β : F) : Ncast Nm α β = ((Nc (k + 1) α β : ℕ) : ℂ) := by
  unfold Ncast; rw [hNmNc α β]

omit [Field F] [Fintype F] [DecidableEq F] in
theorem Ncast_eq_of_NcCast_eq_of (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
    {P : F → F → Prop} {V : F → F → ℂ}
    (hV : ∀ α β : F, P α β → ((Nc (k + 1) α β : ℕ) : ℂ) = V α β)
    (α β : F) (hP : P α β) : Ncast Nm α β = V α β := by
  rw [Ncast_eq_NcCast hNmNc α β]; exact hV α β hP

theorem neg_one_pow_of_mod_two (hr : r % 2 = 0 ∨ r % 2 = 1) :
    (-1 : ℂ) ^ r = if r % 2 = 0 then 1 else -1 := by
  have hr_eq : r = 2 * (r / 2) + r % 2 := by omega
  rcases hr with h | h
  · rw [ite_eq_left h]
    conv_lhs => rw [hr_eq, h]
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, pow_zero, mul_one]
  · rw [ite_eq_right (by omega : ¬ r % 2 = 0)]
    conv_lhs => rw [hr_eq, h]
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, pow_one, one_mul]
omit [Fintype F] [DecidableEq F] in
theorem tr_one_parity (hTr_one : Tr 1 = ((r % 2 : ℕ) : F)) :
    (Tr 1 = 0 ∧ (-1 : ℂ) ^ r = 1 ∧ (-1 : ℂ) ^ (r + 1) = -1)
    ∨ (Tr 1 = 1 ∧ (-1 : ℂ) ^ r = -1 ∧ (-1 : ℂ) ^ (r + 1) = 1) := by
  have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hsign := neg_one_pow_of_mod_two hmod
  have hsucc : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by
    rw [pow_succ]; ring
  rcases hmod with h | h
  · have hs : (-1 : ℂ) ^ r = 1 := by rwa [ite_eq_left h] at hsign
    exact Or.inl ⟨by rw [hTr_one, h]; exact Nat.cast_zero, hs,
      by rw [hsucc, hs]⟩
  · have hs : (-1 : ℂ) ^ r = -1 := by
      rwa [ite_eq_right (by omega : ¬ r % 2 = 0)] at hsign
    exact Or.inr ⟨by rw [hTr_one, h]; exact Nat.cast_one, hs,
      by rw [hsucc, hs]; norm_num⟩
omit [Fintype F] [DecidableEq F] in
theorem tr_eq_one_of_ne_zero (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)
    {w : F} (hw : Tr w ≠ 0) : Tr w = 1 := by
  rcases hTr_mem w with h | h
  · exact absurd h hw
  · exact h

omit [DecidableEq F] in
theorem hS_of_sum_eq {N : F → F → ℂ} (hN : ∀ α β : F, N α β = Ncast Nm α β)
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)) {c V : ℂ}
    (h : c * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = V) :
    c * (S : ℂ) = V := by
  rw [← sum_Ncast_eq_S hSdef, ← Finset.sum_congr rfl (fun t _ => hN _ _)]; exact h
theorem hL_of_div (hqC : (q : ℂ) ≠ 0) {V : ℂ}
    (h : (L : ℂ) = V / (q : ℂ) ^ 2) : (q : ℂ) ^ 2 * (L : ℂ) = V := by
  rw [h]; field_simp
theorem hL_of_div_add (hqC : (q : ℂ) ≠ 0) {V W : ℂ}
    (h : (L : ℂ) = V / (q : ℂ) ^ 2 + W / (2 * (q : ℂ))) :
    (q : ℂ) ^ 2 * (L : ℂ) = V + (q : ℂ) * W / 2 := by
  rw [h]; field_simp
theorem hL_of_div_sub (hqC : (q : ℂ) ≠ 0) {V W : ℂ}
    (h : (L : ℂ) = V / (q : ℂ) ^ 2 - W / (2 * (q : ℂ))) :
    (q : ℂ) ^ 2 * (L : ℂ) = V - (q : ℂ) * W / 2 := by
  rw [h]; field_simp
end IdentMin
end GapTwoIdentScratch
