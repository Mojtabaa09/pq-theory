import Mathlib.Tactic

namespace GpvArith

/-- The product `∏ j ∈ range n, (1 - (d + j) / S)`. -/
noncomputable def P (S : ℝ) (d n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - ((d : ℝ) + (j : ℝ)) / S)

/-- The mixture `P d n + (1 - P d n) / R`. -/
noncomputable def g (S R : ℝ) (d n : ℕ) : ℝ :=
  P S d n + (1 - P S d n) / R

/-- Each factor of `P S d n` is nonnegative when `d + n ≤ S` and `S > 0`. -/
theorem factor_nonneg {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) {j : ℕ} (hj : j ∈ Finset.range n) :
    0 ≤ 1 - ((d : ℝ) + (j : ℝ)) / S := by
  have hjle : (j : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
  have hle : (d : ℝ) + (j : ℝ) ≤ S := by linarith
  have hdiv : ((d : ℝ) + (j : ℝ)) / S ≤ 1 := (div_le_one hS).mpr hle
  linarith

/-- `0 ≤ P S d n` when `d + n ≤ S` and `S > 0`. -/
theorem P_nonneg {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) :
    0 ≤ P S d n := by
  unfold P
  exact Finset.prod_nonneg fun j hj => factor_nonneg hS hdn hj

/-- `P S d n ≤ 1` when `d + n ≤ S` and `S > 0`. -/
theorem P_le_one {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) :
    P S d n ≤ 1 := by
  unfold P
  refine Finset.prod_le_one₀ (fun j hj => factor_nonneg hS hdn hj) fun j _ => ?_
  have hdiv : 0 ≤ ((d : ℝ) + (j : ℝ)) / S :=
    div_nonneg (by positivity) hS.le
  linarith

/-- `0 ≤ P S d n ≤ 1` when `d + n ≤ S` and `S > 0`. -/
theorem P_mem_Icc {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) :
    P S d n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P_nonneg hS hdn, P_le_one hS hdn⟩

/-- Shift identity: `P S d (n + 1) = (1 - d / S) * P S (d + 1) n`. -/
theorem P_succ (S : ℝ) (d n : ℕ) :
    P S d (n + 1) = (1 - (d : ℝ) / S) * P S (d + 1) n := by
  unfold P
  rw [Finset.prod_range_succ']
  have hprod :
      (∏ j ∈ Finset.range n, (1 - ((d : ℝ) + ((j + 1 : ℕ) : ℝ)) / S))
        = ∏ j ∈ Finset.range n, (1 - (((d + 1 : ℕ) : ℝ) + (j : ℝ)) / S) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hprod]
  push_cast
  ring

/-- Main step inequality. The hypotheses `d + n ≤ S` and `0 ≤ x` are part of
the stated interface; the algebra only needs `x ≤ 1` together with the shift
identity. -/
theorem g_step_le {S R x : ℝ} (hS : 0 < S) (hR : 1 ≤ R) (d n : ℕ)
    (_hdn : (d : ℝ) + (n : ℝ) ≤ S) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - (d : ℝ) / S) * g S R (d + 1) n + ((d : ℝ) / S) * (1 / R) * x
      ≤ g S R d (n + 1) := by
  have hRpos : 0 < R := by linarith
  have hSne : S ≠ 0 := ne_of_gt hS
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hcoef : 0 ≤ (d : ℝ) / (S * R) :=
    div_nonneg (Nat.cast_nonneg d) (mul_nonneg hS.le hRpos.le)
  have hdiff :
      g S R d (n + 1)
        - ((1 - (d : ℝ) / S) * g S R (d + 1) n + ((d : ℝ) / S) * (1 / R) * x)
        = ((d : ℝ) / (S * R)) * (1 - x) := by
    unfold g
    rw [P_succ]
    field_simp [hSne, hRne]
    ring
  have hnonneg : 0 ≤ ((d : ℝ) / (S * R)) * (1 - x) :=
    mul_nonneg hcoef (by linarith)
  linarith

end GpvArith
