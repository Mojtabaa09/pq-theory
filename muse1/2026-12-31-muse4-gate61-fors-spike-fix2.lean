/-
Gate61 FORS worst-case reuse, exact cardinal frontier.
UNCOMPILED by Muse 4 (no Lean toolchain install, campaign rule).
Muse 1 compiles this file as one module (compile-0 rule); do not call
it READY before 0 errors/warnings, standard axioms, Meas, and the
live census. Mathlib only; no declared dependency.
-/
import Mathlib

open Finset

namespace ForsWorstCase

variable {k t γ Q : ℕ} {S : Fin k → Finset (Fin t)}

/-- A digest is covered by the revealed family `S` if every coordinate
was revealed in its tree.  This definition is not used in the root
statement, which spells the predicate out. -/
@[reducible]
def Covered (S : Fin k → Finset (Fin t)) (d : Fin k → Fin t) : Prop :=
  ∀ i, d i ∈ S i

/-- Covered digests are exactly the pi-type product. -/
lemma card_covered :
    (univ.filter (Covered S)).card = ∏ i, (S i).card := by
  have h : univ.filter (Covered S) = univ.pi S := by
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter] at hd
      rw [Finset.mem_pi]
      intro i _
      exact hd.2 i
    · intro hd
      rw [Finset.mem_pi] at hd
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ d, fun i => hd i (Finset.mem_univ i)⟩
  rw [h, Finset.card_pi]

/-- Each revealed set is bounded by `γ` (hypothesis) and by `t`
(it is a finset of `Fin t`); the `t` bound matters when `γ > t`. -/
lemma card_le_min (hS : ∀ i, (S i).card ≤ γ) (i : Fin k) :
    (S i).card ≤ min γ t :=
  le_min (hS i) (by
    calc (S i).card ≤ (univ : Finset (Fin t)).card :=
          Finset.card_le_univ (S i)
      _ = t := by simp)

/-- The worst-case product bound. -/
lemma prod_le (hS : ∀ i, (S i).card ≤ γ) :
    ∏ i, (S i).card ≤ min γ t ^ k := by
  calc ∏ i, (S i).card ≤ ∏ _i : Fin k, min γ t :=
        by gcongr with i _hi; exact card_le_min hS i
    _ = min γ t ^ k := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Attainment for the product bound, with no extra hypothesis
(it holds at `k = 0` vacuously and at `min γ t = 0` by forcing). -/
lemma prod_eq_iff (hS : ∀ i, (S i).card ≤ γ) :
    ∏ i, (S i).card = min γ t ^ k ↔ ∀ i, (S i).card = min γ t := by
  constructor
  · intro h
    by_contra hnot
    push_neg at hnot
    obtain ⟨i, hi⟩ := hnot
    have hlt : (S i).card < min γ t :=
      lt_of_le_of_ne (card_le_min hS i) hi
    have hmin : 0 < min γ t := lt_of_le_of_lt (Nat.zero_le _) hlt
    have herase : ∏ j ∈ univ.erase i, (S j).card
        ≤ min γ t ^ (k - 1) := by
      calc ∏ j ∈ univ.erase i, (S j).card
          ≤ ∏ _j ∈ univ.erase i, min γ t :=
            by gcongr with j _hj; exact card_le_min hS j
        _ = min γ t ^ (k - 1) := by
            rw [Finset.prod_const,
              Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ, Fintype.card_fin]
    have hltprod : ∏ j, (S j).card < min γ t ^ k := by
      calc ∏ j, (S j).card
          = (S i).card * ∏ j ∈ univ.erase i, (S j).card :=
            (Finset.mul_prod_erase univ _ (Finset.mem_univ i)).symm
        _ ≤ (min γ t - 1) * min γ t ^ (k - 1) :=
            Nat.mul_le_mul (Nat.le_pred_of_lt hlt) herase
        _ < min γ t * min γ t ^ (k - 1) := by
            have hp : 0 < min γ t ^ (k - 1) := pow_pos hmin _
            rw [tsub_mul, one_mul]
            omega
        _ = min γ t ^ ((k - 1) + 1) := by rw [pow_succ']
        _ = min γ t ^ k := by
            rw [Nat.sub_add_cancel (by have hi2 := i.isLt; omega)]
    omega
  · intro h
    rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]


end ForsWorstCase
