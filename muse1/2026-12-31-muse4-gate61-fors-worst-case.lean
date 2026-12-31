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
    simp [Covered]
  rw [h, card_pi]

/-- Each revealed set is bounded by `γ` (hypothesis) and by `t`
(it is a finset of `Fin t`); the `t` bound matters when `γ > t`. -/
lemma card_le_min (hS : ∀ i, (S i).card ≤ γ) (i : Fin k) :
    (S i).card ≤ min γ t :=
  le_min (hS i) (by
    have h := Finset.card_le_univ (S i)
    simpa using h)

/-- The worst-case product bound. -/
lemma prod_le (hS : ∀ i, (S i).card ≤ γ) :
    ∏ i, (S i).card ≤ min γ t ^ k := by
  calc ∏ i, (S i).card ≤ ∏ _i : Fin k, min γ t :=
        Finset.prod_le_prod₀ (fun i _ => zero_le _)
          (fun i _ => card_le_min hS i)
    _ = min γ t ^ k := by simp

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
    have hmin : 0 < min γ t := lt_of_le_of_lt (zero_le _) hlt
    have hk : 0 < k := by
      have hi2 := i.isLt
      omega
    have herase : ∏ j ∈ univ.erase i, (S j).card
        ≤ min γ t ^ (k - 1) := by
      calc ∏ j ∈ univ.erase i, (S j).card
          ≤ ∏ _j ∈ univ.erase i, min γ t :=
            Finset.prod_le_prod₀ (fun j _ => zero_le _)
              (fun j _ => card_le_min hS j)
        _ = min γ t ^ (k - 1) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
    have hltprod : ∏ j, (S j).card < min γ t ^ k := by
      calc ∏ j, (S j).card
          = (S i).card * ∏ j ∈ univ.erase i, (S j).card :=
            (Finset.mul_prod_erase univ _ (Finset.mem_univ i)).symm
        _ ≤ (min γ t - 1) * min γ t ^ (k - 1) :=
            Nat.mul_le_mul (Nat.le_pred_of_lt hlt) herase
        _ < min γ t * min γ t ^ (k - 1) :=
            mul_lt_mul_of_pos_right (by omega) (pow_pos hmin _)
        _ = min γ t ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega]
            rw [pow_succ']
    omega
  · intro h
    simp [h]

/-- Uncovered digests number `t ^ k - ∏ i, (S i).card`. -/
lemma card_not_covered :
    (univ.filter (fun d : Fin k → Fin t => ¬Covered S d)).card
      = t ^ k - ∏ i, (S i).card := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k → Fin t))) (Covered S)
  have htotal : (univ : Finset (Fin k → Fin t)).card = t ^ k := by simp
  rw [card_covered, htotal] at hsum
  omega

/-- Exact `Q`-tuple count: tuples with at least one covered digest
are all tuples minus all-uncovered tuples. -/
lemma card_q_tuples :
    (univ.filter (fun d : Fin Q → (Fin k → Fin t) =>
      ∃ j, Covered S (d j))).card
      = t ^ (k * Q) - (t ^ k - ∏ i, (S i).card) ^ Q := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin Q → (Fin k → Fin t))))
    (fun d : Fin Q → (Fin k → Fin t) => ∃ j, Covered S (d j))
  have hnot :
      (univ.filter (fun d : Fin Q → (Fin k → Fin t) =>
        ¬∃ j, Covered S (d j))).card
        = (t ^ k - ∏ i, (S i).card) ^ Q := by
    have hfilter :
        univ.filter (fun d : Fin Q → (Fin k → Fin t) =>
            ¬∃ j, Covered S (d j))
          = univ.pi (fun _ =>
              univ.filter (fun d : Fin k → Fin t => ¬Covered S d)) := by
      ext d
      simp [Covered]
    rw [hfilter, card_pi]
    simp [card_not_covered]
  have htotal :
      (univ : Finset (Fin Q → (Fin k → Fin t))).card = t ^ (k * Q) := by
    simp [pow_mul]
  omega

/-- The `Q`-fold worst-case bound, from the product bound by
antitonicity of subtraction and monotonicity of `· ^ Q`. -/
lemma q_le (hS : ∀ i, (S i).card ≤ γ) :
    t ^ (k * Q) - (t ^ k - ∏ i, (S i).card) ^ Q
      ≤ t ^ (k * Q) - (t ^ k - min γ t ^ k) ^ Q :=
  Nat.sub_le_sub_left
    (Nat.pow_le_pow_left
      (Nat.sub_le_sub_left (prod_le hS) (t ^ k)) Q) _

/-- `Q`-fold attainment needs `1 ≤ Q`: at `Q = 0` both sides are `0`
for every `S`, so the iff is false without it. -/
lemma q_eq_iff (hS : ∀ i, (S i).card ≤ γ) (hQ : 1 ≤ Q) :
    t ^ (k * Q) - (t ^ k - ∏ i, (S i).card) ^ Q
        = t ^ (k * Q) - (t ^ k - min γ t ^ k) ^ Q
      ↔ ∀ i, (S i).card = min γ t := by
  constructor
  · intro h
    have ha : ∏ i, (S i).card ≤ min γ t ^ k := prod_le hS
    have hb : min γ t ^ k ≤ t ^ k :=
      Nat.pow_le_pow_left (min_le_right γ t) k
    have hXle : (t ^ k - ∏ i, (S i).card) ^ Q ≤ t ^ (k * Q) := by
      calc (t ^ k - ∏ i, (S i).card) ^ Q ≤ (t ^ k) ^ Q :=
            Nat.pow_le_pow_left (Nat.sub_le _ _) Q
        _ = t ^ (k * Q) := by rw [← pow_mul]
    have hYle : (t ^ k - min γ t ^ k) ^ Q ≤ t ^ (k * Q) := by
      calc (t ^ k - min γ t ^ k) ^ Q ≤ (t ^ k) ^ Q :=
            Nat.pow_le_pow_left (Nat.sub_le _ _) Q
        _ = t ^ (k * Q) := by rw [← pow_mul]
    have hpow : (t ^ k - ∏ i, (S i).card) ^ Q
        = (t ^ k - min γ t ^ k) ^ Q := by omega
    have hprod : ∏ i, (S i).card = min γ t ^ k := by
      by_contra hne
      have hlt : ∏ i, (S i).card < min γ t ^ k :=
        lt_of_le_of_ne ha hne
      have hbase : t ^ k - min γ t ^ k < t ^ k - ∏ i, (S i).card := by
        omega
      have hstrict : (t ^ k - min γ t ^ k) ^ Q
          < (t ^ k - ∏ i, (S i).card) ^ Q :=
        Nat.pow_lt_pow_left hbase (by omega)
      omega
    exact (prod_eq_iff hS).mp hprod
  · intro hall
    have hprod : ∏ i, (S i).card = min γ t ^ k :=
      (prod_eq_iff hS).mpr hall
    rw [hprod]

/-- The bound is attained: reveal `min γ t` distinct leaves in
every tree. -/
lemma exists_attaining :
    ∃ S' : Fin k → Finset (Fin t),
      (∀ i, (S' i).card ≤ γ) ∧ (∀ i, (S' i).card = min γ t) ∧
        (univ.filter (Covered S')).card = min γ t ^ k := by
  refine ⟨fun _ => univ.map (Fin.castLEEmb (min_le_right γ t)),
    ?_, ?_, ?_⟩
  · intro i
    have hcard :
        (univ.map (Fin.castLEEmb (min_le_right γ t))).card
          = min γ t := by simp
    rw [hcard]
    exact min_le_left γ t
  · intro i
    simp
  · rw [card_covered]
    simp

/-- Root: exact worst-case FORS-reuse frontier over revealed
configurations, composed with `Q` grinding trials, in the exact
gate61 framing.  The covered predicate is spelled out, so the
statement mentions no definition from this file.  Clause (4) uses
the `Q = 0` disjunct: at `Q = 0` both sides are `0` for every `S`.
Dividing the cardinal bounds by `t ^ k` resp. `t ^ (k * Q)` (for
`t ≥ 1`) gives the covered fraction `≤ (min γ t / t) ^ k` and the
`Q`-trial success fraction `≤ 1 - (1 - (min γ t / t) ^ k) ^ Q`. -/
theorem fors_worst_case_reuse (k t γ Q : ℕ)
    (S : Fin k → Finset (Fin t)) (hS : ∀ i, (S i).card ≤ γ) :
    (univ.filter (fun d : Fin k → Fin t => ∀ i, d i ∈ S i)).card
        = ∏ i, (S i).card
    ∧ ∏ i, (S i).card ≤ min γ t ^ k
    ∧ (univ.filter (fun d : Fin Q → (Fin k → Fin t) =>
          ∃ j, ∀ i, d j i ∈ S i)).card
        = t ^ (k * Q) - (t ^ k - ∏ i, (S i).card) ^ Q
    ∧ t ^ (k * Q) - (t ^ k - ∏ i, (S i).card) ^ Q
        ≤ t ^ (k * Q) - (t ^ k - min γ t ^ k) ^ Q
    ∧ (∏ i, (S i).card = min γ t ^ k ↔ ∀ i, (S i).card = min γ t)
    ∧ (t ^ (k * Q) - (t ^ k - ∏ i, (S i).card) ^ Q
          = t ^ (k * Q) - (t ^ k - min γ t ^ k) ^ Q
        ↔ Q = 0 ∨ ∀ i, (S i).card = min γ t)
    ∧ ∃ S₀ : Fin k → Finset (Fin t),
        (∀ i, (S₀ i).card ≤ γ) ∧ ∏ i, (S₀ i).card = min γ t ^ k := by
  refine ⟨card_covered, prod_le hS, card_q_tuples, q_le hS,
    prod_eq_iff hS, ?_, ?_⟩
  · by_cases hQ : Q = 0
    · subst hQ
      simp
    · have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr hQ
      constructor
      · intro h
        exact Or.inr ((q_eq_iff hS hQ1).mp h)
      · intro h
        rcases h with h | h
        · exact absurd h hQ
        · exact (q_eq_iff hS hQ1).mpr h
  · obtain ⟨S₀, hle, hcard, -⟩ := exists_attaining (k := k) (t := t) (γ := γ)
    exact ⟨S₀, hle, (prod_eq_iff hle).mpr hcard⟩

end ForsWorstCase
