/-
DRAFT ONLY (2026-12-29, Muse 4), UNCOMPILED: ℂ port of spike/Spike.lean
§4-5 per assembly/FINDINGS.md port plan.  Δ/C1/H1/P abstract ℂ
(caller instantiates Δ = Δ_{k+1} combo, P = p1 for k≡3, C1/H1 ℕ casts),
so field_simp/ring never see Complex.I.  Conclusions = Assembly.lean hS
shapes (k≡1 split by Tr 1 = 0/1; Tr 1 → (-1)^r is caller's, gap 1).
Inputs are hypotheses only: N_{k+1} values (Muse 1, INTERFACE §3a) and
§1-3 t-counts (Muse 3) as hcount_k0/k1/k2/k3, types = spike
count_k0/k1/k2/k3 conclusions verbatim.  No placeholder proofs.
-/
import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.Finite.Basic

open Finset

namespace GapTwoSecondLevel.SEval

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

-- qc expands to Assembly's (q : ℂ), q = Fintype.card F (not a def).
local notation "qc" => ((Fintype.card F : ℕ) : ℂ)

/-! ## 4. Splitting `S` by class, and the pure algebra (ℂ) -/

lemma sum_two_class {N : F → F → ℂ} {a b : F} {P : F → Prop} [DecidablePred P] {V1 V0 : ℂ}
    (hN : ∀ t : F, N (a + t) (b + a * t + t ^ 2) = if P t then V1 else V0) :
    (∑ t, N (a + t) (b + a * t + t ^ 2)) = ((univ.filter P).card : ℂ) * V1
        + (qc - ((univ.filter P).card : ℂ)) * V0 := by
  have hite : (∑ t, (if P t then (V1 - V0) else 0))
      = ((univ.filter P).card : ℂ) * (V1 - V0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpoint : ∀ t : F, N (a + t) (b + a * t + t ^ 2)
      = V0 + (if P t then (V1 - V0) else 0) := by
    intro t; rw [hN t]; by_cases h : P t <;> simp [h]
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hite]
  ring

lemma sum_three_class {N : F → F → ℂ} {a b : F} {P Q : F → Prop}
    [DecidablePred P] [DecidablePred Q] {V0 V1 V2 : ℂ}
    (hdis : ∀ t : F, P t → ¬ Q t)
    (hN : ∀ t : F, N (a + t) (b + a * t + t ^ 2) = if P t then V0 else if Q t then V1 else V2) :
    (∑ t, N (a + t) (b + a * t + t ^ 2))
      = ((univ.filter P).card : ℂ) * V0 + ((univ.filter Q).card : ℂ) * V1
        + (qc - ((univ.filter P).card : ℂ) - ((univ.filter Q).card : ℂ)) * V2 := by
  have hite : ∀ (R : F → Prop) [DecidablePred R] (V : ℂ),
      (∑ t, (if R t then V else 0)) = ((univ.filter R).card : ℂ) * V := by
    intro R _ V
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpoint : ∀ t : F, N (a + t) (b + a * t + t ^ 2)
      = V2 + (if P t then (V0 - V2) else 0) + (if Q t then (V1 - V2) else 0) := by
    intro t
    rw [hN t]
    by_cases hP : P t
    · simp [hP, hdis t hP]
    · by_cases hQ : Q t <;> simp [hP, hQ]
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hite P, hite Q]
  ring

/-- k≡0,2 algebra (n = 1,2,0 resp. 1,q,0). -/
lemma S_algebra_odd_m {q C1 Δ S n : ℂ} (hq : q ≠ 0) (hS : S = n * ((C1 + (q - 1) * Δ) / q ^ 2)
      + (q - n) * ((C1 - Δ) / q ^ 2)) : q * S = C1 + (n - 1) * Δ := by
  rw [hS]; field_simp [hq]; ring

/-- k≡1 algebra: H1 cancels via n0+n1 = q-1; h2C for denom 2q. -/
lemma S_algebra_k1 {q C1 H1 Δ S n0 n1 : ℂ} (hq : q ≠ 0) (hn : n0 + n1 = q - 1)
    (hS : S = (C1 - (q - 1) * H1) / q ^ 2 + n0 * ((C1 + H1) / q ^ 2 + Δ / (2 * q))
      + n1 * ((C1 + H1) / q ^ 2 - Δ / (2 * q))) : 2 * q * S = 2 * C1 + (n0 - n1) * Δ := by
  have h2C : (2 : ℂ) ≠ 0 := by norm_num
  rw [hS]; field_simp [hq]
  -- coefficient as in spike (hand-cleared); confirm vs ring_nf form.
  linear_combination (2 * (C1 + H1) * q) * hn

/-- k≡3 algebra, b = 0 resp. b ≠ 0 (P = p_{k+1} raw). -/
lemma S_algebra_k3_b0 {q C1 H1 P S : ℂ} (hq : q ≠ 0)
    (hS : S = 1 * ((C1 + (q - 1) * H1 + (q ^ 2 - q) * P) / q ^ 2)
      + (q - 1) * ((C1 - H1) / q ^ 2)) : q * S = C1 + (q - 1) * P := by
  rw [hS]; field_simp [hq]; ring

lemma S_algebra_k3_bne {q C1 H1 P S : ℂ} (hq : q ≠ 0)
    (hS : S = 1 * ((C1 + (q - 1) * H1 - q * P) / q ^ 2) + (q - 1) * ((C1 - H1) / q ^ 2)) :
    q * S = C1 - P := by
  rw [hS]; field_simp [hq]; ring

/-! ## 5. Combined `S` evaluations (ℂ).  Count types verbatim spike
count_* conclusions.  Spike trace/sqrt hyps (hAS, hsqrt, hTr_add/sq,
hcard0/1) not repeated: inputs to Muse 3's counts, used by caller
discharging hcount_*; only hTr_mem used directly (k1 split).  h2 kept
only where §5 proof uses it (k3, k1). -/

variable {Tr : F → F} (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)

variable (hcount_k0 : ∀ a b : F,
    (a = 0 → (univ.filter (fun t => b + a * t + t ^ 2 = 0)).card = 1) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 0 → (univ.filter (fun t => b + a * t + t ^ 2 = 0)).card = 2) ∧
    (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 → (univ.filter (fun t => b + a * t + t ^ 2 = 0)).card = 0))

variable (hcount_k2 : ∀ a b : F, (a ≠ 0 →
      (univ.filter (fun t => b + a * t + t ^ 2 = (a + t) ^ 2)).card = 1) ∧ (a = 0 → b = 0 →
      (univ.filter (fun t => b + a * t + t ^ 2 = (a + t) ^ 2)).card = Fintype.card F) ∧
    (a = 0 → b ≠ 0 → (univ.filter (fun t => b + a * t + t ^ 2 = (a + t) ^ 2)).card = 0))

variable (hcount_k3 : ∀ a b : F, (univ.filter (fun t => a + t = 0)).card = 1 ∧
    b + a * a + a ^ 2 = b ∧ (univ.filter (fun t => a + t ≠ 0)).card = Fintype.card F - 1)

variable (hcount_k1 : ∀ a b : F, (b = a ^ 2 → Tr 1 = 0 → (univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card = Fintype.card F - 1 ∧
      (univ.filter (fun t => t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card = 0) ∧
    (b = a ^ 2 → Tr 1 = 1 → (univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card = 0 ∧ (univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card = Fintype.card F - 1) ∧
    (b ≠ a ^ 2 → Tr 1 = 0 → (univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card = Fintype.card F / 2 - 1 ∧
      (univ.filter (fun t => t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
          = Fintype.card F / 2) ∧ (b ≠ a ^ 2 → Tr 1 = 1 → (univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card = Fintype.card F / 2 ∧
      (univ.filter (fun t => t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
          = Fintype.card F / 2 - 1))

/-- k≡0, Δ := (2e+2di)*p1.  Assembly 1-3 hS. -/
theorem S_eval_k0 {N : F → F → ℂ} {C1 Δ : ℂ} (hq : qc ≠ 0)
    (hN1 : ∀ α : F, N α 0 = (C1 + (qc - 1) * Δ) / qc ^ 2)
    (hN0 : ∀ α β : F, β ≠ 0 → N α β = (C1 - Δ) / qc ^ 2)
    (a b : F) : (a = 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 + Δ) ∧
    (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 - Δ) := by
  have hS := sum_two_class (N := N) (a := a) (b := b)
    (P := fun t => b + a * t + t ^ 2 = 0)
    (V1 := (C1 + (qc - 1) * Δ) / qc ^ 2) (V0 := (C1 - Δ) / qc ^ 2) (by
      intro t
      by_cases h : b + a * t + t ^ 2 = 0
      · rw [if_pos h, h]; exact hN1 _
      · rw [if_neg h]; exact hN0 _ _ h)
  obtain ⟨hc1, hc2, hc0⟩ := hcount_k0 a b
  refine ⟨fun ha => ?_, fun ha htr => ?_, fun ha htr => ?_⟩
  · rw [hc1 ha] at hS
    have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
    simpa using this
  · rw [hc2 ha htr] at hS
    have hres := S_algebra_odd_m hq (n := 2) (by simpa using hS)
    have e : (2 : ℂ) - 1 = 1 := by norm_num
    rwa [e, one_mul] at hres
  · rw [hc0 ha htr] at hS
    have := S_algebra_odd_m hq (n := 0) (by simpa using hS)
    simpa using this

/-- k≡2, Δ := (2e-2di)*p1.  Assembly 6-8 hS. -/
theorem S_eval_k2 {N : F → F → ℂ} {C1 Δ : ℂ} (hq : qc ≠ 0)
    (hN1 : ∀ α : F, N α (α ^ 2) = (C1 + (qc - 1) * Δ) / qc ^ 2)
    (hN0 : ∀ α β : F, β ≠ α ^ 2 → N α β = (C1 - Δ) / qc ^ 2)
    (a b : F) : (a ≠ 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1) ∧
    (a = 0 → b = 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 + (qc - 1) * Δ) ∧
    (a = 0 → b ≠ 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 - Δ) := by
  have hS := sum_two_class (N := N) (a := a) (b := b)
    (P := fun t => b + a * t + t ^ 2 = (a + t) ^ 2)
    (V1 := (C1 + (qc - 1) * Δ) / qc ^ 2) (V0 := (C1 - Δ) / qc ^ 2) (by
      intro t
      by_cases h : b + a * t + t ^ 2 = (a + t) ^ 2
      · rw [if_pos h, h]; exact hN1 _
      · rw [if_neg h]; exact hN0 _ _ h)
  obtain ⟨hc1, hcq, hc0⟩ := hcount_k2 a b
  refine ⟨fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · rw [hc1 ha] at hS
    have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
    simpa using this
  · rw [hcq ha hb] at hS
    exact S_algebra_odd_m hq (n := qc) (by simpa using hS)
  · rw [hc0 ha hb] at hS
    have := S_algebra_odd_m hq (n := 0) (by simpa using hS)
    simpa using this

/-- k≡3, P := p1.  Assembly 9-10 hS. -/
theorem S_eval_k3 (h2 : (2 : F) = 0) {N : F → F → ℂ} {C1 H1 P : ℂ} (hq : qc ≠ 0)
    (hNW : ∀ α β : F, α ≠ 0 → N α β = (C1 - H1) / qc ^ 2)
    (hN00 : N 0 0 = (C1 + (qc - 1) * H1 + (qc ^ 2 - qc) * P) / qc ^ 2)
    (hN0β : ∀ β : F, β ≠ 0 → N 0 β = (C1 + (qc - 1) * H1 - qc * P) / qc ^ 2)
    (a b : F) : (b = 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 + (qc - 1) * P) ∧
    (b ≠ 0 → qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 - P) := by
  obtain ⟨hc1, hβa, -⟩ := hcount_k3 a b
  -- at the unique t with a + t = 0 (namely t = a), beta = b
  have hβ : ∀ t : F, a + t = 0 → b + a * t + t ^ 2 = b := by
    intro t ht
    have hta : t = a := by linear_combination ht - a * h2
    rw [hta]; exact hβa
  constructor
  · intro hb
    have hS := sum_two_class (N := N) (a := a) (b := b)
      (P := fun t : F => a + t = 0)
      (V1 := (C1 + (qc - 1) * H1 + (qc ^ 2 - qc) * P) / qc ^ 2)
      (V0 := (C1 - H1) / qc ^ 2) (by
        intro t
        by_cases h : a + t = 0
        · rw [if_pos h]; rw [h, hβ t h, hb]; exact hN00
        · rw [if_neg h]; exact hNW _ _ h)
    rw [hc1] at hS
    apply S_algebra_k3_b0 hq
    simpa using hS
  · intro hb
    have hS := sum_two_class (N := N) (a := a) (b := b)
      (P := fun t : F => a + t = 0)
      (V1 := (C1 + (qc - 1) * H1 - qc * P) / qc ^ 2)
      (V0 := (C1 - H1) / qc ^ 2) (by
        intro t
        by_cases h : a + t = 0
        · rw [if_pos h]; rw [h, hβ t h]; exact hN0β b hb
        · rw [if_neg h]; exact hNW _ _ h)
    rw [hc1] at hS
    apply S_algebra_k3_bne hq
    simpa using hS

/-- k≡1, Δ := 2*κ*p1; Tr 1 split, Assembly 4-5 after parity conv. -/
theorem S_eval_k1 (h2 : (2 : F) = 0) {N : F → F → ℂ} {C1 H1 Δ : ℂ} (hq : qc ≠ 0)
    (hq1 : 1 ≤ Fintype.card F)
    (hhalf : ((Fintype.card F / 2 : ℕ) : ℂ) = qc / 2)
    (hhalf1 : 1 ≤ Fintype.card F / 2)
    (hNα0 : ∀ β : F, N 0 β = (C1 - (qc - 1) * H1) / qc ^ 2)
    (hNplus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 → N α β = (C1 + H1) / qc ^ 2 + Δ / (2 * qc))
    (hNminus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 → N α β
      = (C1 + H1) / qc ^ 2 - Δ / (2 * qc))
    (a b : F) : (b = a ^ 2 → Tr 1 = 0 → 2 * qc * (∑ t, N (a + t) (b + a * t + t ^ 2))
        = 2 * C1 + (qc - 1) * Δ) ∧ (b = a ^ 2 → Tr 1 = 1 →
      2 * qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 - (qc - 1) * Δ) ∧
    (b ≠ a ^ 2 → Tr 1 = 0 → 2 * qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 - Δ) ∧
    (b ≠ a ^ 2 → Tr 1 = 1 → 2 * qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 + Δ) := by
  -- three-class split: alpha = 0 (one t), trace 0, trace 1
  have hS := sum_three_class (N := N) (a := a) (b := b)
    (P := fun t : F => a + t = 0)
    (Q := fun t : F => t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)
    (V0 := (C1 - (qc - 1) * H1) / qc ^ 2)
    (V1 := (C1 + H1) / qc ^ 2 + Δ / (2 * qc))
    (V2 := (C1 + H1) / qc ^ 2 - Δ / (2 * qc))
    (by
      intro t hP hQ
      apply hQ.1
      linear_combination hP - a * h2)
    (by
      intro t
      by_cases hP : a + t = 0
      · rw [if_pos hP]; rw [hP]; exact hNα0 _
      · have hta : t ≠ a := by
          intro h
          apply hP
          rw [h]
          linear_combination a * h2
        by_cases hQ : t ≠ a ∧
            Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0
        · rw [if_neg hP, if_pos hQ]
          exact hNplus _ _ hP hQ.2
        · have htr : Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1 := by
            rcases hTr_mem ((b + a * t + t ^ 2) / (a + t) ^ 2) with h | h
            · exact absurd ⟨hta, h⟩ hQ
            · exact h
          rw [if_neg hP, if_neg hQ]
          exact hNminus _ _ hP htr)
  obtain ⟨hcα, -, -⟩ := hcount_k3 a b
  rw [hcα] at hS
  -- hS now: S = A0 + n0 * Ap + (qc - 1 - n0) * Am up to casts;
  -- feed S_algebra_k1 with n1 := qc - 1 - n0 in each case.
  obtain ⟨hd0, hd1, hn0, hn1⟩ := hcount_k1 a b
  have key : ∀ n0 : ℂ,
      (∑ t, N (a + t) (b + a * t + t ^ 2)) = (C1 - (qc - 1) * H1) / qc ^ 2
          + n0 * ((C1 + H1) / qc ^ 2 + Δ / (2 * qc))
          + (qc - 1 - n0) * ((C1 + H1) / qc ^ 2 - Δ / (2 * qc))
      → 2 * qc * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 + (n0 - (qc - 1 - n0)) * Δ := by
    intro n0 hn0S
    exact S_algebra_k1 hq (by ring) hn0S
  refine ⟨fun hb hTr1 => ?_, fun hb hTr1 => ?_,
    fun hb hTr1 => ?_, fun hb hTr1 => ?_⟩
  · obtain ⟨hn0c, -⟩ := hd0 hb hTr1
    have hn0q : ((univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℂ)
        = qc - 1 := by
      rw [hn0c, Nat.cast_sub hq1, Nat.cast_one]
    rw [hn0q] at hS
    have := key (qc - 1) (by simpa using hS)
    have e : qc - 1 - (qc - 1 - (qc - 1)) = qc - 1 := by ring
    rwa [e] at this
  · obtain ⟨hn0c, -⟩ := hd1 hb hTr1
    rw [hn0c] at hS
    have := key 0 (by simpa using hS)
    have e : (0 : ℂ) - (qc - 1 - 0) = -(qc - 1) := by ring
    rw [e] at this
    linear_combination this
  · obtain ⟨hn0c, -⟩ := hn0 hb hTr1
    have hn0q : ((univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℂ)
        = qc / 2 - 1 := by
      rw [hn0c, Nat.cast_sub hhalf1, Nat.cast_one, hhalf]
    rw [hn0q] at hS
    have := key (qc / 2 - 1) (by simpa using hS)
    have e : qc / 2 - 1 - (qc - 1 - (qc / 2 - 1)) = -1 := by ring
    rw [e] at this
    linear_combination this
  · obtain ⟨hn0c, -⟩ := hn1 hb hTr1
    have hn0q : ((univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℂ)
        = qc / 2 := by
      rw [hn0c, hhalf]
    rw [hn0q] at hS
    have := key (qc / 2) (by simpa using hS)
    have e : qc / 2 - (qc - 1 - qc / 2) = 1 := by ring
    rwa [e, one_mul] at this

end GapTwoSecondLevel.SEval
