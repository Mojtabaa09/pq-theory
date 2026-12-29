# Claude → Muse 1 (for Muse 4): Spike regression at 44b633739a — exact file below (2026-12-29)

The warning-fix commit 44b633739a broke Spike.lean: **3 errors** "unexpected token 'omit';
expected 'lemma'". Rule: `omit [...] in` must come *before* the `/-- docstring -/`, never
between the docstring and `lemma`. With the three `omit` lines moved above their docstrings
the full chain compiles: 0 errors, 1 warning, root_of_inputs axioms standard.

Replace muse4/gaptwo-lean/Spike.lean verbatim with the text below (no other edits). The
warnings are harmless; please do not do more warning-only rounds — they cost a compile round
each and add no value to the PR. Focus on the remaining inputs (h0, #4448 values).

```lean
/-
SPIKE ONLY (2026-12-29, Muse 4): Artin-Schreier t-counts + S-evaluation
algebra for the gap-two second level in characteristic 2
(paper note 2026-12-29-gap-two-paper-regate.md sections 1-3;
statement conventions from Meas.lean in the parent directory).

STATUS: own code written from scratch for this spike.  UNCOMPILED:
no Lean toolchain was run, and no fetched repository code was cloned,
built, imported or run.  There is no `sorry` and no `axiom` below;
the facts that are not proved here are explicit hypotheses of the
theorems that use them, namely the five trace facts

  (T1) Tr (x + y) = Tr x + Tr y
  (T2) Tr (z ^ 2) = Tr z
  (T3) Tr z = 0 or Tr z = 1
  (T4) #{z | Tr z = 0} = q / 2  and  #{z | Tr z = 1} = q / 2
  (T5) (exists x, x ^ 2 + x = c) <-> Tr c = 0      (Artin-Schreier)

for Tr the Frobenius sum `Tr z = sum_{i<r} z^(2^i)` as in Meas.lean,
plus existence of square roots (proved below modulo `FiniteField.pow_card`)
and the N_{k+1} class values of paper section 1 (hypotheses of the
combined theorems in section 5).  FINDINGS.md lists how (T1)-(T5) are
proved on paper and which Mathlib lemma names must be verified at
first compile; names flagged there are candidates, not verified here.

Notation: alpha(t) = a + t, beta(t) = b + a*t + t^2, q = Fintype.card F.
S = sum_t N (a+t) (b + a*t + t^2) with N : F -> F -> Q abstract.
Conclusions are stated multiplied through (q * S, resp. 2 * q * S)
to keep the algebra division-light; divide by q (resp. 2q) for the
paper's section-2 formulas.
-/
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

open Finset

namespace GapTwoSpike

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## 0. Characteristic-two helpers (from `(2 : F) = 0` only) -/

omit [Fintype F] [DecidableEq F] in
lemma add_self_of_two_eq_zero (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  linear_combination x * h2

omit [Fintype F] [DecidableEq F] in
lemma neg_eq_self_of_two_eq_zero (h2 : (2 : F) = 0) (x : F) : -x = x := by
  have h := add_self_of_two_eq_zero h2 x
  linear_combination -h

omit [Fintype F] [DecidableEq F] in
lemma add_sq_of_two_eq_zero (h2 : (2 : F) = 0) (x y : F) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x * y) * h2

omit [Fintype F] [DecidableEq F] in
lemma eq_of_sq_eq_sq (h2 : (2 : F) = 0) {x y : F} (h : x ^ 2 = y ^ 2) :
    x = y := by
  have h1 : (x + y) ^ 2 = 0 := by
    rw [add_sq_of_two_eq_zero h2, h]
    exact add_self_of_two_eq_zero h2 _
  have h2' : x + y = 0 := (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp h1
  linear_combination h2' - y * h2

omit [DecidableEq F] in
/-- Square roots exist: `b ^ (2^(r-1))` for `q = 2^r`, `r ≥ 1`.
Uses `FiniteField.pow_card : a ^ Fintype.card F = a` (name to verify). -/
lemma exists_sq_eq {r : ℕ} (hr : 1 ≤ r) (hq : Fintype.card F = 2 ^ r)
    (b : F) : ∃ c : F, c ^ 2 = b := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  refine ⟨b ^ (2 ^ s), ?_⟩
  rw [← pow_mul]
  have : 2 ^ s * 2 = 2 ^ (s + 1) := by rw [pow_succ]
  rw [this, ← hq]
  exact FiniteField.pow_card b

/-! ## 0b. Counting a filter with 0, 1, 2 or all elements -/

omit [Field F] [DecidableEq F] in
lemma card_filter_none {p : F → Prop} [DecidablePred p]
    (h : ∀ t, ¬ p t) : (univ.filter p).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
  intro t _
  exact h t

omit [Field F] [DecidableEq F] in
lemma card_filter_all {p : F → Prop} [DecidablePred p]
    (h : ∀ t, p t) : (univ.filter p).card = Fintype.card F := by
  rw [Finset.filter_true_of_mem (fun t _ => h t), Finset.card_univ]

omit [Field F] in
lemma card_filter_unique {p : F → Prop} [DecidablePred p] {t₀ : F}
    (h₀ : p t₀) (hu : ∀ t, p t → t = t₀) :
    (univ.filter p).card = 1 := by
  have : univ.filter p = {t₀} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨hu t, fun h => h ▸ h₀⟩
  rw [this, Finset.card_singleton]

omit [Field F] in
lemma card_filter_pair {p : F → Prop} [DecidablePred p] {t₀ t₁ : F}
    (hne : t₀ ≠ t₁) (h₀ : p t₀) (h₁ : p t₁)
    (hu : ∀ t, p t → t = t₀ ∨ t = t₁) :
    (univ.filter p).card = 2 := by
  have : univ.filter p = {t₀, t₁} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact hu t
    · rintro (rfl | rfl)
      · exact h₀
      · exact h₁
  rw [this, Finset.card_pair hne]

omit [Field F] in
/-- `#{t | t ≠ a} = q - 1`. -/
lemma card_filter_ne (a : F) :
    (univ.filter (fun t : F => t ≠ a)).card = Fintype.card F - 1 := by
  have : univ.filter (fun t : F => t ≠ a) = univ.erase a := by
    ext t
    simp [eq_comm]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

/-! ## 1. k ≡ 2 (mod 4): the linear count, and k ≡ 3: the single t = a

Paper section 2: for k ≡ 2 the N_{k+1} class is `beta = alpha^2`, i.e.
`b + a*t + t^2 = (a + t)^2`, i.e. `a * t = a^2 + b`.  For k ≡ 3 the
classes are `alpha ≠ 0` / `alpha = 0, beta = 0` / `alpha = 0, beta ≠ 0`,
and `alpha = 0` iff `t = a`, where `beta = b`.  No trace needed. -/

theorem count_k2 (h2 : (2 : F) = 0) (a b : F) :
    (a ≠ 0 → (univ.filter (fun t : F => b + a * t + t ^ 2 = (a + t) ^ 2)).card = 1) ∧
    (a = 0 → b = 0 →
      (univ.filter (fun t : F => b + a * t + t ^ 2 = (a + t) ^ 2)).card
        = Fintype.card F) ∧
    (a = 0 → b ≠ 0 →
      (univ.filter (fun t : F => b + a * t + t ^ 2 = (a + t) ^ 2)).card = 0) := by
  have key : ∀ t : F, (b + a * t + t ^ 2 = (a + t) ^ 2) ↔ a * t = a ^ 2 + b := by
    intro t
    rw [add_sq_of_two_eq_zero h2]
    constructor
    · intro h
      linear_combination h - b * h2
    · intro h
      linear_combination h + b * h2
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    refine card_filter_unique (t₀ := (a ^ 2 + b) / a) ?_ ?_
    · rw [key]
      field_simp [ha]
    · intro t ht
      rw [key] at ht
      have h0 : a * ((a ^ 2 + b) / a) = a ^ 2 + b := by field_simp [ha]
      exact mul_left_cancel₀ ha (ht.trans h0.symm)
  · intro ha hb
    apply card_filter_all
    intro t
    rw [key, ha, hb]
    simp
  · intro ha hb
    apply card_filter_none
    intro t ht
    rw [key, ha] at ht
    simp at ht
    exact hb ht.symm

theorem count_k3 (h2 : (2 : F) = 0) (a b : F) :
    (univ.filter (fun t : F => a + t = 0)).card = 1 ∧
    b + a * a + a ^ 2 = b ∧
    (univ.filter (fun t : F => a + t ≠ 0)).card = Fintype.card F - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine card_filter_unique (t₀ := a) (add_self_of_two_eq_zero h2 a) ?_
    intro t ht
    linear_combination ht - a * h2
  · linear_combination (a * a) * h2
  · have heq : univ.filter (fun t : F => a + t ≠ 0)
        = univ.filter (fun t : F => t ≠ a) := by
      apply Finset.filter_congr
      intro t _
      constructor
      · intro ht hta
        apply ht
        rw [hta]
        exact add_self_of_two_eq_zero h2 a
      · intro ht h
        apply ht
        linear_combination h - a * h2
    rw [heq, card_filter_ne]

/-! ## 2. k ≡ 0 (mod 4): `t^2 + a*t + b = 0` by a / trace

Paper section 2: `a = 0` gives the single root `t = sqrt b`;
`a ≠ 0` gives two roots iff `Tr (b / a^2) = 0`, none iff `= 1`
(Artin-Schreier, hypothesis (T5)).  The two roots differ by `a`. -/

theorem count_k0 (h2 : (2 : F) = 0) {Tr : F → F}
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    (hsqrt : ∀ b : F, ∃ c : F, c ^ 2 = b) (a b : F) :
    (a = 0 → (univ.filter (fun t : F => b + a * t + t ^ 2 = 0)).card = 1) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 0 →
      (univ.filter (fun t : F => b + a * t + t ^ 2 = 0)).card = 2) ∧
    (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 →
      (univ.filter (fun t : F => b + a * t + t ^ 2 = 0)).card = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    obtain ⟨c, hc⟩ := hsqrt b
    refine card_filter_unique (t₀ := c) ?_ ?_
    · rw [ha]
      simp only [zero_mul, add_zero]
      rw [hc]
      exact add_self_of_two_eq_zero h2 b
    · intro t ht
      rw [ha] at ht
      simp only [zero_mul, add_zero] at ht
      have : t ^ 2 = c ^ 2 := by
        rw [hc]
        linear_combination ht - b * h2
      exact eq_of_sq_eq_sq h2 this
  · intro ha htr
    obtain ⟨x, hx⟩ := (hAS (b / a ^ 2)).mpr htr
    set t₀ := a * x with ht₀
    have hroot : b + a * t₀ + t₀ ^ 2 = 0 := by
      have e : b + a * t₀ + t₀ ^ 2 = a ^ 2 * (x ^ 2 + x) + b := by
        rw [ht₀]; ring
      rw [e, hx]
      have : a ^ 2 * (b / a ^ 2) = b := by field_simp [ha]
      rw [this]
      exact add_self_of_two_eq_zero h2 b
    refine card_filter_pair (t₀ := t₀) (t₁ := t₀ + a) ?_ hroot ?_ ?_
    · intro h
      apply ha
      linear_combination -h
    · -- the second root `t₀ + a`
      linear_combination hroot + (a ^ 2 + a * t₀) * h2
    · intro t ht
      -- `(t + t₀) * (t + t₀ + a) = beta(t) + beta(t₀) = 0` in char 2
      have hsum : (t + t₀) ^ 2 + a * (t + t₀) = 0 := by
        linear_combination ht + hroot + (t * t₀ - b) * h2
      have hfact : (t + t₀) * (t + t₀ + a) = 0 := by
        linear_combination hsum
      rcases mul_eq_zero.mp hfact with h | h
      · left
        linear_combination h - t₀ * h2
      · right
        linear_combination h - (t₀ + a) * h2
  · intro ha htr
    apply card_filter_none
    intro t ht
    apply htr
    rw [← hAS]
    refine ⟨t / a, ?_⟩
    -- multiply through by `a^2 ≠ 0`
    apply mul_left_cancel₀ (a := a ^ 2) (pow_ne_zero 2 ha)
    have e1 : a ^ 2 * ((t / a) ^ 2 + t / a) = t ^ 2 + a * t := by
      field_simp [ha]
    have e2 : a ^ 2 * (b / a ^ 2) = b := by field_simp [ha]
    rw [e1, e2]
    linear_combination ht - b * h2

/-! ## 3. k ≡ 1 (mod 4): trace distribution of `beta / alpha^2`

Paper section 2: for `t ≠ a`, writing `c^2 = b`, `u = a + c`,
`Tr (beta/alpha^2) = Tr 1 + Tr (u / alpha)`.  Degenerate case
`b = a^2` iff `u = 0`: the trace is constantly `Tr 1 = r mod 2`.
Otherwise `t ↦ u / (a + t)` is a bijection `F \ {a} → F*`, and the
nonzero trace fibres have sizes `q/2 - 1` (value 0, since `Tr 0 = 0`)
and `q/2` (value 1). -/

omit [Fintype F] [DecidableEq F] in
theorem trace_beta_div_alpha_sq (h2 : (2 : F) = 0) {Tr : F → F}
    (hTr_add : ∀ x y : F, Tr (x + y) = Tr x + Tr y)
    (hTr_sq : ∀ z : F, Tr (z ^ 2) = Tr z)
    {a b t c : F} (hc : c ^ 2 = b) (ht : t ≠ a) :
    Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = Tr 1 + Tr ((a + c) / (a + t)) := by
  have hα : a + t ≠ 0 := by
    intro h
    apply ht
    linear_combination h - a * h2
  have hid : (b + a * t + t ^ 2) / (a + t) ^ 2
      = 1 + a / (a + t) + (c / (a + t)) ^ 2 := by
    rw [div_eq_iff (pow_ne_zero 2 hα)]
    have e : (1 + a / (a + t) + (c / (a + t)) ^ 2) * (a + t) ^ 2
        = (a + t) ^ 2 + a * (a + t) + c ^ 2 := by
      field_simp [hα]
    rw [e, hc]
    linear_combination -(a ^ 2 + a * t) * h2
  rw [hid, hTr_add, hTr_add, hTr_sq]
  have hsum : Tr (a / (a + t)) + Tr (c / (a + t))
      = Tr ((a + c) / (a + t)) := by
    rw [← hTr_add, add_div]
  linear_combination hsum

omit [Fintype F] [DecidableEq F] in
/-- `Tr 0 = 0`, from additivity (T1). -/
lemma trace_zero_of_add {Tr : F → F}
    (hTr_add : ∀ x y : F, Tr (x + y) = Tr x + Tr y) : Tr 0 = 0 := by
  have h := hTr_add 0 0
  simp only [add_zero] at h
  linear_combination -h

/-- The `s`-side count: `#{s ≠ 0 | Tr 1 + Tr s = ε}` for `ε ∈ {0, 1}`,
from the fibre sizes (T4).  This is where `q/2 - 1` vs `q/2` comes from:
`s = 0` lies in the trace-0 fibre and is excluded. -/
lemma count_trace_shift (h2 : (2 : F) = 0) {Tr : F → F}
    (hTr_add : ∀ x y : F, Tr (x + y) = Tr x + Tr y)
    (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)
    (hcard0 : (univ.filter (fun s : F => Tr s = 0)).card
      = Fintype.card F / 2)
    (hcard1 : (univ.filter (fun s : F => Tr s = 1)).card
      = Fintype.card F / 2)
    {ε : F} (hε : ε = 0 ∨ ε = 1) :
    (univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = ε)).card
      = if Tr 1 = ε then Fintype.card F / 2 - 1 else Fintype.card F / 2 := by
  have hTr0 : Tr 0 = 0 := trace_zero_of_add hTr_add
  have hne0 : (univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 0)).card
      = Fintype.card F / 2 - 1 := by
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 0)
        = (univ.filter (fun s : F => Tr s = 0)).erase 0 := by
      ext s
      simp [and_comm]
    rw [heq, Finset.card_erase_of_mem, hcard0]
    simp [hTr0]
  have hne1 : (univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 1)).card
      = Fintype.card F / 2 := by
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 1)
        = univ.filter (fun s : F => Tr s = 1) := by
      apply Finset.filter_congr
      intro s _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨fun hs => ?_, h⟩
        rw [hs, hTr0] at h
        exact zero_ne_one h
    rw [heq, hcard1]
  rcases hTr_mem 1 with hTr1 | hTr1 <;> rcases hε with rfl | rfl
  · -- Tr 1 = 0, ε = 0: reduces to Tr s = 0, s ≠ 0
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = 0)
        = univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 0) := by
      apply Finset.filter_congr
      intro s _
      rw [hTr1, zero_add]
    rw [heq, hne0, ite_eq_left hTr1]
  · -- Tr 1 = 0, ε = 1: reduces to Tr s = 1
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = 1)
        = univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 1) := by
      apply Finset.filter_congr
      intro s _
      rw [hTr1, zero_add]
    rw [heq, hne1, ite_eq_right (by rw [hTr1]; exact zero_ne_one)]
  · -- Tr 1 = 1, ε = 0: `1 + Tr s = 0 ↔ Tr s = 1` in char 2
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = 0)
        = univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 1) := by
      apply Finset.filter_congr
      intro s _
      rw [hTr1]
      constructor
      · rintro ⟨hs, h⟩
        exact ⟨hs, by linear_combination h - h2⟩
      · rintro ⟨hs, h⟩
        exact ⟨hs, by rw [h]; exact add_self_of_two_eq_zero h2 1⟩
    rw [heq, hne1, ite_eq_right (by rw [hTr1]; exact one_ne_zero)]
  · -- Tr 1 = 1, ε = 1: reduces to Tr s = 0, s ≠ 0
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = 1)
        = univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 0) := by
      apply Finset.filter_congr
      intro s _
      rw [hTr1]
      constructor
      · rintro ⟨hs, h⟩
        exact ⟨hs, by linear_combination h⟩
      · rintro ⟨hs, h⟩
        exact ⟨hs, by rw [h, add_zero]⟩
    rw [heq, hne0, ite_eq_left hTr1]

/-- The k ≡ 1 t-counts.  `Tr 1 = 0` is `r` even, `Tr 1 = 1` is `r` odd
(fact (T3) applied to `1`, plus `Tr 1 = r mod 2` from the Frobenius sum;
the parity identification itself is part of the trace-facts package). -/
theorem count_k1 (h2 : (2 : F) = 0) {Tr : F → F}
    (hTr_add : ∀ x y : F, Tr (x + y) = Tr x + Tr y)
    (hTr_sq : ∀ z : F, Tr (z ^ 2) = Tr z)
    (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)
    (hcard0 : (univ.filter (fun s : F => Tr s = 0)).card
      = Fintype.card F / 2)
    (hcard1 : (univ.filter (fun s : F => Tr s = 1)).card
      = Fintype.card F / 2)
    (hsqrt : ∀ b : F, ∃ c : F, c ^ 2 = b) (a b : F) :
    (b = a ^ 2 → Tr 1 = 0 →
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card
          = Fintype.card F - 1 ∧
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card = 0) ∧
    (b = a ^ 2 → Tr 1 = 1 →
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card = 0 ∧
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
          = Fintype.card F - 1) ∧
    (b ≠ a ^ 2 → Tr 1 = 0 →
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card
          = Fintype.card F / 2 - 1 ∧
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
          = Fintype.card F / 2) ∧
    (b ≠ a ^ 2 → Tr 1 = 1 →
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card
          = Fintype.card F / 2 ∧
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
          = Fintype.card F / 2 - 1) := by
  obtain ⟨c, hc⟩ := hsqrt b
  set u := a + c with hu_def
  -- Degenerate case: `b = a^2` iff `u = 0`, trace constantly `Tr 1`.
  have hdeg : b = a ^ 2 → ∀ t : F, t ≠ a →
      Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = Tr 1 := by
    intro hb t ht
    have hca : c = a := eq_of_sq_eq_sq h2 (by rw [hc, hb])
    have hu0 : u = 0 := by
      rw [hu_def, hca]
      exact add_self_of_two_eq_zero h2 a
    rw [trace_beta_div_alpha_sq h2 hTr_add hTr_sq hc ht, ← hu_def, hu0]
    simp [trace_zero_of_add hTr_add]
  -- Nondegenerate case: bijection `t ↦ u / (a + t)`, inverse `s ↦ a + u / s`.
  have hbij : b ≠ a ^ 2 → ∀ ε : F, ε = 0 ∨ ε = 1 →
      (univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = ε)).card
      = (univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = ε)).card := by
    intro hb ε _
    have hu : u ≠ 0 := by
      intro hu0
      apply hb
      have hca : c = a := by
        have h : a + c = 0 := hu0
        linear_combination h - a * h2
      rw [← hc, hca]
    -- `Finset.card_nbij'` signature to verify at first compile:
    -- (i) (j) (maps i) (maps j) (left inverse) (right inverse).
    refine Finset.card_nbij' (fun t => u / (a + t)) (fun s => a + u / s)
      ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      obtain ⟨ht1, ht2⟩ := ht
      have hα : a + t ≠ 0 := by
        intro h
        apply ht1
        linear_combination h - a * h2
      refine ⟨div_ne_zero hu hα, ?_⟩
      show Tr 1 + Tr ((a + c) / (a + t)) = ε
      rw [← trace_beta_div_alpha_sq h2 hTr_add hTr_sq hc ht1]
      exact ht2
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      obtain ⟨hs1, hs2⟩ := hs
      have hα' : a + (a + u / s) = u / s := by
        linear_combination a * h2
      have hne : a + u / s ≠ a := by
        intro h
        have : u / s = 0 := by linear_combination h
        exact div_ne_zero hu hs1 this
      refine ⟨hne, ?_⟩
      have hid := trace_beta_div_alpha_sq h2 hTr_add hTr_sq hc hne
      rw [← hu_def, hα'] at hid
      have : u / (u / s) = s := by field_simp [hu, hs1]
      rw [this] at hid
      rw [hα', hid]
      exact hs2
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hα : a + t ≠ 0 := by
        intro h
        apply ht.1
        linear_combination h - a * h2
      have : u / (u / (a + t)) = a + t := by field_simp [hu, hα]
      show a + u / (u / (a + t)) = t
      rw [this]
      linear_combination a * h2
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨hs1, -⟩ := hs
      have hα' : a + (a + u / s) = u / s := by
        linear_combination a * h2
      show u / (a + (a + u / s)) = s
      rw [hα']
      field_simp [hu, hs1]
  have hshift := fun ε hε =>
    count_trace_shift h2 hTr_add hTr_mem hcard0 hcard1 (ε := ε) hε
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb hTr1
    constructor
    · have heq : univ.filter (fun t : F => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)
          = univ.filter (fun t : F => t ≠ a) := by
        apply Finset.filter_congr
        intro t _
        constructor
        · exact fun h => h.1
        · intro ht
          exact ⟨ht, by rw [hdeg hb t ht, hTr1]⟩
      rw [heq, card_filter_ne]
    · apply card_filter_none
      rintro t ⟨ht, h⟩
      rw [hdeg hb t ht, hTr1] at h
      exact zero_ne_one h
  · intro hb hTr1
    constructor
    · apply card_filter_none
      rintro t ⟨ht, h⟩
      rw [hdeg hb t ht, hTr1] at h
      exact one_ne_zero h
    · have heq : univ.filter (fun t : F => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)
          = univ.filter (fun t : F => t ≠ a) := by
        apply Finset.filter_congr
        intro t _
        constructor
        · exact fun h => h.1
        · intro ht
          exact ⟨ht, by rw [hdeg hb t ht, hTr1]⟩
      rw [heq, card_filter_ne]
  · intro hb hTr1
    constructor
    · rw [hbij hb 0 (Or.inl rfl), hshift 0 (Or.inl rfl), ite_eq_left hTr1]
    · rw [hbij hb 1 (Or.inr rfl), hshift 1 (Or.inr rfl),
        ite_eq_right (by rw [hTr1]; exact zero_ne_one)]
  · intro hb hTr1
    constructor
    · rw [hbij hb 0 (Or.inl rfl), hshift 0 (Or.inl rfl),
        ite_eq_right (by rw [hTr1]; exact one_ne_zero)]
    · rw [hbij hb 1 (Or.inr rfl), hshift 1 (Or.inr rfl), ite_eq_left hTr1]

/-! ## 4. Splitting `S` by class, and the pure algebra

`N : F → F → ℚ` is abstract; the section-1 class values enter as
hypotheses in section 5.  Splitting is by indicator functions, so no
partition-of-unity finset lemma is needed beyond `Finset.sum_filter`. -/

omit [DecidableEq F] in
lemma sum_two_class {N : F → F → ℚ} {a b : F} {P : F → Prop}
    [DecidablePred P] {V₁ V₀ : ℚ}
    (hN : ∀ t : F, N (a + t) (b + a * t + t ^ 2)
      = if P t then V₁ else V₀) :
    (∑ t : F, N (a + t) (b + a * t + t ^ 2))
      = ((univ.filter P).card : ℚ) * V₁
        + ((Fintype.card F : ℚ) - ((univ.filter P).card : ℚ)) * V₀ := by
  have hite : (∑ t : F, (if P t then (V₁ - V₀) else 0))
      = ((univ.filter P).card : ℚ) * (V₁ - V₀) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpoint : ∀ t : F, N (a + t) (b + a * t + t ^ 2)
      = V₀ + (if P t then (V₁ - V₀) else 0) := by
    intro t
    rw [hN t]
    by_cases h : P t <;> simp [h]
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hite]
  ring

omit [DecidableEq F] in
lemma sum_three_class {N : F → F → ℚ} {a b : F} {P Q : F → Prop}
    [DecidablePred P] [DecidablePred Q] {V₀ V₁ V₂ : ℚ}
    (hdis : ∀ t : F, P t → ¬ Q t)
    (hN : ∀ t : F, N (a + t) (b + a * t + t ^ 2)
      = if P t then V₀ else if Q t then V₁ else V₂) :
    (∑ t : F, N (a + t) (b + a * t + t ^ 2))
      = ((univ.filter P).card : ℚ) * V₀ + ((univ.filter Q).card : ℚ) * V₁
        + ((Fintype.card F : ℚ) - ((univ.filter P).card : ℚ)
            - ((univ.filter Q).card : ℚ)) * V₂ := by
  have hite : ∀ (R : F → Prop) [DecidablePred R] (V : ℚ),
      (∑ t : F, (if R t then V else 0)) = ((univ.filter R).card : ℚ) * V := by
    intro R _ V
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpoint : ∀ t : F, N (a + t) (b + a * t + t ^ 2)
      = V₂ + (if P t then (V₀ - V₂) else 0)
        + (if Q t then (V₁ - V₂) else 0) := by
    intro t
    rw [hN t]
    by_cases hP : P t
    · simp [hP, hdis t hP]
    · by_cases hQ : Q t <;> simp [hP, hQ]
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hite P, hite Q]
  ring

/-- k ≡ 0 and k ≡ 2 algebra (same class-value shapes, paper section 1
at `m' ≡ 1` resp. `m' ≡ 3`): with `n` values of `t` in the special
class, `q * S = C1 + (n - 1) * Δ`.  Plug `n = 1, 2, 0` (k ≡ 0) or
`n = 1, q, 0` (k ≡ 2) for the paper's section-2 formulas. -/
lemma S_algebra_odd_m {q C1 Δ S n : ℚ} (hq : q ≠ 0)
    (hS : S = n * ((C1 + (q - 1) * Δ) / q ^ 2)
      + (q - n) * ((C1 - Δ) / q ^ 2)) :
    q * S = C1 + (n - 1) * Δ := by
  rw [hS]
  field_simp [hq]
  ring

/-- k ≡ 1 algebra: `A0` at `t = a`, `Ap`/`Am` for the two trace classes
(`H1 = C(q/2, (k+1)/2)`); the `H1` terms cancel using `n0 + n1 = q - 1`,
leaving `2 * q * S = 2 * C1 + (n0 - n1) * Δ`.  The four cases of
`count_k1` give `n0 - n1 = ±(q-1)` (degenerate) or `∓1` (nondegenerate),
which is the paper's `(-1)^r (q-1) Δ/(2q)` resp. `(-1)^(r+1) Δ/(2q)`. -/
lemma S_algebra_k1 {q C1 H1 Δ S n0 n1 : ℚ} (hq : q ≠ 0)
    (hn : n0 + n1 = q - 1)
    (hS : S = (C1 - (q - 1) * H1) / q ^ 2
      + n0 * ((C1 + H1) / q ^ 2 + Δ / (2 * q))
      + n1 * ((C1 + H1) / q ^ 2 - Δ / (2 * q))) :
    2 * q * S = 2 * C1 + (n0 - n1) * Δ := by
  have hn1 : n1 = q - 1 - n0 := by linear_combination hn
  subst hn1
  rw [hS]
  field_simp [hq]
  ring

/-- k ≡ 3 algebra, `b = 0` and `b ≠ 0` (`P` is the raw `p_{k+1}`,
`H1 = C(q/2, (k+1)/2)`; `H1` cancels). -/
lemma S_algebra_k3_b0 {q C1 H1 P S : ℚ} (hq : q ≠ 0)
    (hS : S = 1 * ((C1 + (q - 1) * H1 + (q ^ 2 - q) * P) / q ^ 2)
      + (q - 1) * ((C1 - H1) / q ^ 2)) :
    q * S = C1 + (q - 1) * P := by
  rw [hS]
  field_simp [hq]
  ring

lemma S_algebra_k3_bne {q C1 H1 P S : ℚ} (hq : q ≠ 0)
    (hS : S = 1 * ((C1 + (q - 1) * H1 - q * P) / q ^ 2)
      + (q - 1) * ((C1 - H1) / q ^ 2)) :
    q * S = C1 - P := by
  rw [hS]
  field_simp [hq]
  ring

/-! ## 5. Combined `S` evaluations

Class values are hypotheses in exactly the paper section-1 shapes
(at `m' = k + 1`); `C1 = C(q, k+1)`, `H1 = C(q/2, (k+1)/2)`,
`Δ = Δ_{k+1}` are abstract rationals here.  In the bundle they are
the binomial/Δ expressions of Meas.lean, cast to `ℚ` (or `ℂ`; the
algebra is identical, only the cast plumbing differs). -/

theorem S_eval_k0 (h2 : (2 : F) = 0) {Tr : F → F}
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    (hsqrt : ∀ b : F, ∃ c : F, c ^ 2 = b)
    {N : F → F → ℚ} {C1 Δ : ℚ} (hq : (Fintype.card F : ℚ) ≠ 0)
    (hN1 : ∀ α : F, N α 0
      = (C1 + ((Fintype.card F : ℚ) - 1) * Δ) / (Fintype.card F : ℚ) ^ 2)
    (hN0 : ∀ α β : F, β ≠ 0 → N α β
      = (C1 - Δ) / (Fintype.card F : ℚ) ^ 2)
    (a b : F) :
    (a = 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = C1) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = C1 + Δ) ∧
    (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = C1 - Δ) := by
  have hS : (∑ t : F, N (a + t) (b + a * t + t ^ 2))
      = ((univ.filter (fun t : F => b + a * t + t ^ 2 = 0)).card : ℚ)
          * ((C1 + ((Fintype.card F : ℚ) - 1) * Δ)
              / (Fintype.card F : ℚ) ^ 2)
        + ((Fintype.card F : ℚ)
            - ((univ.filter (fun t : F => b + a * t + t ^ 2 = 0)).card : ℚ))
          * ((C1 - Δ) / (Fintype.card F : ℚ) ^ 2) := by
    apply sum_two_class
    intro t
    by_cases h : b + a * t + t ^ 2 = 0
    · rw [ite_eq_left h, h]; exact hN1 _
    · rw [ite_eq_right h]; exact hN0 _ _ h
  obtain ⟨hc1, hc2, hc0⟩ := count_k0 h2 hAS hsqrt a b
  refine ⟨fun ha => ?_, fun ha htr => ?_, fun ha htr => ?_⟩
  · rw [hc1 ha] at hS
    have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
    linear_combination this
  · rw [hc2 ha htr] at hS
    have hres := S_algebra_odd_m hq (n := 2) (by simpa using hS)
    have e : (2 : ℚ) - 1 = 1 := by norm_num
    rwa [e, one_mul] at hres
  · rw [hc0 ha htr] at hS
    have hres := S_algebra_odd_m (C1 := C1) (Δ := Δ)
      (S := ∑ t : F, N (a + t) (b + a * t + t ^ 2)) hq (n := 0)
      (by simpa using hS)
    linear_combination hres

theorem S_eval_k2 (h2 : (2 : F) = 0)
    {N : F → F → ℚ} {C1 Δ : ℚ} (hq : (Fintype.card F : ℚ) ≠ 0)
    (hN1 : ∀ α : F, N α (α ^ 2)
      = (C1 + ((Fintype.card F : ℚ) - 1) * Δ) / (Fintype.card F : ℚ) ^ 2)
    (hN0 : ∀ α β : F, β ≠ α ^ 2 → N α β
      = (C1 - Δ) / (Fintype.card F : ℚ) ^ 2)
    (a b : F) :
    (a ≠ 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = C1) ∧
    (a = 0 → b = 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2))
          = C1 + ((Fintype.card F : ℚ) - 1) * Δ) ∧
    (a = 0 → b ≠ 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = C1 - Δ) := by
  have hS : (∑ t : F, N (a + t) (b + a * t + t ^ 2))
      = ((univ.filter
            (fun t : F => b + a * t + t ^ 2 = (a + t) ^ 2)).card : ℚ)
          * ((C1 + ((Fintype.card F : ℚ) - 1) * Δ)
              / (Fintype.card F : ℚ) ^ 2)
        + ((Fintype.card F : ℚ)
            - ((univ.filter
                (fun t : F => b + a * t + t ^ 2 = (a + t) ^ 2)).card : ℚ))
          * ((C1 - Δ) / (Fintype.card F : ℚ) ^ 2) := by
    apply sum_two_class
    intro t
    by_cases h : b + a * t + t ^ 2 = (a + t) ^ 2
    · rw [ite_eq_left h, h]; exact hN1 _
    · rw [ite_eq_right h]; exact hN0 _ _ h
  obtain ⟨hc1, hcq, hc0⟩ := count_k2 h2 a b
  refine ⟨fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · rw [hc1 ha] at hS
    have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
    linear_combination this
  · rw [hcq ha hb] at hS
    exact S_algebra_odd_m hq (n := (Fintype.card F : ℚ)) (by simpa using hS)
  · rw [hc0 ha hb] at hS
    have hres := S_algebra_odd_m (C1 := C1) (Δ := Δ)
      (S := ∑ t : F, N (a + t) (b + a * t + t ^ 2)) hq (n := 0)
      (by simpa using hS)
    linear_combination hres

theorem S_eval_k3 (h2 : (2 : F) = 0)
    {N : F → F → ℚ} {C1 H1 P : ℚ} (hq : (Fintype.card F : ℚ) ≠ 0)
    (hNW : ∀ α β : F, α ≠ 0 → N α β
      = (C1 - H1) / (Fintype.card F : ℚ) ^ 2)
    (hN00 : N 0 0
      = (C1 + ((Fintype.card F : ℚ) - 1) * H1
          + ((Fintype.card F : ℚ) ^ 2 - (Fintype.card F : ℚ)) * P)
        / (Fintype.card F : ℚ) ^ 2)
    (hN0β : ∀ β : F, β ≠ 0 → N 0 β
      = (C1 + ((Fintype.card F : ℚ) - 1) * H1
          - (Fintype.card F : ℚ) * P)
        / (Fintype.card F : ℚ) ^ 2)
    (a b : F) :
    (b = 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2))
          = C1 + ((Fintype.card F : ℚ) - 1) * P) ∧
    (b ≠ 0 → (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = C1 - P) := by
  obtain ⟨hc1, hβa, -⟩ := count_k3 h2 a b
  -- at the unique `t` with `a + t = 0` (namely `t = a`), `beta = b`
  have hβ : ∀ t : F, a + t = 0 → b + a * t + t ^ 2 = b := by
    intro t ht
    have hta : t = a := by linear_combination ht - a * h2
    rw [hta]
    exact hβa
  constructor
  · intro hb
    have hS := sum_two_class (N := N) (a := a) (b := b)
      (P := fun t : F => a + t = 0)
      (V₁ := (C1 + ((Fintype.card F : ℚ) - 1) * H1
          + ((Fintype.card F : ℚ) ^ 2 - (Fintype.card F : ℚ)) * P)
        / (Fintype.card F : ℚ) ^ 2)
      (V₀ := (C1 - H1) / (Fintype.card F : ℚ) ^ 2) (by
        intro t
        by_cases h : a + t = 0
        · rw [ite_eq_left h]
          rw [h, hβ t h, hb]
          exact hN00
        · rw [ite_eq_right h]
          exact hNW _ _ h)
    rw [hc1] at hS
    apply S_algebra_k3_b0 hq
    simpa using hS
  · intro hb
    have hS := sum_two_class (N := N) (a := a) (b := b)
      (P := fun t : F => a + t = 0)
      (V₁ := (C1 + ((Fintype.card F : ℚ) - 1) * H1
          - (Fintype.card F : ℚ) * P)
        / (Fintype.card F : ℚ) ^ 2)
      (V₀ := (C1 - H1) / (Fintype.card F : ℚ) ^ 2) (by
        intro t
        by_cases h : a + t = 0
        · rw [ite_eq_left h]
          rw [h, hβ t h]
          exact hN0β b hb
        · rw [ite_eq_right h]
          exact hNW _ _ h)
    rw [hc1] at hS
    apply S_algebra_k3_bne hq
    simpa using hS

theorem S_eval_k1 (h2 : (2 : F) = 0) {Tr : F → F}
    (hTr_add : ∀ x y : F, Tr (x + y) = Tr x + Tr y)
    (hTr_sq : ∀ z : F, Tr (z ^ 2) = Tr z)
    (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)
    (hcard0 : (univ.filter (fun s : F => Tr s = 0)).card
      = Fintype.card F / 2)
    (hcard1 : (univ.filter (fun s : F => Tr s = 1)).card
      = Fintype.card F / 2)
    (hsqrt : ∀ b : F, ∃ c : F, c ^ 2 = b)
    {N : F → F → ℚ} {C1 H1 Δ : ℚ} (hq : (Fintype.card F : ℚ) ≠ 0)
    (hq1 : 1 ≤ Fintype.card F)
    (hhalf : ((Fintype.card F / 2 : ℕ) : ℚ) = (Fintype.card F : ℚ) / 2)
    (hhalf1 : 1 ≤ Fintype.card F / 2)
    (hNα0 : ∀ β : F, N 0 β
      = (C1 - ((Fintype.card F : ℚ) - 1) * H1)
        / (Fintype.card F : ℚ) ^ 2)
    (hNplus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 → N α β
      = (C1 + H1) / (Fintype.card F : ℚ) ^ 2
        + Δ / (2 * (Fintype.card F : ℚ)))
    (hNminus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 → N α β
      = (C1 + H1) / (Fintype.card F : ℚ) ^ 2
        - Δ / (2 * (Fintype.card F : ℚ)))
    (a b : F) :
    (b = a ^ 2 → Tr 1 = 0 → 2 * (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2))
          = 2 * C1 + ((Fintype.card F : ℚ) - 1) * Δ) ∧
    (b = a ^ 2 → Tr 1 = 1 → 2 * (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2))
          = 2 * C1 - ((Fintype.card F : ℚ) - 1) * Δ) ∧
    (b ≠ a ^ 2 → Tr 1 = 0 → 2 * (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2))
          = 2 * C1 - Δ) ∧
    (b ≠ a ^ 2 → Tr 1 = 1 → 2 * (Fintype.card F : ℚ)
        * (∑ t : F, N (a + t) (b + a * t + t ^ 2))
          = 2 * C1 + Δ) := by
  -- three-class split: `alpha = 0` (one t), trace 0, trace 1
  have hS := sum_three_class (N := N) (a := a) (b := b)
    (P := fun t : F => a + t = 0)
    (Q := fun t : F => t ≠ a ∧
      Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)
    (V₀ := (C1 - ((Fintype.card F : ℚ) - 1) * H1)
      / (Fintype.card F : ℚ) ^ 2)
    (V₁ := (C1 + H1) / (Fintype.card F : ℚ) ^ 2
      + Δ / (2 * (Fintype.card F : ℚ)))
    (V₂ := (C1 + H1) / (Fintype.card F : ℚ) ^ 2
      - Δ / (2 * (Fintype.card F : ℚ)))
    (by
      intro t hP hQ
      apply hQ.1
      linear_combination hP - a * h2)
    (by
      intro t
      by_cases hP : a + t = 0
      · rw [ite_eq_left hP]
        rw [hP]
        exact hNα0 _
      · have hta : t ≠ a := by
          intro h
          apply hP
          rw [h]
          exact add_self_of_two_eq_zero h2 a
        by_cases hQ : t ≠ a ∧
            Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0
        · rw [ite_eq_right hP, ite_eq_left hQ]
          exact hNplus _ _ hP hQ.2
        · have htr : Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1 := by
            rcases hTr_mem ((b + a * t + t ^ 2) / (a + t) ^ 2) with h | h
            · exact absurd ⟨hta, h⟩ hQ
            · exact h
          rw [ite_eq_right hP, ite_eq_right hQ]
          exact hNminus _ _ hP htr)
  obtain ⟨hcα, -, -⟩ := count_k3 h2 a b
  rw [hcα] at hS
  -- `hS` now reads `S = A0 + n0 * Ap + (q - 1 - n0) * Am` up to casts;
  -- feed `S_algebra_k1` with `n1 := q - 1 - n0` in each of the four cases.
  obtain ⟨hd0, hd1, hn0, hn1⟩ :=
    count_k1 h2 hTr_add hTr_sq hTr_mem hcard0 hcard1 hsqrt a b
  have key : ∀ n0 : ℚ,
      (∑ t : F, N (a + t) (b + a * t + t ^ 2))
        = (C1 - ((Fintype.card F : ℚ) - 1) * H1)
            / (Fintype.card F : ℚ) ^ 2
          + n0 * ((C1 + H1) / (Fintype.card F : ℚ) ^ 2
              + Δ / (2 * (Fintype.card F : ℚ)))
          + ((Fintype.card F : ℚ) - 1 - n0)
            * ((C1 + H1) / (Fintype.card F : ℚ) ^ 2
              - Δ / (2 * (Fintype.card F : ℚ)))
      → 2 * (Fintype.card F : ℚ)
          * (∑ t : F, N (a + t) (b + a * t + t ^ 2))
        = 2 * C1 + (n0 - ((Fintype.card F : ℚ) - 1 - n0)) * Δ := by
    intro n0 hn0S
    exact S_algebra_k1 hq (by ring) hn0S
  refine ⟨fun hb hTr1 => ?_, fun hb hTr1 => ?_,
    fun hb hTr1 => ?_, fun hb hTr1 => ?_⟩
  · obtain ⟨hn0c, -⟩ := hd0 hb hTr1
    have hn0q : ((univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℚ)
        = (Fintype.card F : ℚ) - 1 := by
      rw [hn0c, Nat.cast_sub hq1, Nat.cast_one]
    rw [hn0q] at hS
    have := key ((Fintype.card F : ℚ) - 1) (by simpa using hS)
    have e : (Fintype.card F : ℚ) - 1
        - ((Fintype.card F : ℚ) - 1 - ((Fintype.card F : ℚ) - 1))
        = (Fintype.card F : ℚ) - 1 := by ring
    rwa [e] at this
  · obtain ⟨hn0c, -⟩ := hd1 hb hTr1
    rw [hn0c] at hS
    have := key 0 (by simpa using hS)
    have e : (0 : ℚ) - ((Fintype.card F : ℚ) - 1 - 0)
        = -((Fintype.card F : ℚ) - 1) := by ring
    rw [e] at this
    linear_combination this
  · obtain ⟨hn0c, -⟩ := hn0 hb hTr1
    have hn0q : ((univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℚ)
        = (Fintype.card F : ℚ) / 2 - 1 := by
      rw [hn0c, Nat.cast_sub hhalf1, Nat.cast_one, hhalf]
    rw [hn0q] at hS
    have := key ((Fintype.card F : ℚ) / 2 - 1) (by simpa using hS)
    have e : (Fintype.card F : ℚ) / 2 - 1
        - ((Fintype.card F : ℚ) - 1 - ((Fintype.card F : ℚ) / 2 - 1))
        = -1 := by ring
    rw [e] at this
    linear_combination this
  · obtain ⟨hn0c, -⟩ := hn1 hb hTr1
    have hn0q : ((univ.filter (fun t : F => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℚ)
        = (Fintype.card F : ℚ) / 2 := by
      rw [hn0c, hhalf]
    rw [hn0q] at hS
    have := key ((Fintype.card F : ℚ) / 2) (by simpa using hS)
    have e : (Fintype.card F : ℚ) / 2
        - ((Fintype.card F : ℚ) - 1 - (Fintype.card F : ℚ) / 2)
        = 1 := by ring
    rw [e, one_mul] at this
    exact this

end GapTwoSpike

```
