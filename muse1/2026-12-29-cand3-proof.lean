import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
import Mathlib.Tactic

open Finset Polynomial

namespace FoldA2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Fiber decomposition of a filtered product type. -/
lemma card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (p : α × β → Prop) [DecidablePred p] :
    #(univ.filter p) = ∑ a : α, #(univ.filter fun b => p (a, b)) := by
  rw [Finset.card_eq_sum_card_fiberwise (s := univ.filter p) (t := univ)
    (f := Prod.fst) (by simp)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.card_bij (fun x _ => x.2)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨hp, h1⟩ := hx
    have heta : (a, x.2) = x := Prod.ext h1.symm rfl
    rw [heta]
    exact hp
  · intro x hx y hy h
    simp only [mem_filter, mem_univ, true_and] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩

/-- Lower bound by fibers over a subset of the first coordinate. -/
lemma card_filter_prod_ge {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (p : α × β → Prop) [DecidablePred p] (s : Finset α) (n : ℕ)
    (h : ∀ a ∈ s, n ≤ #(univ.filter fun b => p (a, b))) :
    s.card * n ≤ #(univ.filter p) := by
  rw [card_filter_prod_eq_sum]
  calc s.card * n = ∑ _a ∈ s, n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ s, #(univ.filter fun b => p (a, b)) := Finset.sum_le_sum h
    _ ≤ ∑ a : α, #(univ.filter fun b => p (a, b)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
          (fun a _ _ => Nat.zero_le _)

/-- A nonconstant affine function on a finite field is nonzero `q - 1` times. -/
lemma card_filter_affine_ne {A B : F} (hB : B ≠ 0) :
    #(univ.filter fun y : F => A + B * y ≠ 0) = Fintype.card F - 1 := by
  have hset : univ.filter (fun y : F => A + B * y ≠ 0) = univ \ {-A / B} := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_singleton]
    constructor
    · intro hy hy'
      apply hy
      rw [hy']
      field_simp
      ring
    · intro hy h
      apply hy
      rw [eq_div_iff hB]
      linear_combination h
  rw [hset]
  simp [Finset.card_sdiff]

/-- Bilinear forms in two variables: at least `(q-1)^2` nonzero values. -/
lemma card_filter_bilin_ne {p00 p10 p01 p11 : F}
    (hp : p00 ≠ 0 ∨ p10 ≠ 0 ∨ p01 ≠ 0 ∨ p11 ≠ 0) :
    (Fintype.card F - 1) ^ 2 ≤
      #(univ.filter fun t : F × F =>
        p00 + t.1 * p10 + t.2 * p01 + t.1 * t.2 * p11 ≠ 0) := by
  classical
  set s : Finset F := univ.filter fun t0 =>
    ¬ (p01 + t0 * p11 = 0 ∧ p00 + t0 * p10 = 0) with hs
  have hs_card : Fintype.card F - 1 ≤ s.card := by
    have hbad : (univ.filter fun t0 =>
        p01 + t0 * p11 = 0 ∧ p00 + t0 * p10 = 0).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro t0 ht0 t0' ht0'
      simp only [mem_filter, mem_univ, true_and] at ht0 ht0'
      by_contra hne
      have h10 : p10 = 0 := by
        have h := congrArg (fun z => z) (sub_eq_zero.mpr ht0.2)
        have hsub : (t0 - t0') * p10 = 0 := by
          linear_combination ht0.2 - ht0'.2
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      have h11 : p11 = 0 := by
        have hsub : (t0 - t0') * p11 = 0 := by
          linear_combination ht0.1 - ht0'.1
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      have h00 : p00 = 0 := by rw [h10, mul_zero, add_zero] at ht0; exact ht0.2
      have h01 : p01 = 0 := by rw [h11, mul_zero, add_zero] at ht0; exact ht0.1
      exact hp.elim (fun h => h h00) (fun h => h.elim (fun h => h h10) (fun h => h.elim (fun h => h h01) (fun h => h h11)))
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun t0 => p01 + t0 * p11 = 0 ∧ p00 + t0 * p10 = 0) (s := univ)
    simp only [card_univ] at hsplit
    have : s.card = Fintype.card F -
        (univ.filter fun t0 => p01 + t0 * p11 = 0 ∧ p00 + t0 * p10 = 0).card := by
      rw [hs]
      omega
    rw [this]
    have hq : 0 < Fintype.card F := Fintype.card_pos
    omega
  have hfiber : ∀ t0 ∈ s, Fintype.card F - 1 ≤
      #(univ.filter fun t1 : F =>
        p00 + t0 * p10 + t1 * p01 + t0 * t1 * p11 ≠ 0) := by
    intro t0 ht0
    rw [hs] at ht0
    simp only [mem_filter, mem_univ, true_and, not_and] at ht0
    by_cases hc : p01 + t0 * p11 = 0
    · have hconst : p00 + t0 * p10 ≠ 0 := ht0 hc
      have : (univ.filter fun t1 : F =>
          p00 + t0 * p10 + t1 * p01 + t0 * t1 * p11 ≠ 0) = univ := by
        ext t1
        simp only [mem_filter, mem_univ, true_and, iff_true]
        have heq : p00 + t0 * p10 + t1 * p01 + t0 * t1 * p11 =
            p00 + t0 * p10 := by
          linear_combination t1 * hc
        rw [heq]
        exact hconst
      rw [this, card_univ]
      have hq : 0 < Fintype.card F := Fintype.card_pos
      omega
    · have heq : (univ.filter fun t1 : F =>
          p00 + t0 * p10 + t1 * p01 + t0 * t1 * p11 ≠ 0) =
          univ.filter fun t1 : F =>
            (p00 + t0 * p10) + (p01 + t0 * p11) * t1 ≠ 0 := by
        apply Finset.filter_congr
        intro t1 _
        ring
      rw [heq, card_filter_affine_ne hc]
  calc (Fintype.card F - 1) ^ 2
      ≤ s.card * (Fintype.card F - 1) := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hs_card
    _ ≤ #(univ.filter fun t : F × F =>
          p00 + t.1 * p10 + t.2 * p01 + t.1 * t.2 * p11 ≠ 0) :=
        card_filter_prod_ge _ s _ hfiber

/-- Quadratic `b0*b1*N + b0*U + b1*V + W` with `N ≠ 0`: at least `(q-1)^2` nonzero. -/
lemma card_filter_quad_ne {N U V W : F} (hN : N ≠ 0) :
    (Fintype.card F - 1) ^ 2 ≤
      #(univ.filter fun b : F × F => b.1 * b.2 * N + b.1 * U + b.2 * V + W ≠ 0) := by
  classical
  set s : Finset F := univ.filter fun b0 => b0 * N + V ≠ 0 with hs
  have hs_card : s.card = Fintype.card F - 1 := by
    have heq : s = univ.filter fun b0 => V + N * b0 ≠ 0 := by
      apply Finset.filter_congr
      intro b0 _
      ring
    rw [heq]
    exact card_filter_affine_ne hN
  have hfiber : ∀ b0 ∈ s, Fintype.card F - 1 ≤
      #(univ.filter fun b1 : F => b0 * b1 * N + b0 * U + b1 * V + W ≠ 0) := by
    intro b0 hb0
    rw [hs] at hb0
    simp only [mem_filter, mem_univ, true_and] at hb0
    have heq : (univ.filter fun b1 : F => b0 * b1 * N + b0 * U + b1 * V + W ≠ 0) =
        univ.filter fun b1 : F => (b0 * U + W) + (b0 * N + V) * b1 ≠ 0 := by
      apply Finset.filter_congr
      intro b1 _
      ring
    rw [heq, card_filter_affine_ne hb0]
  calc (Fintype.card F - 1) ^ 2 = s.card * (Fintype.card F - 1) := by
        rw [hs_card, pow_two]
    _ ≤ #(univ.filter fun b : F × F => b.1 * b.2 * N + b.1 * U + b.2 * V + W ≠ 0) :=
        card_filter_prod_ge _ s _ hfiber

/-- Nonconstant affine function of two variables: exactly `q * (q - 1)` nonzero. -/
lemma card_filter_lin_pair_ne {A B C : F} (h : A ≠ 0 ∨ B ≠ 0) :
    #(univ.filter fun a : F × F => C + A * a.1 + B * a.2 ≠ 0) =
      Fintype.card F * (Fintype.card F - 1) := by
  classical
  rcases h with hA | hB
  · -- fiber over a.2, affine in a.1: use product symmetry via card_bij swap
    have hswap : #(univ.filter fun a : F × F => C + A * a.1 + B * a.2 ≠ 0) =
        #(univ.filter fun a : F × F => C + B * a.1 + A * a.2 ≠ 0) := by
      apply Finset.card_bij (fun a _ => (a.2, a.1))
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        have : C + B * a.1 + A * a.2 = C + A * a.2 + B * a.1 := by ring
        -- goal after swap: C + B * a.2 + A * a.1 ≠ 0
        have heq : C + B * a.2 + A * a.1 = C + A * a.1 + B * a.2 := by ring
        rw [heq]
        exact ha
      · intro a _ b _ hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.2 hab.1
      · intro a ha
        simp only [mem_filter, mem_univ, true_and] at ha ⊢
        refine ⟨(a.2, a.1), ?_, by simp⟩
        have heq : C + A * a.2 + B * a.1 = C + B * a.1 + A * a.2 := by ring
        rw [heq]
        exact ha
    rw [hswap, card_filter_prod_eq_sum]
    rw [Finset.sum_congr rfl (g := fun _ : F => Fintype.card F - 1) ?_]
    · simp [Finset.sum_const, card_univ, smul_eq_mul]
    · intro a0 _
      have heq : (univ.filter fun a1 : F => C + B * a0 + A * a1 ≠ 0) =
          univ.filter fun a1 : F => (C + B * a0) + A * a1 ≠ 0 := by
        apply Finset.filter_congr
        intro a1 _
        ring
      rw [heq]
      exact card_filter_affine_ne hA
  · rw [card_filter_prod_eq_sum]
    rw [Finset.sum_congr rfl (g := fun _ : F => Fintype.card F - 1) ?_]
    · simp [Finset.sum_const, card_univ, smul_eq_mul]
    · intro a0 _
      have heq : (univ.filter fun a1 : F => C + A * a0 + B * a1 ≠ 0) =
          univ.filter fun a1 : F => (C + A * a0) + B * a1 ≠ 0 := by
        apply Finset.filter_congr
        intro a1 _
        ring
      rw [heq]
      exact card_filter_affine_ne hB


/-- Lagrange weights for four points. -/
def lam (x : Fin 4 → F) (j : Fin 4) : F :=
  (∏ k ∈ univ.erase j, (x j - x k))⁻¹

/-- Moments `L k m = Σ_j λ_j x_j^m f k j`. -/
def Lval (x : Fin 4 → F) (f : Fin 4 → Fin 4 → F) (k : Fin 4) (m : ℕ) : F :=
  ∑ j, lam x j * x j ^ m * f k j

/-- The divided-difference form `F = Σ_j λ_j g_j` in terms of moments.
Challenge `((θ₀,α₀,β₀),(θ₁,α₁,β₁))`. -/
def Fform (L : Fin 4 → ℕ → F) : ((F × F × F) × (F × F × F)) → F
  | ((t0, a0, b0), (t1, a1, b1)) =>
    (a0 * a1) * L 0 0 + (a0 * b1 + a1 * b0) * L 0 1 + (b0 * b1) * L 0 2 +
    (a0 * a1 * t0 + a1) * L 1 0 + (a0 * b1 * t0 + a1 * b0 * t0 + b1) * L 1 1 +
      (b0 * b1 * t0) * L 1 2 +
    (a0 * a1 * t1 + a0) * L 2 0 + (a0 * b1 * t1 + a1 * b0 * t1 + b0) * L 2 1 +
      (b0 * b1 * t1) * L 2 2 +
    (a0 * a1 * t0 * t1 + a0 * t0 + a1 * t1 + 1) * L 3 0 +
      (a0 * b1 * t0 * t1 + a1 * b0 * t0 * t1 + b0 * t0 + b1 * t1) * L 3 1 +
      (b0 * b1 * t0 * t1) * L 3 2

/-- Folded value at a point with column `col` and abscissa `xv`. -/
def gval (col : Fin 4 → F) : ((F × F × F) × (F × F × F)) → F → F
  | ((t0, a0, b0), (t1, a1, b1)), xv =>
    (a1 + b1 * xv) * (a0 + b0 * xv) * col 0 +
    (a1 + b1 * xv) * (1 + t0 * (a0 + b0 * xv)) * col 1 +
    (1 + t1 * (a1 + b1 * xv)) * (a0 + b0 * xv) * col 2 +
    (1 + t1 * (a1 + b1 * xv)) * (1 + t0 * (a0 + b0 * xv)) * col 3

lemma sum_lam_gval (x : Fin 4 → F) (f : Fin 4 → Fin 4 → F)
    (u : (F × F × F) × (F × F × F)) :
    ∑ j, lam x j * gval (fun k => f k j) u (x j) = Fform (Lval x f) u := by
  obtain ⟨⟨t0, a0, b0⟩, ⟨t1, a1, b1⟩⟩ := u
  simp only [gval, Fform, Lval]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Transfer a filtered-card lower bound along an equivalence. -/
lemma card_filter_ge_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] [DecidablePred fun a => p (e a)]
    {n : ℕ} (h : n ≤ #(univ.filter fun a => p (e a))) :
    n ≤ #(univ.filter p) := by
  have hcard : #(univ.filter p) = #(univ.filter fun a => p (e a)) := by
    apply Finset.card_bij (fun b _ => e.symm b)
    · intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      rwa [Equiv.apply_symm_apply]
    · intro b _ b' _ hb
      exact e.symm.injective hb
    · intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact ⟨e a, ha, by simp⟩
  rwa [hcard]

/-- Counting nonzero values of `Fform` in the three cases of the paper. -/
lemma count_Fform_ge (L : Fin 4 → ℕ → F)
    (hL : (∃ k, L k 2 ≠ 0) ∨ (∃ k, L k 0 ≠ 0) ∨ (∃ k, L k 1 ≠ 0)) :
    Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 ≤
      #(univ.filter fun u : (F × F × F) × (F × F × F) => Fform L u ≠ 0) := by
  classical
  by_cases h2 : ∃ k, L k 2 ≠ 0
  · -- Case 1: some `L k 2 ≠ 0`; group as ((α₀,α₁),(θ₀,θ₁),(β₀,β₁)).
    let e : ((F × F) × (F × F) × (F × F)) ≃ ((F × F × F) × (F × F × F)) :=
      { toFun := fun w => ((w.2.1.1, w.1.1, w.2.2.1), (w.2.1.2, w.1.2, w.2.2.2))
        invFun := fun u => ((u.1.2.1, u.2.2.1), (u.1.1, u.2.1), (u.1.2.2, u.2.2.2))
        left_inv := fun ⟨⟨a0, a1⟩, ⟨t0, t1⟩, ⟨b0, b1⟩⟩ => rfl
        right_inv := fun ⟨⟨t0, a0, b0⟩, ⟨t1, a1, b1⟩⟩ => rfl }
    apply card_filter_ge_of_equiv e
    have hN : (Fintype.card F - 1) ^ 2 ≤
        #(univ.filter fun t : F × F =>
          L 0 2 + t.1 * L 1 2 + t.2 * L 2 2 + t.1 * t.2 * L 3 2 ≠ 0) := by
      apply card_filter_bilin_ne
      obtain ⟨k, hk⟩ := h2
      fin_cases k <;> simp_all
    have hfiber_a : ∀ a : F × F, (Fintype.card F - 1) ^ 4 ≤
        #(univ.filter fun w : (F × F) × (F × F) =>
          Fform L (e (a, w)) ≠ 0) := by
      intro a
      obtain ⟨a0, a1⟩ := a
      have h := card_filter_prod_ge
        (fun w : (F × F) × (F × F) => Fform L (e ((a0, a1), w)) ≠ 0)
        (univ.filter fun t : F × F =>
          L 0 2 + t.1 * L 1 2 + t.2 * L 2 2 + t.1 * t.2 * L 3 2 ≠ 0)
        ((Fintype.card F - 1) ^ 2) (fun t ht => by
          simp only [mem_filter, mem_univ, true_and] at ht
          obtain ⟨t0, t1⟩ := t
          have hquad := card_filter_quad_ne (N := L 0 2 + t0 * L 1 2 + t1 * L 2 2 +
              t0 * t1 * L 3 2)
            (U := (a1 * L 0 1 + L 2 1) + t0 * (a1 * L 1 1 + L 3 1) +
              t1 * (a1 * L 2 1) + t0 * t1 * (a1 * L 3 1))
            (V := (a0 * L 0 1 + L 1 1) + t0 * (a0 * L 1 1) +
              t1 * (a0 * L 2 1 + L 3 1) + t0 * t1 * (a0 * L 3 1))
            (W := (a0 * a1 * L 0 0 + a0 * L 2 0 + a1 * L 1 0 + L 3 0) +
              t1 * (a1 * (a0 * L 2 0 + L 3 0)) + t0 * (a0 * (a1 * L 1 0 + L 3 0)) +
              t0 * t1 * (a0 * a1 * L 3 0)) ht
          have heq : (univ.filter fun b : F × F =>
                Fform L (e ((a0, a1), (t0, t1), b)) ≠ 0) =
              univ.filter fun b : F × F =>
                b.1 * b.2 * (L 0 2 + t0 * L 1 2 + t1 * L 2 2 + t0 * t1 * L 3 2) +
                b.1 * ((a1 * L 0 1 + L 2 1) + t0 * (a1 * L 1 1 + L 3 1) +
                  t1 * (a1 * L 2 1) + t0 * t1 * (a1 * L 3 1)) +
                b.2 * ((a0 * L 0 1 + L 1 1) + t0 * (a0 * L 1 1) +
                  t1 * (a0 * L 2 1 + L 3 1) + t0 * t1 * (a0 * L 3 1)) +
                ((a0 * a1 * L 0 0 + a0 * L 2 0 + a1 * L 1 0 + L 3 0) +
                  t1 * (a1 * (a0 * L 2 0 + L 3 0)) +
                  t0 * (a0 * (a1 * L 1 0 + L 3 0)) +
                  t0 * t1 * (a0 * a1 * L 3 0)) ≠ 0 := by
            apply Finset.filter_congr
            intro b _
            obtain ⟨b0, b1⟩ := b
            show Fform L ((t0, a0, b0), (t1, a1, b1)) ≠ 0 ↔ _
            simp only [Fform]
            ring
          rwa [heq])
      calc (Fintype.card F - 1) ^ 4
          = (Fintype.card F - 1) ^ 2 * (Fintype.card F - 1) ^ 2 := by ring
        _ ≤ #(univ.filter fun t : F × F =>
              L 0 2 + t.1 * L 1 2 + t.2 * L 2 2 + t.1 * t.2 * L 3 2 ≠ 0) *
              (Fintype.card F - 1) ^ 2 :=
            Nat.mul_le_mul_right _ hN
        _ ≤ #(univ.filter fun w : (F × F) × (F × F) =>
              Fform L (e ((a0, a1), w)) ≠ 0) := h
    have h := card_filter_prod_ge
      (fun w : ((F × F) × (F × F) × (F × F)) => Fform L (e w) ≠ 0)
      univ ((Fintype.card F - 1) ^ 4) (fun a _ => hfiber_a a)
    have hcard : (univ : Finset (F × F)).card = Fintype.card F ^ 2 := by
      simp [Fintype.card_prod, pow_two]
    rw [hcard] at h
    exact h
  by_cases h0 : ∃ k, L k 0 ≠ 0
  · -- Case 2: some `L k 0 ≠ 0`; group as ((β₀,β₁),(θ₀,θ₁),(α₀,α₁)).
    let e : ((F × F) × (F × F) × (F × F)) ≃ ((F × F × F) × (F × F × F)) :=
      { toFun := fun w => ((w.2.1.1, w.2.2.1, w.1.1), (w.2.1.2, w.2.2.2, w.1.2))
        invFun := fun u => ((u.1.2.2, u.2.2.2), (u.1.1, u.2.1), (u.1.2.1, u.2.2.1))
        left_inv := fun ⟨⟨b0, b1⟩, ⟨t0, t1⟩, ⟨a0, a1⟩⟩ => rfl
        right_inv := fun ⟨⟨t0, a0, b0⟩, ⟨t1, a1, b1⟩⟩ => rfl }
    apply card_filter_ge_of_equiv e
    have hN : (Fintype.card F - 1) ^ 2 ≤
        #(univ.filter fun t : F × F =>
          L 0 0 + t.1 * L 1 0 + t.2 * L 2 0 + t.1 * t.2 * L 3 0 ≠ 0) := by
      apply card_filter_bilin_ne
      obtain ⟨k, hk⟩ := h0
      fin_cases k <;> simp_all
    have hfiber_b : ∀ b : F × F, (Fintype.card F - 1) ^ 4 ≤
        #(univ.filter fun w : (F × F) × (F × F) =>
          Fform L (e (b, w)) ≠ 0) := by
      intro b
      obtain ⟨b0, b1⟩ := b
      have h := card_filter_prod_ge
        (fun w : (F × F) × (F × F) => Fform L (e ((b0, b1), w)) ≠ 0)
        (univ.filter fun t : F × F =>
          L 0 0 + t.1 * L 1 0 + t.2 * L 2 0 + t.1 * t.2 * L 3 0 ≠ 0)
        ((Fintype.card F - 1) ^ 2) (fun t ht => by
          simp only [mem_filter, mem_univ, true_and] at ht
          obtain ⟨t0, t1⟩ := t
          have hquad := card_filter_quad_ne (N := L 0 0 + t0 * L 1 0 + t1 * L 2 0 +
              t0 * t1 * L 3 0)
            (U := (b1 * L 0 1 + L 2 0) + t0 * (b1 * L 1 1 + L 3 0) +
              t1 * (b1 * L 2 1) + t0 * t1 * (b1 * L 3 1))
            (V := (b0 * L 0 1 + L 1 0) + t0 * (b0 * L 1 1) +
              t1 * (b0 * L 2 1 + L 3 0) + t0 * t1 * (b0 * L 3 1))
            (W := (b0 * b1 * L 0 2 + b0 * L 2 1 + b1 * L 1 1 + L 3 0) +
              t1 * (b1 * (b0 * L 2 2 + L 3 1)) + t0 * (b0 * (b1 * L 1 2 + L 3 1)) +
              t0 * t1 * (b0 * b1 * L 3 2)) ht
          have heq : (univ.filter fun a : F × F =>
                Fform L (e ((b0, b1), (t0, t1), a)) ≠ 0) =
              univ.filter fun a : F × F =>
                a.1 * a.2 * (L 0 0 + t0 * L 1 0 + t1 * L 2 0 + t0 * t1 * L 3 0) +
                a.1 * ((b1 * L 0 1 + L 2 0) + t0 * (b1 * L 1 1 + L 3 0) +
                  t1 * (b1 * L 2 1) + t0 * t1 * (b1 * L 3 1)) +
                a.2 * ((b0 * L 0 1 + L 1 0) + t0 * (b0 * L 1 1) +
                  t1 * (b0 * L 2 1 + L 3 0) + t0 * t1 * (b0 * L 3 1)) +
                ((b0 * b1 * L 0 2 + b0 * L 2 1 + b1 * L 1 1 + L 3 0) +
                  t1 * (b1 * (b0 * L 2 2 + L 3 1)) +
                  t0 * (b0 * (b1 * L 1 2 + L 3 1)) +
                  t0 * t1 * (b0 * b1 * L 3 2)) ≠ 0 := by
            apply Finset.filter_congr
            intro a _
            obtain ⟨a0, a1⟩ := a
            show Fform L ((t0, a0, b0), (t1, a1, b1)) ≠ 0 ↔ _
            simp only [Fform]
            ring
          rwa [heq])
      calc (Fintype.card F - 1) ^ 4
          = (Fintype.card F - 1) ^ 2 * (Fintype.card F - 1) ^ 2 := by ring
        _ ≤ #(univ.filter fun t : F × F =>
              L 0 0 + t.1 * L 1 0 + t.2 * L 2 0 + t.1 * t.2 * L 3 0 ≠ 0) *
              (Fintype.card F - 1) ^ 2 :=
            Nat.mul_le_mul_right _ hN
        _ ≤ #(univ.filter fun w : (F × F) × (F × F) =>
              Fform L (e ((b0, b1), w)) ≠ 0) := h
    have h := card_filter_prod_ge
      (fun w : ((F × F) × (F × F) × (F × F)) => Fform L (e w) ≠ 0)
      univ ((Fintype.card F - 1) ^ 4) (fun b _ => hfiber_b b)
    have hcard : (univ : Finset (F × F)).card = Fintype.card F ^ 2 := by
      simp [Fintype.card_prod, pow_two]
    rw [hcard] at h
    exact h
  -- Case 3: all `L k 0 = L k 2 = 0`, some `L k 1 ≠ 0`.
  have hL0 : ∀ k, L k 0 = 0 := by
    intro k
    by_contra hk
    exact h0 ⟨k, hk⟩
  have hL2 : ∀ k, L k 2 = 0 := by
    intro k
    by_contra hk
    exact h2 ⟨k, hk⟩
  have h1 : ∃ k, L k 1 ≠ 0 := by
    rcases hL with h | h | h
    · exact absurd h h2
    · exact absurd h h0
    · exact h
  let e : ((F × F) × (F × F) × (F × F)) ≃ ((F × F × F) × (F × F × F)) :=
    { toFun := fun w => ((w.1.1, w.2.2.1, w.2.1.1), (w.1.2, w.2.2.2, w.2.1.2))
      invFun := fun u => ((u.1.1, u.2.1), (u.1.2.2, u.2.2.2), (u.1.2.1, u.2.2.1))
      left_inv := fun ⟨⟨t0, t1⟩, ⟨b0, b1⟩, ⟨a0, a1⟩⟩ => rfl
      right_inv := fun ⟨⟨t0, a0, b0⟩, ⟨t1, a1, b1⟩⟩ => rfl }
  apply card_filter_ge_of_equiv e
  have hN : (Fintype.card F - 1) ^ 2 ≤
      #(univ.filter fun t : F × F =>
        L 0 1 + t.1 * L 1 1 + t.2 * L 2 1 + t.1 * t.2 * L 3 1 ≠ 0) := by
    apply card_filter_bilin_ne
    obtain ⟨k, hk⟩ := h1
    fin_cases k <;> simp_all
  have hfiber_t : ∀ t : F × F,
      t ∈ univ.filter (fun t : F × F =>
        L 0 1 + t.1 * L 1 1 + t.2 * L 2 1 + t.1 * t.2 * L 3 1 ≠ 0) →
      (Fintype.card F ^ 2 - 1) * (Fintype.card F * (Fintype.card F - 1)) ≤
        #(univ.filter fun w : (F × F) × (F × F) => Fform L (e (t, w)) ≠ 0) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    obtain ⟨t0, t1⟩ := t
    set N1 : F := L 0 1 + t0 * L 1 1 + t1 * L 2 1 + t0 * t1 * L 3 1 with hN1
    have h := card_filter_prod_ge
      (fun w : (F × F) × (F × F) => Fform L (e ((t0, t1), w)) ≠ 0)
      (univ.filter fun b : F × F => b ≠ 0)
      (Fintype.card F * (Fintype.card F - 1)) (fun b hb => by
        simp only [mem_filter, mem_univ, true_and] at hb
        obtain ⟨b0, b1⟩ := b
        have hb' : b0 ≠ 0 ∨ b1 ≠ 0 := by
          by_contra hcon
          push Not at hcon
          exact hb (Prod.ext hcon.1 hcon.2)
        have hlin := card_filter_lin_pair_ne
          (A := b1 * N1) (B := b0 * N1)
          (C := b1 * (L 1 1 + t1 * L 3 1) + b0 * (L 2 1 + t0 * L 3 1))
          (by rcases hb' with hb0 | hb1
              · exact Or.inr (mul_ne_zero hb0 ht)
              · exact Or.inl (mul_ne_zero hb1 ht))
        have heq : (univ.filter fun a : F × F =>
              Fform L (e ((t0, t1), (b0, b1), a)) ≠ 0) =
            univ.filter fun a : F × F =>
              (b1 * (L 1 1 + t1 * L 3 1) + b0 * (L 2 1 + t0 * L 3 1)) +
                (b1 * N1) * a.1 + (b0 * N1) * a.2 ≠ 0 := by
          apply Finset.filter_congr
          intro a _
          obtain ⟨a0, a1⟩ := a
          show Fform L ((t0, a0, b0), (t1, a1, b1)) ≠ 0 ↔ _
          simp only [Fform, hL0, hL2, hN1]
          ring
        rw [heq]
        exact le_of_eq hlin.symm)
    have hbcard : (univ.filter fun b : F × F => b ≠ 0).card =
        Fintype.card F ^ 2 - 1 := by
      have : (univ.filter fun b : F × F => b ≠ 0) = univ \ {0} := by
        ext b
        simp
      rw [this]
      simp [Finset.card_sdiff, Fintype.card_prod, pow_two]
    rwa [hbcard] at h
  have h := card_filter_prod_ge
    (fun w : ((F × F) × (F × F) × (F × F)) => Fform L (e w) ≠ 0)
    (univ.filter fun t : F × F =>
      L 0 1 + t.1 * L 1 1 + t.2 * L 2 1 + t.1 * t.2 * L 3 1 ≠ 0)
    ((Fintype.card F ^ 2 - 1) * (Fintype.card F * (Fintype.card F - 1)))
    hfiber_t
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  calc Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4
      ≤ (Fintype.card F - 1) ^ 2 *
          ((Fintype.card F ^ 2 - 1) * (Fintype.card F * (Fintype.card F - 1))) := by
        obtain ⟨r, hr⟩ : ∃ r, Fintype.card F = r + 1 :=
          ⟨Fintype.card F - 1, by omega⟩
        rw [hr]
        simp only [Nat.add_sub_cancel]
        have h1 : (r + 1) ^ 2 - 1 = r * (r + 2) := by
          have h2 : (r + 1) ^ 2 = r * (r + 2) + 1 := by ring
          omega
        rw [h1]
        calc (r + 1) ^ 2 * r ^ 4 = r ^ 4 * ((r + 1) * (r + 1)) := by ring
          _ ≤ r ^ 4 * ((r + 1) * (r + 2)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
          _ = r ^ 2 * (r * (r + 2) * ((r + 1) * r)) := by ring
    _ ≤ #(univ.filter fun t : F × F =>
          L 0 1 + t.1 * L 1 1 + t.2 * L 2 1 + t.1 * t.2 * L 3 1 ≠ 0) *
          ((Fintype.card F ^ 2 - 1) * (Fintype.card F * (Fintype.card F - 1))) :=
        Nat.mul_le_mul_right _ hN
    _ ≤ #(univ.filter fun w : ((F × F) × (F × F) × (F × F)) =>
          Fform L (e w) ≠ 0) := h


/-- Coefficient three of a polynomial of degree `< 4` as a Lagrange sum. -/
lemma coeff_three_eq_sum_lam {x : Fin 4 → F} (hx : Function.Injective x)
    {P : F[X]} (hP : P.degree < 4) :
    P.coeff 3 = ∑ j, lam x j * P.eval (x j) := by
  have h := Lagrange.coeff_eq_sum (s := univ) (v := x) hx.injOn (P := P) (by
    simpa using hP)
  have h' : P.coeff 3 = ∑ i, P.eval (x i) / ∏ j ∈ univ.erase i, (x i - x j) := by
    simpa using h
  rw [h']
  apply Finset.sum_congr rfl
  intro j _
  rw [lam, div_eq_mul_inv, mul_comm]

/-- Degree drops by one when the top coefficient vanishes. -/
lemma degree_le_of_coeff_eq_zero {P : F[X]} {n : ℕ}
    (hdeg : P.degree ≤ n + 1) (hcoeff : P.coeff (n + 1) = 0) :
    P.degree ≤ n := by
  rw [Polynomial.degree_le_iff_coeff_zero] at hdeg ⊢
  intro m hm
  by_cases hmn : m = n + 1
  · rw [hmn]; exact hcoeff
  · apply hdeg
    have : n + 1 < m := by
      have hm' : n < m := by exact_mod_cast hm
      omega
    exact_mod_cast this

/-- A quadratic's Lagrange sum vanishes. -/
lemma sum_lam_eval_eq_zero {x : Fin 4 → F} (hx : Function.Injective x)
    {P : F[X]} (hP : P.degree ≤ 2) :
    ∑ j, lam x j * P.eval (x j) = 0 := by
  rw [← coeff_three_eq_sum_lam hx (lt_of_le_of_lt hP (by norm_num))]
  exact Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_le_of_lt hP (by norm_num))

/-- Degree `< 4` implies degree `≤ 3`. -/
lemma degree_le_three_of_lt_four {P : F[X]} (hP : P.degree < 4) :
    P.degree ≤ 3 := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  have hm' : 3 < m := by exact_mod_cast hm
  exact Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le hP (by exact_mod_cast (by omega : 4 ≤ m)))

/-- Vanishing Lagrange sum gives a quadratic interpolant. -/
lemma exists_quadratic_of_sum_lam_eq_zero {x : Fin 4 → F}
    (hx : Function.Injective x) {g : Fin 4 → F}
    (h : ∑ j, lam x j * g j = 0) :
    ∃ P : F[X], P.degree ≤ 2 ∧ ∀ j, P.eval (x j) = g j := by
  classical
  refine ⟨Lagrange.interpolate univ x g, ?_, fun j =>
    Lagrange.eval_interpolate_at_node g hx.injOn (Finset.mem_univ j)⟩
  have hdeg : (Lagrange.interpolate univ x g).degree < 4 := by
    have h := Lagrange.degree_interpolate_lt (s := univ) g hx.injOn
    have hc : (univ : Finset (Fin 4)).card = 4 := by decide
    rw [hc] at h
    exact h
  apply degree_le_of_coeff_eq_zero (n := 2)
  · exact degree_le_three_of_lt_four hdeg
  · rw [coeff_three_eq_sum_lam hx hdeg]
    simp only [Lagrange.eval_interpolate_at_node g hx.injOn (Finset.mem_univ _)]
    exact h

/-- If all moments vanish, all columns are equal. -/
lemma columns_equal_of_Lval_eq_zero {x : Fin 4 → F} (hx : Function.Injective x)
    {f : Fin 4 → Fin 4 → F}
    (hL : ∀ k m, m < 3 → Lval x f k m = 0) :
    ∀ k j j', f k j = f k j' := by
  classical
  intro k j j'
  set Q : F[X] := Lagrange.interpolate univ x (f k) with hQ
  have heval : ∀ j, Q.eval (x j) = f k j := fun j =>
    Lagrange.eval_interpolate_at_node (f k) hx.injOn (Finset.mem_univ j)
  have hdeg4 : Q.degree < 4 := by
    have h := Lagrange.degree_interpolate_lt (s := univ) (f k) hx.injOn
    have hc : (univ : Finset (Fin 4)).card = 4 := by decide
    rw [hc] at h
    exact h
  have hsum : ∀ m, ∑ j, lam x j * (X ^ m * Q).eval (x j) = Lval x f k m := by
    intro m
    rw [Lval]
    apply Finset.sum_congr rfl
    intro j _
    simp only [heval, eval_mul, eval_pow, eval_X]
    ring
  have hcoeff3 : Q.coeff 3 = 0 := by
    rw [coeff_three_eq_sum_lam hx hdeg4]
    have := hsum 0
    simp only [pow_zero, one_mul] at this
    rw [this]
    exact hL k 0 (by norm_num)
  have hdeg2 : Q.degree ≤ 2 :=
    degree_le_of_coeff_eq_zero (degree_le_three_of_lt_four hdeg4) hcoeff3
  have hcoeff2 : Q.coeff 2 = 0 := by
    have hdeg : (X * Q : F[X]).degree < 4 := by
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h1 : (X : F[X]).degree ≤ 1 := Polynomial.degree_X_le
      have h2 := add_le_add h1 hdeg2
      refine lt_of_le_of_lt h2 ?_
      norm_num
    have h := coeff_three_eq_sum_lam hx hdeg
    rw [Polynomial.coeff_X_mul] at h
    rw [h]
    have hsum1 := hsum 1
    simp only [pow_one] at hsum1
    rw [hsum1]
    exact hL k 1 (by norm_num)
  have hdeg1 : Q.degree ≤ 1 :=
    degree_le_of_coeff_eq_zero hdeg2 hcoeff2
  have hcoeff1 : Q.coeff 1 = 0 := by
    have hdeg : (X ^ 2 * Q : F[X]).degree < 4 := by
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have h1 : (X ^ 2 : F[X]).degree ≤ 2 := Polynomial.degree_X_pow_le 2
      have h2 := add_le_add h1 hdeg1
      refine lt_of_le_of_lt h2 ?_
      norm_num
    have h := coeff_three_eq_sum_lam hx hdeg
    have hcoeff : (X ^ 2 * Q : F[X]).coeff 3 = Q.coeff 1 := by
      rw [pow_two, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]
    rw [hcoeff] at h
    rw [h, hsum 2]
    exact hL k 2 (by norm_num)
  have hdeg0 : Q.degree ≤ 0 :=
    degree_le_of_coeff_eq_zero hdeg1 hcoeff1
  have hQC : Q = C (Q.coeff 0) := Polynomial.degree_le_zero_iff.mp hdeg0
  have hj := heval j
  have hj' := heval j'
  rw [hQC] at hj hj'
  simp only [eval_C] at hj hj'
  rw [← hj, ← hj']

/-- Moments of the attainment family `f k j = x j`. -/
lemma Lval_attain {x : Fin 4 → F} (hx : Function.Injective x)
    (k : Fin 4) {m : ℕ} (hm : m < 3) :
    Lval x (fun _ j => x j) k m = if m = 2 then 1 else 0 := by
  have hdeg : (X ^ (m + 1) : F[X]).degree < 4 := by
    refine lt_of_le_of_lt (Polynomial.degree_X_pow_le _) ?_
    have : m + 1 < 4 := by omega
    exact_mod_cast this
  have h := coeff_three_eq_sum_lam hx hdeg
  have hsum : ∑ j, lam x j * (X ^ (m + 1) : F[X]).eval (x j) =
      Lval x (fun _ j => x j) k m := by
    rw [Lval]
    apply Finset.sum_congr rfl
    intro j _
    simp only [eval_mul, eval_pow, eval_X, pow_succ]
    ring
  rw [hsum] at h
  rw [← h]
  by_cases hm2 : m = 2
  · rw [hm2]
    simp
  · simp [hm2, Polynomial.coeff_X_pow, show ¬ (3 = m + 1) by omega]

/-- `Fform` on the attainment family. -/
lemma Fform_attain {x : Fin 4 → F} (hx : Function.Injective x)
    (u : (F × F × F) × (F × F × F)) :
    Fform (Lval x (fun _ j => x j)) u =
      u.1.2.2 * u.2.2.2 * (1 + u.1.1) * (1 + u.2.1) := by
  obtain ⟨⟨t0, a0, b0⟩, ⟨t1, a1, b1⟩⟩ := u
  simp only [Fform, Lval_attain hx _ (by norm_num : (0:ℕ) < 3),
    Lval_attain hx _ (by norm_num : (1:ℕ) < 3),
    Lval_attain hx _ (by norm_num : (2:ℕ) < 3)]
  norm_num
  ring

variable {ι : Type*} [Fintype ι]

/-- Folded word in `gval` form. -/
lemma foldWords_eq_gval (domain : ι ↪ F) (c : Fin 2 → F × F × F)
    (f : Fin 4 → ι → F) (i : ι) :
    ReedSolomon.foldWords domain 2 c f i =
      gval (fun k => f k i) (c 0, c 1) (domain i) := by
  simp [ReedSolomon.foldWords, ReedSolomon.foldRows, ReedSolomon.foldRoundWords,
    ReedSolomon.equalDegreeWord, Fin.evens, Fin.odds, Fin.tail, gval]
  ring

/-- Evaluation of folded polynomials in `gval` form. -/
lemma foldPolynomials_eval_eq_gval (c : Fin 2 → F × F × F)
    (W : Fin 4 → F[X]) (xv : F) :
    (ReedSolomon.foldPolynomials 2 c W).eval xv =
      gval (fun k => (W k).eval xv) (c 0, c 1) xv := by
  simp [ReedSolomon.foldPolynomials, ReedSolomon.foldRows,
    ReedSolomon.foldRoundPolynomials, ReedSolomon.affineMultiplier,
    Fin.evens, Fin.odds, Fin.tail, gval]
  ring

/-- Folding constant witnesses gives degree at most two. -/
lemma foldPolynomials_degree_le_two (c : Fin 2 → F × F × F)
    (W : Fin 4 → F[X]) (hW : ∀ k, (W k).degree ≤ 0) :
    (ReedSolomon.foldPolynomials 2 c W).degree ≤ 2 := by
  have hw : ∀ k, W k = C ((W k).coeff 0) := fun k =>
    Polynomial.degree_le_zero_iff.mp (hW k)
  have hW' : ReedSolomon.foldPolynomials 2 c W =
      ReedSolomon.foldPolynomials 2 c (fun k => C ((W k).coeff 0)) := by
    congr 1
    funext k
    exact hw k
  rw [hW']
  simp [ReedSolomon.foldPolynomials, ReedSolomon.foldRows,
    ReedSolomon.foldRoundPolynomials, ReedSolomon.affineMultiplier,
    Fin.evens, Fin.odds]
  compute_degree


/-- Filtered-card equality along an equivalence. -/
lemma card_filter_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : β → Prop) [DecidablePred p] [DecidablePred fun a => p (e a)] :
    #(univ.filter p) = #(univ.filter fun a => p (e a)) := by
  apply Finset.card_bij (fun b _ => e.symm b)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    rwa [Equiv.apply_symm_apply]
  · intro b _ b' _ hb
    exact e.symm.injective hb
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨e a, ha, by simp⟩

section Exceptional

variable {domain : ι ↪ F} (e : Fin 4 ≃ ι)

/-- Exceptional challenges satisfy `F = 0`. -/
lemma Fform_eq_zero_of_exceptional (hcard : Fintype.card ι = 4)
    {c : Fin 2 → F × F × F} {f : Fin (2 ^ 2) → ι → F}
    (h : ReedSolomon.IsFoldingExceptional domain 0 2 2 c f) :
    Fform (Lval (fun j => domain (e j)) (fun k j => f k (e j))) (c 0, c 1) = 0 := by
  obtain ⟨P, hPdeg, S, hS, hScard, _⟩ := h
  have hx : Function.Injective (fun j => domain (e j)) :=
    domain.injective.comp e.injective
  have hSuniv : S = univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ S
    simp only [hcard] at hle
    rw [hcard]
    omega
  have hP2 : P.degree ≤ 2 := by simpa using hPdeg
  have hsum := sum_lam_eval_eq_zero hx hP2
  rw [← sum_lam_gval]
  have heq : ∑ j, lam (fun j => domain (e j)) j *
        gval (fun k => f k (e j)) (c 0, c 1) (domain (e j)) =
      ∑ j, lam (fun j => domain (e j)) j * P.eval (domain (e j)) := by
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    have hPj := hS (e j) (by rw [hSuniv]; exact Finset.mem_univ _)
    rw [hPj, foldWords_eq_gval]
  rw [heq]
  exact hsum

/-- If `F = 0` and columns are distinct, the challenge is exceptional. -/
lemma exceptional_of_Fform_eq_zero (hcard : Fintype.card ι = 4)
    {c : Fin 2 → F × F × F} {f : Fin (2 ^ 2) → ι → F}
    (hF : Fform (Lval (fun j => domain (e j)) (fun k j => f k (e j)))
      (c 0, c 1) = 0)
    (hdist : ∀ j j', j ≠ j' → ∃ k : Fin (2 ^ 2), f k (e j) ≠ f k (e j')) :
    ReedSolomon.IsFoldingExceptional domain 0 2 2 c f := by
  classical
  have hx : Function.Injective (fun j => domain (e j)) :=
    domain.injective.comp e.injective
  have hsum : ∑ j, lam (fun j => domain (e j)) j *
      gval (fun k => f k (e j)) (c 0, c 1) (domain (e j)) = 0 := by
    rw [sum_lam_gval]
    exact hF
  obtain ⟨P, hPdeg, hPeval⟩ := exists_quadratic_of_sum_lam_eq_zero hx hsum
  refine ⟨P, by simpa using hPdeg, univ, ?_, by simp [hcard], ?_⟩
  · intro i _
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [hPeval j, foldWords_eq_gval]
  · rintro ⟨W, hWdeg, _hWfold, hloss⟩
    simp only [Nat.cast_zero] at hWdeg
    set Lset : Finset ι := {i ∈ univ | ∃ k, (W k).eval (domain i) ≠ f k i}
      with hLset
    have hcomp : 1 < (univ \ Lset).card := by
      rw [Finset.card_sdiff]
      simp only [card_univ, hcard, Finset.inter_univ]
      have : Lset.card ≤ 2 := hloss
      omega
    obtain ⟨i, hi, i', hi', hii'⟩ := Finset.one_lt_card.mp hcomp
    rw [Finset.mem_sdiff] at hi hi'
    obtain ⟨j, rfl⟩ := e.surjective i
    obtain ⟨j', rfl⟩ := e.surjective i'
    have hne : j ≠ j' := fun h => hii' (by rw [h])
    obtain ⟨k, hk⟩ := hdist j j' hne
    apply hk
    have hWk : W k = C ((W k).coeff 0) :=
      Polynomial.degree_le_zero_iff.mp (hWdeg k)
    have hagree : ∀ i : ι, i ∉ Lset → (W k).eval (domain i) = f k i := by
      intro i hi
      by_contra hne'
      exact hi (by
        rw [hLset]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, k, hne'⟩)
    have h1 := hagree (e j) hi.2
    have h2 := hagree (e j') hi'.2
    rw [hWk] at h1 h2
    simp only [eval_C] at h1 h2
    rw [← h1, ← h2]

/-- If all columns are equal, no challenge is exceptional. -/
lemma not_exceptional_of_columns_equal (e : Fin 4 ≃ ι) (hcard : Fintype.card ι = 4)
    {c : Fin 2 → F × F × F} {f : Fin (2 ^ 2) → ι → F}
    (hcol : ∀ k i i', f k i = f k i') :
    ¬ ReedSolomon.IsFoldingExceptional domain 0 2 2 c f := by
  classical
  rintro ⟨P, hPdeg, S, hS, hScard, hno⟩
  apply hno
  have hx : Function.Injective (fun j => domain (e j)) :=
    domain.injective.comp e.injective
  have hSuniv : S = univ := by
    apply Finset.eq_univ_of_card
    have hle := Finset.card_le_univ S
    simp only [hcard] at hle
    rw [hcard]
    omega
  set W : Fin (2 ^ 2) → F[X] := fun k => C (f k (e 0)) with hW
  refine ⟨W, fun k => by rw [hW]; exact Polynomial.degree_C_le, ?_, ?_⟩
  · -- Both polynomials are quadratic and agree at the four points.
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq (s := univ)
      (v := fun j => domain (e j)) hx.injOn
    · have hdeg := foldPolynomials_degree_le_two c W (fun k => by rw [hW]; exact Polynomial.degree_C_le)
      refine lt_of_le_of_lt hdeg ?_
      have hc : (univ : Finset (Fin 4)).card = 4 := by decide
      rw [hc]
      norm_num
    · have hP2 : P.degree ≤ 2 := by simpa using hPdeg
      refine lt_of_le_of_lt hP2 ?_
      have hc : (univ : Finset (Fin 4)).card = 4 := by decide
      rw [hc]
      norm_num
    · intro j _
      have hPj := hS (e j) (by rw [hSuniv]; exact Finset.mem_univ _)
      rw [foldPolynomials_eval_eq_gval, hPj, foldWords_eq_gval]
      congr 1
      funext k
      simp [hW, hcol k (e 0) (e j)]
  · have hempty : {i ∈ S | ∃ k, (W k).eval (domain i) ≠ f k i} = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨k, hk⟩ := hi.2
      apply hk
      simp [hW, hcol k (e 0) i]
    rw [hempty]
    simp

/-- Equivalence between challenges and pairs of triples. -/
def challengeEquiv : (Fin 2 → F × F × F) ≃ ((F × F × F) × (F × F × F)) where
  toFun c := (c 0, c 1)
  invFun u := ![u.1, u.2]
  left_inv c := by
    funext j
    fin_cases j <;> simp
  right_inv u := by
    obtain ⟨u1, u2⟩ := u
    simp

open Classical in
/-- Upper bound on bad challenges for arbitrary received words. -/
lemma card_bad_le (e : Fin 4 ≃ ι) (hcard : Fintype.card ι = 4)
    (f : Fin (2 ^ 2) → ι → F) :
    #(univ.filter fun c : Fin 2 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain 0 2 2 c f) ≤
      Fintype.card F ^ 6 - Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 := by
  classical
  have hx : Function.Injective (fun j => domain (e j)) :=
    domain.injective.comp e.injective
  by_cases hL : ∃ k m, m < 3 ∧
      Lval (fun j => domain (e j)) (fun k j => f k (e j)) k m ≠ 0
  · have hgood : Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 ≤
        #(univ.filter fun u : (F × F × F) × (F × F × F) =>
          Fform (Lval (fun j => domain (e j)) (fun k j => f k (e j))) u ≠ 0) := by
      apply count_Fform_ge
      obtain ⟨k, m, hm, hk⟩ := hL
      interval_cases m
      · exact Or.inr (Or.inl ⟨k, hk⟩)
      · exact Or.inr (Or.inr ⟨k, hk⟩)
      · exact Or.inl ⟨k, hk⟩
    have hbad_le : #(univ.filter fun c : Fin 2 → F × F × F =>
          ReedSolomon.IsFoldingExceptional domain 0 2 2 c f) ≤
        #(univ.filter fun u : (F × F × F) × (F × F × F) =>
          Fform (Lval (fun j => domain (e j)) (fun k j => f k (e j))) u = 0) := by
      rw [card_filter_eq_of_equiv challengeEquiv.symm
        (fun c => ReedSolomon.IsFoldingExceptional domain 0 2 2 c f)]
      apply Finset.card_le_card
      intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      change ReedSolomon.IsFoldingExceptional domain 0 2 2 ![u.1, u.2] f at hu
      have h := Fform_eq_zero_of_exceptional e hcard hu
      simpa using h
    have hsplit := Finset.card_filter_add_card_filter_not
      (fun u : (F × F × F) × (F × F × F) =>
        Fform (Lval (fun j => domain (e j)) (fun k j => f k (e j))) u ≠ 0)
      (s := univ)
    have htotal : (univ : Finset ((F × F × F) × (F × F × F))).card =
        Fintype.card F ^ 6 := by
      simp [Fintype.card_prod]
      ring
    rw [htotal] at hsplit
    simp only [not_not] at hsplit
    omega
  · have hL0 : ∀ k m, m < 3 →
        Lval (fun j => domain (e j)) (fun k j => f k (e j)) k m = 0 := by
      intro k m hm
      by_contra hk
      exact hL ⟨k, m, hm, hk⟩
    have hcol : ∀ k i i', f k i = f k i' := by
      intro k i i'
      obtain ⟨j, rfl⟩ := e.surjective i
      obtain ⟨j', rfl⟩ := e.surjective i'
      exact columns_equal_of_Lval_eq_zero hx hL0 k j j'
    have hempty : (univ.filter fun c : Fin 2 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain 0 2 2 c f) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      simp only [mem_filter, mem_univ, true_and] at hc
      exact not_exceptional_of_columns_equal e hcard hcol hc
    rw [hempty]
    simp

open Classical in
/-- Bad-challenge count for the attainment family. -/
lemma card_bad_attain (e : Fin 4 ≃ ι) (hcard : Fintype.card ι = 4) :
    #(univ.filter fun c : Fin 2 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain 0 2 2 c
          (fun _ i => domain i)) =
      Fintype.card F ^ 6 - Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 := by
  classical
  have hx : Function.Injective (fun j => domain (e j)) :=
    domain.injective.comp e.injective
  have hdist : ∀ j j', j ≠ j' → ∃ k : Fin (2 ^ 2),
      (fun _ i => domain i) k (e j) ≠ (fun _ i => domain i) k (e j') := by
    intro j j' hjj
    exact ⟨0, fun h => hjj (hx h)⟩
  have hbad_eq : #(univ.filter fun c : Fin 2 → F × F × F =>
        ReedSolomon.IsFoldingExceptional domain 0 2 2 c
          (fun _ i => domain i)) =
      #(univ.filter fun u : (F × F × F) × (F × F × F) =>
        Fform (Lval (fun j => domain (e j))
          (fun k j => (fun _ i => domain i) k (e j))) u = 0) := by
    rw [card_filter_eq_of_equiv challengeEquiv.symm
      (fun c => ReedSolomon.IsFoldingExceptional domain 0 2 2 c
        (fun _ i => domain i))]
    apply Finset.card_bij (fun u _ => u)
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      change ReedSolomon.IsFoldingExceptional domain 0 2 2 ![u.1, u.2]
        (fun _ i => domain i) at hu
      have h := Fform_eq_zero_of_exceptional e hcard hu
      simpa using h
    · intro u _ u' _ h
      exact h
    · intro u hu
      simp only [mem_filter, mem_univ, true_and, challengeEquiv] at hu ⊢
      refine ⟨u, ?_, rfl⟩
      -- u = (c 0, c 1) for c = ![u.1, u.2]
      have hF : Fform (Lval (fun j => domain (e j))
            (fun k j => (fun _ i => domain i) k (e j)))
          ((![u.1, u.2] : Fin 2 → F × F × F) 0,
            (![u.1, u.2] : Fin 2 → F × F × F) 1) = 0 := by
        simpa using hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        exceptional_of_Fform_eq_zero e hcard hF hdist⟩
  have hgood : #(univ.filter fun u : (F × F × F) × (F × F × F) =>
        Fform (Lval (fun j => domain (e j))
          (fun k j => (fun _ i => domain i) k (e j))) u ≠ 0) =
      Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 := by
    let g : ((F × F) × (F × F × F × F)) ≃ ((F × F × F) × (F × F × F)) :=
      { toFun := fun w => ((w.2.2.2.1, w.1.1, w.2.1), (w.2.2.2.2, w.1.2, w.2.2.1))
        invFun := fun u => ((u.1.2.1, u.2.2.1),
          (u.1.2.2, u.2.2.2, u.1.1, u.2.1))
        left_inv := fun ⟨⟨a0, a1⟩, ⟨b0, b1, t0, t1⟩⟩ => rfl
        right_inv := fun ⟨⟨t0, a0, b0⟩, ⟨t1, a1, b1⟩⟩ => rfl }
    rw [card_filter_eq_of_equiv g]
    have hset : (univ.filter fun w : (F × F) × (F × F × F × F) =>
          Fform (Lval (fun j => domain (e j))
            (fun k j => (fun _ i => domain i) k (e j))) (g w) ≠ 0) =
        univ ×ˢ ((univ \ {0}) ×ˢ (univ \ {0}) ×ˢ
          (univ \ {-1}) ×ˢ (univ \ {-1})) := by
      ext w
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1, t0, t1⟩⟩ := w
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_sdiff,
        mem_singleton]
      have hF := Fform_attain hx ((t0, a0, b0), (t1, a1, b1))
      show Fform (Lval (fun j => domain (e j))
            (fun k j => (fun _ i => domain i) k (e j)))
          ((t0, a0, b0), (t1, a1, b1)) ≠ 0 ↔ _
      rw [show (fun k j => (fun _ i => domain i) k (e j)) =
          (fun _ j => domain (e j)) from rfl] at hF ⊢
      rw [hF]
      have h1 : (1 + t0 = 0) ↔ t0 = -1 := by
        constructor <;> intro h <;> linear_combination h
      have h2 : (1 + t1 = 0) ↔ t1 = -1 := by
        constructor <;> intro h <;> linear_combination h
      simp [h1, h2]
      tauto
    rw [hset, Finset.card_product, Finset.card_product, Finset.card_product,
      Finset.card_product]
    simp [Finset.card_sdiff, Fintype.card_prod]
    ring
  have hsplit := Finset.card_filter_add_card_filter_not
    (fun u : (F × F × F) × (F × F × F) =>
      Fform (Lval (fun j => domain (e j))
        (fun k j => (fun _ i => domain i) k (e j))) u ≠ 0)
    (s := univ)
  have htotal : (univ : Finset ((F × F × F) × (F × F × F))).card =
      Fintype.card F ^ 6 := by
    simp [Fintype.card_prod]
    ring
  rw [htotal, hgood] at hsplit
  simp only [not_not] at hsplit
  have hsplit' : Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 +
        #(univ.filter fun u : (F × F × F) × (F × F × F) =>
          Fform (Lval (fun j => domain (e j))
            (fun k j => (fun _ i => domain i) k (e j))) u = 0) =
      Fintype.card F ^ 6 := hsplit
  rw [hbad_eq]
  have hle_nat : Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 ≤
      Fintype.card F ^ 6 := by
    calc Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4
        ≤ Fintype.card F ^ 2 * Fintype.card F ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 4)
      _ = Fintype.card F ^ 6 := by ring
  omega

end Exceptional

/-- Exact folding error in the cell `r = 2, d = 0, n = 4, A = 2`. -/
theorem result : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type) [Fintype ι] (domain : ι ↪ F), Fintype.card ι = 4 →
    ReedSolomon.foldingMcaError domain 2 0 2 =
      ENNReal.ofReal (1 - ((Fintype.card F : ℝ) - 1) ^ 4 /
        (Fintype.card F : ℝ) ^ 4) := by
  intro F _ _ _ ι _ domain hcard
  classical
  set e : Fin 4 ≃ ι := (Fintype.equivFinOfCardEq hcard).symm with he
  have hq : 4 ≤ Fintype.card F := by
    have h := Fintype.card_le_of_injective domain domain.injective
    rw [hcard] at h
    exact h
  have hqR : (0 : ℝ) < Fintype.card F := by
    have : 0 < Fintype.card F := by omega
    exact_mod_cast this
  have hle_nat : Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 ≤
      Fintype.card F ^ 6 := by
    calc Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4
        ≤ Fintype.card F ^ 2 * Fintype.card F ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 4)
      _ = Fintype.card F ^ 6 := by ring
  have hratio : ∀ n : ℕ, n ≤ Fintype.card F ^ 6 -
        Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 →
      (n : ℝ) / (Fintype.card F : ℝ) ^ 6 ≤
        1 - ((Fintype.card F : ℝ) - 1) ^ 4 / (Fintype.card F : ℝ) ^ 4 := by
    intro n hn
    have hnR : (n : ℝ) ≤ (Fintype.card F : ℝ) ^ 6 -
        (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 := by
      have hcast : ((Fintype.card F ^ 6 -
          Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 : ℕ) : ℝ) =
          (Fintype.card F : ℝ) ^ 6 -
            (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 := by
        simp only [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hn
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ 6)]
    have heq : (1 - ((Fintype.card F : ℝ) - 1) ^ 4 /
        (Fintype.card F : ℝ) ^ 4) * (Fintype.card F : ℝ) ^ 6 =
        (Fintype.card F : ℝ) ^ 6 -
          (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 := by
      field_simp
    rw [heq]
    exact hnR
  apply le_antisymm
  · unfold ReedSolomon.foldingMcaError
    apply iSup_le
    intro f
    apply ENNReal.ofReal_le_ofReal
    have hbad := card_bad_le (domain := domain) e hcard f
    have h := hratio _ hbad
    simpa using h
  · have hle := ReedSolomon.le_foldingMcaError domain 2 0 2
      (fun _ i => domain i)
    refine le_trans ?_ hle
    apply ENNReal.ofReal_le_ofReal
    have hbad := card_bad_attain (domain := domain) e hcard
    have h := hratio _ (le_of_eq hbad)
    -- equality of ratios: both sides equal via the same computation
    have heq : ((#(univ.filter fun c : Fin 2 → F × F × F =>
          ReedSolomon.IsFoldingExceptional domain 0 2 2 c
            (fun _ i => domain i)) : ℝ) /
        (Fintype.card F : ℝ) ^ (3 * 2)) =
        1 - ((Fintype.card F : ℝ) - 1) ^ 4 / (Fintype.card F : ℝ) ^ 4 := by
      rw [hbad]
      have hcast : ((Fintype.card F ^ 6 -
          Fintype.card F ^ 2 * (Fintype.card F - 1) ^ 4 : ℕ) : ℝ) =
          (Fintype.card F : ℝ) ^ 6 -
            (Fintype.card F : ℝ) ^ 2 * ((Fintype.card F : ℝ) - 1) ^ 4 := by
        simp only [Nat.cast_sub hle_nat, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      rw [hcast]
      field_simp
      ring
    rw [heq]

end FoldA2
