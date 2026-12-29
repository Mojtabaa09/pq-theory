/-
Gap-two glue (Muse 1): hS and hL clauses for
GapTwoRootWiring.root_of_inputs, from GapTwoInputs4448.N_values /
L_values (#4448 root taken as explicit hypothesis h4448, to be
discharged by the credited dependency GapTwoParity.result at
packaging) plus Muse 3 trace facts, via Muse 4 hS_of_inputs /
hL_of_inputs.  Final theorem feeds all four inputs.
-/
import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

namespace GapTwoGlue

theorem hS_clause (h4448 : GapTwoInputs4448.GapTwoParityResult.{0}) :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
      1 ≤ k → 2 ≤ r → Fintype.card F = 2 ^ r → (2 : F) = 0 →
      ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
      let q : ℕ := Fintype.card F
      let a : F := h.coeff (k + 1) / h.coeff (k + 2)
      let b : F := h.coeff k / h.coeff (k + 2)
      let agree : (Fin k → F) → ℕ := fun f =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
      let _L : ℕ := (Finset.univ.filter
        (fun f : Fin k → F => agree f = k + 2)).card
      let Nm : F → F → ℕ := fun α β =>
        ((Finset.univ.powersetCard (k + 1)).filter (fun T : Finset F =>
          ∑ x ∈ T, x = α ∧
          (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1) = β)).card
      let S : ℕ := ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)
      let Q : ℕ := 2 ^ (r - 2)
      let e : ℕ := 2 ^ ((r - 2) / 2)
      let d : ℕ := (r % 2) * e
      let κ : ℂ := Complex.I ^ (r % 2)
      let Pr : Polynomial ℂ :=
        (((1 : ℕ) : Polynomial ℂ) + Polynomial.X) ^ (Q + e) *
        (((1 : ℕ) : Polynomial ℂ) - Polynomial.C Complex.I * Polynomial.X) ^ (Q + d) *
        (((1 : ℕ) : Polynomial ℂ) - Polynomial.X) ^ (Q - e) *
        (((1 : ℕ) : Polynomial ℂ) + Polynomial.C Complex.I * Polynomial.X) ^ (Q - d)
      let p1 : ℂ := Pr.coeff (k + 1)
      let _p2 : ℂ := Pr.coeff (k + 2)
      let C1 : ℕ := Nat.choose q (k + 1)
      let _C2 : ℕ := Nat.choose q (k + 2)
      let _H2 : ℕ := Nat.choose (q / 2) ((k + 2) / 2)
      let tr : F := ∑ i ∈ Finset.range r, (b / a ^ 2) ^ (2 ^ i)
      (k % 4 = 0 → a = 0 →
        (q : ℂ) * (S : ℂ) = (C1 : ℂ)) ∧
      (k % 4 = 0 → a ≠ 0 → tr = 0 →
        (q : ℂ) * (S : ℂ)
          = (C1 : ℂ) + ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1) ∧
      (k % 4 = 0 → a ≠ 0 → tr ≠ 0 →
        (q : ℂ) * (S : ℂ)
          = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1) ∧
      (k % 4 = 1 → b = a ^ 2 →
        2 * (q : ℂ) * (S : ℂ)
          = 2 * (C1 : ℂ) + (-1 : ℂ) ^ r * ((q : ℂ) - 1) * ((2 : ℂ) * κ * p1)) ∧
      (k % 4 = 1 → b ≠ a ^ 2 →
        2 * (q : ℂ) * (S : ℂ)
          = 2 * (C1 : ℂ) + (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) * κ * p1)) ∧
      (k % 4 = 2 → a ≠ 0 →
        (q : ℂ) * (S : ℂ) = (C1 : ℂ)) ∧
      (k % 4 = 2 → a = 0 → b = 0 →
        (q : ℂ) * (S : ℂ)
          = (C1 : ℂ) + ((q : ℂ) - 1)
              * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)) ∧
      (k % 4 = 2 → a = 0 → b ≠ 0 →
        (q : ℂ) * (S : ℂ)
          = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1) ∧
      (k % 4 = 2 + 1 → b = 0 →
        (q : ℂ) * (S : ℂ) = (C1 : ℂ) + ((q : ℂ) - 1) * p1) ∧
      (k % 4 = 2 + 1 → b ≠ 0 →
        (q : ℂ) * (S : ℂ) = (C1 : ℂ) - p1) := by
  intro F _ _ _ k r hk hr hq h2 h hh
  have hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ GapTwoTrace.Tr r c = 0 :=
    fun c => (GapTwoTrace.T5_artin_schreier h2 hq c).symm
  have hN := GapTwoInputs4448.N_values h4448 h2 hk hr hq hAS
    (Nm := fun α β => ((Finset.univ.powersetCard (k + 1)).filter
      (fun T : Finset F => ∑ x ∈ T, x = α ∧
        (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1) = β)).card)
    (fun α β => rfl)
  have h := GapTwoRootWiring.hS_of_inputs (F := F) (k := k) (r := r)
    (q := Fintype.card F)
    (S := ∑ t : F, ((Finset.univ.powersetCard (k + 1)).filter
      (fun T : Finset F => ∑ x ∈ T,
          x = (h.coeff (k + 1) / h.coeff (k + 2)) + t ∧
        (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1)
          = (h.coeff k / h.coeff (k + 2))
            + (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2)).card)
    (C1 := Nat.choose (Fintype.card F) (k + 1))
    (H1 := Nat.choose (Fintype.card F / 2) ((k + 1) / 2))
    (e := 2 ^ ((r - 2) / 2)) (d := (r % 2) * 2 ^ ((r - 2) / 2))
    (κ := Complex.I ^ (r % 2))
    (p1 := (GapTwoInputs4448.PrPoly r).coeff (k + 1))
    (a := h.coeff (k + 1) / h.coeff (k + 2))
    (b := h.coeff k / h.coeff (k + 2))
    (Tr := GapTwoTrace.Tr r)
    hr rfl hq h2 rfl hAS
    (fun x y => GapTwoTrace.T1_add h2 x y)
    (fun z => GapTwoTrace.T2_sq hq z)
    (fun z => GapTwoTrace.T3_mem h2 hq z)
    (GapTwoTrace.T4_fiber_card h2 hq 0 (Or.inl rfl))
    (GapTwoTrace.T4_fiber_card h2 hq 1 (Or.inr rfl))
    (GapTwoTrace.tr_one_eq h2)
    hN.1 hN.2.1 hN.2.2.1 hN.2.2.2
  exact h

theorem hL_clause (h4448 : GapTwoInputs4448.GapTwoParityResult.{0}) :
    ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
      1 ≤ k → 2 ≤ r → Fintype.card F = 2 ^ r → (2 : F) = 0 →
      ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
      let q : ℕ := Fintype.card F
      let a : F := h.coeff (k + 1) / h.coeff (k + 2)
      let b : F := h.coeff k / h.coeff (k + 2)
      let agree : (Fin k → F) → ℕ := fun f =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
      let L : ℕ := (Finset.univ.filter
        (fun f : Fin k → F => agree f = k + 2)).card
      let Nm : F → F → ℕ := fun α β =>
        ((Finset.univ.powersetCard (k + 1)).filter (fun T : Finset F =>
          ∑ x ∈ T, x = α ∧
          (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1) = β)).card
      let _S : ℕ := ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)
      let Q : ℕ := 2 ^ (r - 2)
      let e : ℕ := 2 ^ ((r - 2) / 2)
      let d : ℕ := (r % 2) * e
      let κ : ℂ := Complex.I ^ (r % 2)
      let Pr : Polynomial ℂ :=
        (((1 : ℕ) : Polynomial ℂ) + Polynomial.X) ^ (Q + e) *
        (((1 : ℕ) : Polynomial ℂ) - Polynomial.C Complex.I * Polynomial.X) ^ (Q + d) *
        (((1 : ℕ) : Polynomial ℂ) - Polynomial.X) ^ (Q - e) *
        (((1 : ℕ) : Polynomial ℂ) + Polynomial.C Complex.I * Polynomial.X) ^ (Q - d)
      let _p1 : ℂ := Pr.coeff (k + 1)
      let p2 : ℂ := Pr.coeff (k + 2)
      let _C1 : ℕ := Nat.choose q (k + 1)
      let C2 : ℕ := Nat.choose q (k + 2)
      let H2 : ℕ := Nat.choose (q / 2) ((k + 2) / 2)
      let tr : F := ∑ i ∈ Finset.range r, (b / a ^ 2) ^ (2 ^ i)
      (k % 4 = 0 → a = 0 →
        (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - ((q : ℂ) - 1) * (H2 : ℂ)) ∧
      (k % 4 = 0 → a ≠ 0 → tr = 0 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ) + (H2 : ℂ) + (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) ∧
      (k % 4 = 0 → a ≠ 0 → tr ≠ 0 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ) + (H2 : ℂ) - (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) ∧
      (k % 4 = 1 → b = a ^ 2 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ) + ((q : ℂ) - 1)
              * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
      (k % 4 = 1 → b ≠ a ^ 2 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ)
            - (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
      (k % 4 = 2 → a ≠ 0 →
        (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - (H2 : ℂ)) ∧
      (k % 4 = 2 → a = 0 → b = 0 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ)
            + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) ∧
      (k % 4 = 2 → a = 0 → b ≠ 0 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ) - (q : ℂ) * p2) ∧
      (k % 4 = 2 + 1 → b = 0 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ) + ((q : ℂ) - 1)
              * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
      (k % 4 = 2 + 1 → b ≠ 0 →
        (q : ℂ) ^ 2 * (L : ℂ)
          = (C2 : ℂ)
            - (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) := by
  intro F _ _ _ k r hk hr hq h2 h hh
  have hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ GapTwoTrace.Tr r c = 0 :=
    fun c => (GapTwoTrace.T5_artin_schreier h2 hq c).symm
  have hLv := GapTwoInputs4448.L_values h4448 h2 hk hr hq hAS h hh
  have h := GapTwoRootWiring.hL_of_inputs (F := F) (k := k) (r := r)
    (q := Fintype.card F)
    (L := (Finset.univ.filter (fun f : Fin k → F =>
      (Finset.univ.filter (fun x : F =>
        (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card)
    (C2 := Nat.choose (Fintype.card F) (k + 2))
    (H2 := Nat.choose (Fintype.card F / 2) ((k + 2) / 2))
    (e := 2 ^ ((r - 2) / 2)) (d := (r % 2) * 2 ^ ((r - 2) / 2))
    (κ := Complex.I ^ (r % 2))
    (p2 := (GapTwoInputs4448.PrPoly r).coeff (k + 2))
    (a := h.coeff (k + 1) / h.coeff (k + 2))
    (b := h.coeff k / h.coeff (k + 2))
    (Tr := GapTwoTrace.Tr r)
    hr hq hLv.1 hLv.2.1 hLv.2.2.1 hLv.2.2.2
    (fun z => GapTwoTrace.T3_mem h2 hq z)
  exact h

theorem root_of_4448 (h4448 : GapTwoInputs4448.GapTwoParityResult.{0}) :
    GapTwoSecondLevelMeas.root_statement :=
  GapTwoRootWiring.root_of_inputs GapTwoH0.h0
    (hS_clause h4448) (hL_clause h4448) GapTwoQ2.q_eq_two_clause

end GapTwoGlue
