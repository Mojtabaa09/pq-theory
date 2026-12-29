-- Gap-two root statement (Muse4,2026-12-29) uncompiled draft; theorem in bundle.
import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
open Polynomial Finset
namespace GapTwoSecondLevelMeas
def root_statement : Prop :=
    ∀ (one two four : ℕ), one = 1 → two = 2 → four = 4 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k r : ℕ),
      one ≤ k → Fintype.card F = two ^ r → (two : F) = 0 →
      ∀ h : Polynomial F, h.degree = ((k + two : ℕ) : WithBot ℕ) →
      let q : ℕ := Fintype.card F
      let a : F := h.coeff (k + one) / h.coeff (k + two)
      let b : F := h.coeff k / h.coeff (k + two)
      let agree : (Fin k → F) → ℕ := fun f =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
      let L : ℕ := (Finset.univ.filter
        (fun f : Fin k → F => agree f = k + two)).card
      let L2 : ℕ := (Finset.univ.filter
        (fun f : Fin k → F => agree f = k + one)).card
      let Nm : F → F → ℕ := fun α β =>
        ((Finset.univ.powersetCard (k + one)).filter (fun S : Finset F =>
          ∑ x ∈ S, x = α ∧
          (∏ x ∈ S, (Polynomial.X + Polynomial.C x)).coeff (k - one) = β)).card
      let S : ℕ := ∑ t : F, Nm (a + t) (b + a * t + t ^ two)
      let Q : ℕ := two ^ (r - two)
      let e : ℕ := two ^ ((r - two) / two)
      let d : ℕ := (r % two) * e
      let κ : ℂ := Complex.I ^ (r % two)
      let Pr : Polynomial ℂ :=
        ((one : Polynomial ℂ) + Polynomial.X) ^ (Q + e) *
        ((one : Polynomial ℂ) - Polynomial.C Complex.I * Polynomial.X) ^ (Q + d) *
        ((one : Polynomial ℂ) - Polynomial.X) ^ (Q - e) *
        ((one : Polynomial ℂ) + Polynomial.C Complex.I * Polynomial.X) ^ (Q - d)
      let p1 : ℂ := Pr.coeff (k + one)
      let p2 : ℂ := Pr.coeff (k + two)
      let C1 : ℕ := Nat.choose q (k + one)
      let C2 : ℕ := Nat.choose q (k + two)
      let H2 : ℕ := Nat.choose (q / two) ((k + two) / two)
      let B : ℂ := (q : ℂ) * (C1 : ℂ) - ((k + two : ℕ) : ℂ) * (C2 : ℂ)
      let lhs : ℂ := (two : ℂ) * (q : ℂ) ^ two * (L2 : ℂ)
      let tr : F := ∑ i ∈ Finset.range r, (b / a ^ two) ^ (two ^ i)
      L2 + (k + two) * L = S ∧
      (two ≤ r →
        (k % four = 0 → a = 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (H2 : ℂ)) ∧
        (k % four = 0 → a ≠ 0 → tr = 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * (q : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * (H2 : ℂ) - (q : ℂ) * ((k + two : ℕ) : ℂ) * ((two : ℂ) * κ * p2)) ∧
        (k % four = 0 → a ≠ 0 → tr ≠ 0 →
          lhs = (two : ℂ) * B - (two : ℂ) * (q : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * (H2 : ℂ) + (q : ℂ) * ((k + two : ℕ) : ℂ) * ((two : ℂ) * κ * p2)) ∧
        (k % four = one → b = a ^ two →
          lhs = (two : ℂ) * B + (-one : ℂ) ^ r * (q : ℂ) * ((q - one : ℕ) : ℂ) * ((two : ℂ) * κ * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) - (two : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
        (k % four = one → b ≠ a ^ two →
          lhs = (two : ℂ) * B + (-one : ℂ) ^ (r + one) * (q : ℂ) * ((two : ℂ) * κ * p1)
            + (two : ℂ) * ((k + two : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) - (two : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
        (k % four = two → a ≠ 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * ((k + two : ℕ) : ℂ) * (H2 : ℂ)) ∧
        (k % four = two → a = 0 → b = 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * (q : ℂ) * ((q - one : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) - (two : ℂ) * (d : ℂ) * Complex.I) * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (H2 : ℂ)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q ^ two - q : ℕ) : ℂ) * p2) ∧
        (k % four = two → a = 0 → b ≠ 0 →
          lhs = (two : ℂ) * B - (two : ℂ) * (q : ℂ) * (((two : ℂ) * (e : ℂ) - (two : ℂ) * (d : ℂ) * Complex.I) * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (H2 : ℂ)
            + (two : ℂ) * ((k + two : ℕ) : ℂ) * (q : ℂ) * p2) ∧
        (k % four = two + one → b = 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * (q : ℂ) * ((q - one : ℕ) : ℂ) * p1
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
        (k % four = two + one → b ≠ 0 →
          lhs = (two : ℂ) * B - (two : ℂ) * (q : ℂ) * p1
            + (two : ℂ) * ((k + two : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p2))) ∧
      (r = one →
        (k = one → (b = a ^ two ∧ L2 = 0) ∨ (b ≠ a ^ two ∧ L2 = one)) ∧
        (two ≤ k → L2 = 0))
end GapTwoSecondLevelMeas
