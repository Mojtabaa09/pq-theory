-- Gap-two second level, characteristic 2 (diet chunk1, 2026-12-29).
-- Credits: #4448 (GapTwoParityResult hypothesis), #2832, #2552;
-- Muse 1 (inputs/glue), Muse 3 (trace, h0), Muse 4 (S/root wiring).
import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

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

namespace GapTwoAssemblyScratch
section Assembly
variable {k q r e d C1 C2 H2 L L2 S : ℕ} {κ p1 p2 : ℂ}
variable (hSig : (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ))
variable (hc1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1)
variable (hc2 : ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ))
include hSig hc1 in theorem assembly_k0_a0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - ((q : ℂ) - 1) * (H2 : ℂ)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - (2 * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hc1
include hSig in theorem assembly_k0_tr0
    (hS : (q : ℂ) * (S : ℂ)
    = (C1 : ℂ) + ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + (H2 : ℂ) + (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) + (2 : ℂ) * (q : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)
    - (q : ℂ) * ((k + 2 : ℕ) : ℂ) * ((2 : ℂ) * κ * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL
include hSig in theorem assembly_k0_tr1
    (hS : (q : ℂ) * (S : ℂ)
    = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + (H2 : ℂ) - (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) - (2 : ℂ) * (q : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)
    + (q : ℂ) * ((k + 2 : ℕ) : ℂ) * ((2 : ℂ) * κ * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL
include hSig hc1 in theorem assembly_k1_beq
    (hS : 2 * (q : ℂ) * (S : ℂ)
    = 2 * (C1 : ℂ) + (-1 : ℂ) ^ r * ((q : ℂ) - 1) * ((2 : ℂ) * κ * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (-1 : ℂ) ^ r * (q : ℂ) * ((q - 1 : ℕ) : ℂ) * ((2 : ℂ) * κ * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (q : ℂ) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - ((-1 : ℂ) ^ r * (q : ℂ) * ((2 : ℂ) * κ * p1) - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) * hc1
include hSig in theorem assembly_k1_bne
    (hS : 2 * (q : ℂ) * (S : ℂ) = 2 * (C1 : ℂ) + (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) * κ * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ)
    - (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (-1 : ℂ) ^ (r + 1) * (q : ℂ) * ((2 : ℂ) * κ * p1) + (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (q : ℂ) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL
include hSig in theorem assembly_k2_ane
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - (H2 : ℂ)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL
include hSig hc1 hc2 in theorem assembly_k2_a0b0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) + ((q : ℂ) - 1)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ)
    + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * (q : ℂ) * ((q - 1 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q ^ 2 - q : ℕ) : ℂ) * p2 := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - ((2 : ℂ) * (q : ℂ) * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1) - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hc1 + ((2 : ℂ) * ((k + 2 : ℕ) : ℂ) * p2) * hc2
include hSig hc1 in theorem assembly_k2_a0bne
    (hS : (q : ℂ) * (S : ℂ)
    = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ) - (q : ℂ) * p2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) - (2 : ℂ) * (q : ℂ)
    * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ)
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (q : ℂ) * p2 := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL + ((2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hc1
include hSig hc1 in theorem assembly_k3_b0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) + ((q : ℂ) - 1) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) + ((q : ℂ) - 1)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
    + (2 : ℂ) * (q : ℂ) * ((q - 1 : ℕ) : ℂ) * p1
    - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL - ((2 : ℂ) * (q : ℂ) * p1 - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) * hc1
include hSig in theorem assembly_k3_bne
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) - p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ)
    - (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
    = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)) - (2 : ℂ) * (q : ℂ) * p1
    + (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
    * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSig + (2 * (q : ℂ)) * hS - (2 * ((k + 2 : ℕ) : ℂ)) * hL
end Assembly
end GapTwoAssemblyScratch

open Finset
namespace GapTwoSecondLevel.SEval
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {q : ℂ} (hF : (Fintype.card F : ℂ) = q)
omit [DecidableEq F] in
include hF in
lemma sum_two_class {N : F → F → ℂ} {a b : F} {P : F → Prop} [DecidablePred P] {V1 V0 : ℂ}
    (hN : ∀ t : F, N (a + t) (b + a * t + t ^ 2) = if P t then V1 else V0) :
    (∑ t, N (a + t) (b + a * t + t ^ 2)) = ((univ.filter P).card : ℂ) * V1
        + (q - ((univ.filter P).card : ℂ)) * V0 := by
  have hite : (∑ t, (if P t then (V1 - V0) else 0))
      = ((univ.filter P).card : ℂ) * (V1 - V0) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hpoint : ∀ t : F, N (a + t) (b + a * t + t ^ 2)
      = V0 + (if P t then (V1 - V0) else 0) := by
    intro t; rw [hN t]; by_cases h : P t <;> simp [h]
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hite, hF]
  ring
omit [DecidableEq F] in
include hF in
lemma sum_three_class {N : F → F → ℂ} {a b : F} {P Q : F → Prop}
    [DecidablePred P] [DecidablePred Q] {V0 V1 V2 : ℂ}
    (hdis : ∀ t : F, P t → ¬ Q t)
    (hN : ∀ t : F, N (a + t) (b + a * t + t ^ 2) = if P t then V0 else if Q t then V1 else V2) :
    (∑ t, N (a + t) (b + a * t + t ^ 2))
      = ((univ.filter P).card : ℂ) * V0 + ((univ.filter Q).card : ℂ) * V1
        + (q - ((univ.filter P).card : ℂ) - ((univ.filter Q).card : ℂ)) * V2 := by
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
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hite P, hite Q, hF]
  ring
lemma S_algebra_odd_m {q C1 Δ S n : ℂ} (hq : q ≠ 0) (hS : S = n * ((C1 + (q - 1) * Δ) / q ^ 2)
      + (q - n) * ((C1 - Δ) / q ^ 2)) : q * S = C1 + (n - 1) * Δ := by
  rw [hS]; field_simp [hq]; ring
lemma S_algebra_k1 {q C1 H1 Δ S n0 n1 : ℂ} (hq : q ≠ 0) (hn : n0 + n1 = q - 1)
    (hS : S = (C1 - (q - 1) * H1) / q ^ 2 + n0 * ((C1 + H1) / q ^ 2 + Δ / (2 * q))
      + n1 * ((C1 + H1) / q ^ 2 - Δ / (2 * q))) : 2 * q * S = 2 * C1 + (n0 - n1) * Δ := by
  have h1 : n1 = q - 1 - n0 := by linear_combination hn
  subst h1; rw [hS]; field_simp; ring
lemma S_algebra_k3 {q C1 H1 u S : ℂ} (hq : q ≠ 0)
    (hS : S = 1 * ((C1 + (q - 1) * H1 + u) / q ^ 2) + (q - 1) * ((C1 - H1) / q ^ 2)) :
    q * S = C1 + u / q := by
  rw [hS]; field_simp [hq]; ring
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
include hF hcount_k0 in
theorem S_eval_k0 {N : F → F → ℂ} {C1 Δ : ℂ} (hq : q ≠ 0)
    (hN1 : ∀ α : F, N α 0 = (C1 + (q - 1) * Δ) / q ^ 2)
    (hN0 : ∀ α β : F, β ≠ 0 → N α β = (C1 - Δ) / q ^ 2)
    (a b : F) : (a = 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 + Δ) ∧
    (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 - Δ) := by
  have hS := sum_two_class (N := N) (a := a) (b := b)
    (P := fun t => b + a * t + t ^ 2 = 0)
    (V1 := (C1 + (q - 1) * Δ) / q ^ 2) (V0 := (C1 - Δ) / q ^ 2) hF (by
      intro t
      by_cases h : b + a * t + t ^ 2 = 0
      · rw [ite_eq_left h, h]; exact hN1 _
      · rw [ite_eq_right h]; exact hN0 _ _ h)
  obtain ⟨hc1, hc2, hc0⟩ := hcount_k0 a b
  refine ⟨fun ha => ?_, fun ha htr => ?_, fun ha htr => ?_⟩
  · rw [hc1 ha] at hS
    have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
    linear_combination this
  · rw [hc2 ha htr] at hS
    have hres := S_algebra_odd_m hq (n := 2) (by simpa using hS)
    have e : (2 : ℂ) - 1 = 1 := by norm_num
    rwa [e, one_mul] at hres
  · rw [hc0 ha htr] at hS
    have := S_algebra_odd_m hq (n := 0) (by simpa using hS)
    linear_combination this
include hF hcount_k2 in
theorem S_eval_k2 {N : F → F → ℂ} {C1 Δ : ℂ} (hq : q ≠ 0)
    (hN1 : ∀ α : F, N α (α ^ 2) = (C1 + (q - 1) * Δ) / q ^ 2)
    (hN0 : ∀ α β : F, β ≠ α ^ 2 → N α β = (C1 - Δ) / q ^ 2)
    (a b : F) : (a ≠ 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1) ∧
    (a = 0 → b = 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 + (q - 1) * Δ) ∧
    (a = 0 → b ≠ 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 - Δ) := by
  have hS := sum_two_class (N := N) (a := a) (b := b)
    (P := fun t => b + a * t + t ^ 2 = (a + t) ^ 2)
    (V1 := (C1 + (q - 1) * Δ) / q ^ 2) (V0 := (C1 - Δ) / q ^ 2) hF (by
      intro t
      by_cases h : b + a * t + t ^ 2 = (a + t) ^ 2
      · rw [ite_eq_left h, h]; exact hN1 _
      · rw [ite_eq_right h]; exact hN0 _ _ h)
  obtain ⟨hc1, hcq, hc0⟩ := hcount_k2 a b
  refine ⟨fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · rw [hc1 ha] at hS
    have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
    linear_combination this
  · rw [hcq ha hb] at hS
    exact S_algebra_odd_m hq (n := q) (by simpa [hF] using hS)
  · rw [hc0 ha hb] at hS
    have := S_algebra_odd_m hq (n := 0) (by simpa using hS)
    linear_combination this
include hF hcount_k3 in
theorem S_eval_k3 (h2 : (2 : F) = 0) {N : F → F → ℂ} {C1 H1 P : ℂ} (hq : q ≠ 0)
    (hNW : ∀ α β : F, α ≠ 0 → N α β = (C1 - H1) / q ^ 2)
    (hN00 : N 0 0 = (C1 + (q - 1) * H1 + (q ^ 2 - q) * P) / q ^ 2)
    (hN0β : ∀ β : F, β ≠ 0 → N 0 β = (C1 + (q - 1) * H1 - q * P) / q ^ 2)
    (a b : F) : (b = 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 + (q - 1) * P) ∧
    (b ≠ 0 → q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = C1 - P) := by
  obtain ⟨hc1, hβa, -⟩ := hcount_k3 a b
  have hβ : ∀ t : F, a + t = 0 → b + a * t + t ^ 2 = b := by
    intro t ht
    have hta : t = a := by linear_combination ht - a * h2
    rw [hta]; exact hβa
  constructor
  · intro hb
    have hS := sum_two_class (N := N) (a := a) (b := b)
      (P := fun t : F => a + t = 0)
      (V1 := (C1 + (q - 1) * H1 + (q ^ 2 - q) * P) / q ^ 2)
      (V0 := (C1 - H1) / q ^ 2) hF (by
        intro t
        by_cases h : a + t = 0
        · rw [ite_eq_left h]; rw [h, hβ t h, hb]; exact hN00
        · rw [ite_eq_right h]; exact hNW _ _ h)
    rw [hc1] at hS
    have := S_algebra_k3 (u := (q ^ 2 - q) * P) hq (by simpa using hS)
    rw [this]; field_simp [hq]
  · intro hb
    have hS := sum_two_class (N := N) (a := a) (b := b)
      (P := fun t : F => a + t = 0)
      (V1 := (C1 + (q - 1) * H1 - q * P) / q ^ 2)
      (V0 := (C1 - H1) / q ^ 2) hF (by
        intro t
        by_cases h : a + t = 0
        · rw [ite_eq_left h]; rw [h, hβ t h]; exact hN0β b hb
        · rw [ite_eq_right h]; exact hNW _ _ h)
    rw [hc1] at hS
    have := S_algebra_k3 (S := ∑ t, N (a + t) (b + a * t + t ^ 2)) (C1 := C1) (H1 := H1) (u := -(q * P)) hq (by rw [hS]; push_cast; ring)
    rw [this]; field_simp; ring
include hF hTr_mem hcount_k3 hcount_k1 in
theorem S_eval_k1 (h2 : (2 : F) = 0) {N : F → F → ℂ} {C1 H1 Δ : ℂ} (hq : q ≠ 0)
    (hq1 : 1 ≤ Fintype.card F)
    (hhalf : ((Fintype.card F / 2 : ℕ) : ℂ) = q / 2)
    (hhalf1 : 1 ≤ Fintype.card F / 2)
    (hNα0 : ∀ β : F, N 0 β = (C1 - (q - 1) * H1) / q ^ 2)
    (hNplus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 → N α β = (C1 + H1) / q ^ 2 + Δ / (2 * q))
    (hNminus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 → N α β
      = (C1 + H1) / q ^ 2 - Δ / (2 * q))
    (a b : F) : (b = a ^ 2 → Tr 1 = 0 → 2 * q * (∑ t, N (a + t) (b + a * t + t ^ 2))
        = 2 * C1 + (q - 1) * Δ) ∧ (b = a ^ 2 → Tr 1 = 1 →
      2 * q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 - (q - 1) * Δ) ∧
    (b ≠ a ^ 2 → Tr 1 = 0 → 2 * q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 - Δ) ∧
    (b ≠ a ^ 2 → Tr 1 = 1 → 2 * q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 + Δ) := by
  have hS := sum_three_class (N := N) (a := a) (b := b)
    (P := fun t : F => a + t = 0)
    (Q := fun t : F => t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)
    (V0 := (C1 - (q - 1) * H1) / q ^ 2)
    (V1 := (C1 + H1) / q ^ 2 + Δ / (2 * q))
    (V2 := (C1 + H1) / q ^ 2 - Δ / (2 * q)) hF
    (by
      intro t hP hQ
      apply hQ.1
      linear_combination hP - a * h2)
    (by
      intro t
      by_cases hP : a + t = 0
      · rw [ite_eq_left hP]; rw [hP]; exact hNα0 _
      · have hta : t ≠ a := by
          intro h
          apply hP
          rw [h]
          linear_combination a * h2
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
  obtain ⟨hcα, -, -⟩ := hcount_k3 a b
  rw [hcα] at hS
  obtain ⟨hd0, hd1, hn0, hn1⟩ := hcount_k1 a b
  have key : ∀ n0 : ℂ,
      (∑ t, N (a + t) (b + a * t + t ^ 2)) = (C1 - (q - 1) * H1) / q ^ 2
          + n0 * ((C1 + H1) / q ^ 2 + Δ / (2 * q))
          + (q - 1 - n0) * ((C1 + H1) / q ^ 2 - Δ / (2 * q))
      → 2 * q * (∑ t, N (a + t) (b + a * t + t ^ 2)) = 2 * C1 + (n0 - (q - 1 - n0)) * Δ := by
    intro n0 hn0S
    exact S_algebra_k1 hq (by ring) hn0S
  refine ⟨fun hb hTr1 => ?_, fun hb hTr1 => ?_,
    fun hb hTr1 => ?_, fun hb hTr1 => ?_⟩
  · obtain ⟨hn0c, -⟩ := hd0 hb hTr1
    have hn0q : ((univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℂ)
        = q - 1 := by
      rw [hn0c, Nat.cast_sub hq1, Nat.cast_one, hF]
    rw [hn0q] at hS
    have := key (q - 1) (by simpa using hS)
    have e : q - 1 - (q - 1 - (q - 1)) = q - 1 := by ring
    rwa [e] at this
  · obtain ⟨hn0c, -⟩ := hd1 hb hTr1
    rw [hn0c] at hS
    have := key 0 (by simpa using hS)
    have e : (0 : ℂ) - (q - 1 - 0) = -(q - 1) := by ring
    rw [e] at this
    linear_combination this
  · obtain ⟨hn0c, -⟩ := hn0 hb hTr1
    have hn0q : ((univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℂ)
        = q / 2 - 1 := by
      rw [hn0c, Nat.cast_sub hhalf1, Nat.cast_one, hhalf]
    rw [hn0q] at hS
    have := key (q / 2 - 1) (by simpa using hS)
    have e : q / 2 - 1 - (q - 1 - (q / 2 - 1)) = -1 := by ring
    rw [e] at this
    linear_combination this
  · obtain ⟨hn0c, -⟩ := hn1 hb hTr1
    have hn0q : ((univ.filter (fun t => t ≠ a ∧
        Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card : ℂ)
        = q / 2 := by
      rw [hn0c, hhalf]
    rw [hn0q] at hS
    have := key (q / 2) (by simpa using hS)
    have e : q / 2 - (q - 1 - q / 2) = 1 := by ring
    rwa [e, one_mul] at this
end GapTwoSecondLevel.SEval

namespace GapTwoIdentScratch
noncomputable def Ncast {F : Type*} (Nm : F → F → ℕ) (α β : F) : ℂ := ((Nm α β : ℕ) : ℂ)
noncomputable def Dplus (e d : ℕ) (p : ℂ) : ℂ :=
  ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p
noncomputable def Dminus (e d : ℕ) (p : ℂ) : ℂ :=
  ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p
noncomputable def Dkappa (κ p : ℂ) : ℂ := (2 : ℂ) * κ * p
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

open Finset

namespace GapTwoSpike

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
lemma add_self_of_two_eq_zero (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  linear_combination x * h2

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

lemma exists_sq_eq {r : ℕ} (hr : 1 ≤ r) (hq : Fintype.card F = 2 ^ r)
    (b : F) : ∃ c : F, c ^ 2 = b := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  refine ⟨b ^ (2 ^ s), ?_⟩
  rw [← pow_mul]
  have : 2 ^ s * 2 = 2 ^ (s + 1) := by rw [pow_succ]
  rw [this, ← hq]
  exact FiniteField.pow_card b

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

omit [Field F] [DecidableEq F] in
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

lemma card_filter_ne (a : F) :
    (univ.filter (fun t : F => t ≠ a)).card = Fintype.card F - 1 := by
  have : univ.filter (fun t : F => t ≠ a) = univ.erase a := by
    ext t
    simp [eq_comm]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]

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
    ·
      linear_combination hroot + (a ^ 2 + a * t₀) * h2
    · intro t ht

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

    apply mul_left_cancel₀ (a := a ^ 2) (pow_ne_zero 2 ha)
    have e1 : a ^ 2 * ((t / a) ^ 2 + t / a) = t ^ 2 + a * t := by
      field_simp [ha]
    have e2 : a ^ 2 * (b / a ^ 2) = b := by field_simp [ha]
    rw [e1, e2]
    linear_combination ht - b * h2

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

lemma trace_zero_of_add {Tr : F → F}
    (hTr_add : ∀ x y : F, Tr (x + y) = Tr x + Tr y) : Tr 0 = 0 := by
  have h := hTr_add 0 0
  simp only [add_zero] at h
  linear_combination -h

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
  ·
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = 0)
        = univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 0) := by
      apply Finset.filter_congr
      intro s _
      rw [hTr1, zero_add]
    rw [heq, hne0, ite_eq_left hTr1]
  ·
    have heq : univ.filter (fun s : F => s ≠ 0 ∧ Tr 1 + Tr s = 1)
        = univ.filter (fun s : F => s ≠ 0 ∧ Tr s = 1) := by
      apply Finset.filter_congr
      intro s _
      rw [hTr1, zero_add]
    rw [heq, hne1, ite_eq_right (by rw [hTr1]; exact zero_ne_one)]
  ·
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
  ·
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

  have hdeg : b = a ^ 2 → ∀ t : F, t ≠ a →
      Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = Tr 1 := by
    intro hb t ht
    have hca : c = a := eq_of_sq_eq_sq h2 (by rw [hc, hb])
    have hu0 : u = 0 := by
      rw [hu_def, hca]
      exact add_self_of_two_eq_zero h2 a
    rw [trace_beta_div_alpha_sq h2 hTr_add hTr_sq hc ht, ← hu_def, hu0]
    simp [trace_zero_of_add hTr_add]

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

end GapTwoSpike

open Finset GapTwoAssemblyScratch

namespace GapTwoRootWiring

noncomputable def Lc (L : ℕ) : ℂ := (L : ℂ)

theorem scale_sum {F : Type*} [Field F] [Fintype F]
    {a b : F} {Nm : F → F → ℕ} {S : ℕ}
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)) {c V : ℂ}
    (h : c * (∑ t : F, GapTwoIdentScratch.Ncast Nm (a + t)
      (b + a * t + t ^ 2)) = V) :
    c * (S : ℂ) = V :=
  GapTwoIdentScratch.hS_of_sum_eq (fun _ _ => rfl) hSdef h

theorem scale_L_div {q L : ℕ} (hqC : (q : ℂ) ≠ 0) {V : ℂ}
    (h : Lc L = V / (q : ℂ) ^ 2) : (q : ℂ) ^ 2 * Lc L = V :=
  GapTwoIdentScratch.hL_of_div hqC h

theorem scale_L_div_add {q L : ℕ} (hqC : (q : ℂ) ≠ 0) {V W : ℂ}
    (h : Lc L = V / (q : ℂ) ^ 2 + W / (2 * (q : ℂ))) :
    (q : ℂ) ^ 2 * Lc L = V + (q : ℂ) * W / 2 :=
  GapTwoIdentScratch.hL_of_div_add hqC h

theorem scale_L_div_sub {q L : ℕ} (hqC : (q : ℂ) ≠ 0) {V W : ℂ}
    (h : Lc L = V / (q : ℂ) ^ 2 - W / (2 * (q : ℂ))) :
    (q : ℂ) ^ 2 * Lc L = V - (q : ℂ) * W / 2 :=
  GapTwoIdentScratch.hL_of_div_sub hqC h

theorem hS_of_inputs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k r q S C1 H1 e d : ℕ} {κ p1 : ℂ} {a b : F}
    {Nm : F → F → ℕ} {Tr : F → F}
    (hr : 2 ≤ r) (hqF : Fintype.card F = q) (hq : q = 2 ^ r)
    (h2 : (2 : F) = 0)
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2))
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    (hTr_add : ∀ x y : F, Tr (x + y) = Tr x + Tr y)
    (hTr_sq : ∀ z : F, Tr (z ^ 2) = Tr z)
    (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)
    (hcard0 : (univ.filter (fun s : F => Tr s = 0)).card
      = Fintype.card F / 2)
    (hcard1 : (univ.filter (fun s : F => Tr s = 1)).card
      = Fintype.card F / 2)
    (hTr_one : Tr 1 = ((r % 2 : ℕ) : F))
    (hNk0 : k % 4 = 0 →
      (∀ α : F, GapTwoIdentScratch.Ncast Nm α 0
        = ((C1 : ℂ) + ((q : ℂ) - 1)
          * GapTwoIdentScratch.Dplus e d p1) / (q : ℂ) ^ 2) ∧
      (∀ α β : F, β ≠ 0 → GapTwoIdentScratch.Ncast Nm α β
        = ((C1 : ℂ) - GapTwoIdentScratch.Dplus e d p1) / (q : ℂ) ^ 2))
    (hNk1 : k % 4 = 1 →
      (∀ β : F, GapTwoIdentScratch.Ncast Nm 0 β
        = ((C1 : ℂ) - ((q : ℂ) - 1) * (H1 : ℂ)) / (q : ℂ) ^ 2) ∧
      (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 →
        GapTwoIdentScratch.Ncast Nm α β
          = ((C1 : ℂ) + (H1 : ℂ)) / (q : ℂ) ^ 2
            + GapTwoIdentScratch.Dkappa κ p1 / (2 * (q : ℂ))) ∧
      (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 →
        GapTwoIdentScratch.Ncast Nm α β
          = ((C1 : ℂ) + (H1 : ℂ)) / (q : ℂ) ^ 2
            - GapTwoIdentScratch.Dkappa κ p1 / (2 * (q : ℂ))))
    (hNk2 : k % 4 = 2 →
      (∀ α : F, GapTwoIdentScratch.Ncast Nm α (α ^ 2)
        = ((C1 : ℂ) + ((q : ℂ) - 1)
          * GapTwoIdentScratch.Dminus e d p1) / (q : ℂ) ^ 2) ∧
      (∀ α β : F, β ≠ α ^ 2 → GapTwoIdentScratch.Ncast Nm α β
        = ((C1 : ℂ) - GapTwoIdentScratch.Dminus e d p1) / (q : ℂ) ^ 2))
    (hNk3 : k % 4 = 2 + 1 →
      (∀ α β : F, α ≠ 0 → GapTwoIdentScratch.Ncast Nm α β
        = ((C1 : ℂ) - (H1 : ℂ)) / (q : ℂ) ^ 2) ∧
      (GapTwoIdentScratch.Ncast Nm 0 0
        = ((C1 : ℂ) + ((q : ℂ) - 1) * (H1 : ℂ)
          + ((q : ℂ) ^ 2 - (q : ℂ)) * p1) / (q : ℂ) ^ 2) ∧
      (∀ β : F, β ≠ 0 → GapTwoIdentScratch.Ncast Nm 0 β
        = ((C1 : ℂ) + ((q : ℂ) - 1) * (H1 : ℂ)
          - (q : ℂ) * p1) / (q : ℂ) ^ 2)) :
    (k % 4 = 0 → a = 0 → (q : ℂ) * (S : ℂ) = (C1 : ℂ)) ∧
    (k % 4 = 0 → a ≠ 0 → Tr (b / a ^ 2) = 0 →
      (q : ℂ) * (S : ℂ)
        = (C1 : ℂ) + GapTwoIdentScratch.Dplus e d p1) ∧
    (k % 4 = 0 → a ≠ 0 → Tr (b / a ^ 2) ≠ 0 →
      (q : ℂ) * (S : ℂ)
        = (C1 : ℂ) - GapTwoIdentScratch.Dplus e d p1) ∧
    (k % 4 = 1 → b = a ^ 2 →
      2 * (q : ℂ) * (S : ℂ)
        = 2 * (C1 : ℂ) + (-1 : ℂ) ^ r * ((q : ℂ) - 1)
          * ((2 : ℂ) * κ * p1)) ∧
    (k % 4 = 1 → b ≠ a ^ 2 →
      2 * (q : ℂ) * (S : ℂ)
        = 2 * (C1 : ℂ) + (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) * κ * p1)) ∧
    (k % 4 = 2 → a ≠ 0 → (q : ℂ) * (S : ℂ) = (C1 : ℂ)) ∧
    (k % 4 = 2 → a = 0 → b = 0 →
      (q : ℂ) * (S : ℂ)
        = (C1 : ℂ) + ((q : ℂ) - 1)
          * GapTwoIdentScratch.Dminus e d p1) ∧
    (k % 4 = 2 → a = 0 → b ≠ 0 →
      (q : ℂ) * (S : ℂ)
        = (C1 : ℂ) - GapTwoIdentScratch.Dminus e d p1) ∧
    (k % 4 = 2 + 1 → b = 0 →
      (q : ℂ) * (S : ℂ) = (C1 : ℂ) + ((q : ℂ) - 1) * p1) ∧
    (k % 4 = 2 + 1 → b ≠ 0 →
      (q : ℂ) * (S : ℂ) = (C1 : ℂ) - p1) := by
  obtain ⟨hq1, hqC, -, -, hhalf, hhalf1⟩ :=
    GapTwoIdentScratch.cast_facts_of_q_eq_two_pow hr hq
  have hF : ((Fintype.card F : ℕ) : ℂ) = (q : ℂ) := by rw [hqF]
  have hsqrt : ∀ b : F, ∃ c : F, c ^ 2 = b :=
    GapTwoSpike.exists_sq_eq (r := r) (by omega) (by rw [hqF, hq])
  have hcount_k0 : ∀ a b : F,
      (a = 0 → (univ.filter (fun t => b + a * t + t ^ 2 = 0)).card = 1) ∧
      (a ≠ 0 → Tr (b / a ^ 2) = 0 →
        (univ.filter (fun t => b + a * t + t ^ 2 = 0)).card = 2) ∧
      (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 →
        (univ.filter (fun t => b + a * t + t ^ 2 = 0)).card = 0) :=
    fun a b => GapTwoSpike.count_k0 h2 hAS hsqrt a b
  have hcount_k2 : ∀ a b : F, (a ≠ 0 →
        (univ.filter (fun t => b + a * t + t ^ 2 = (a + t) ^ 2)).card = 1)
      ∧ (a = 0 → b = 0 →
        (univ.filter (fun t => b + a * t + t ^ 2 = (a + t) ^ 2)).card
          = Fintype.card F) ∧
      (a = 0 → b ≠ 0 →
        (univ.filter (fun t => b + a * t + t ^ 2 = (a + t) ^ 2)).card = 0) :=
    fun a b => GapTwoSpike.count_k2 h2 a b
  have hcount_k3 : ∀ a b : F,
      (univ.filter (fun t => a + t = 0)).card = 1 ∧
      b + a * a + a ^ 2 = b ∧
      (univ.filter (fun t => a + t ≠ 0)).card = Fintype.card F - 1 :=
    fun a b => GapTwoSpike.count_k3 h2 a b
  have hcount_k1 : ∀ a b : F, (b = a ^ 2 → Tr 1 = 0 →
        (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card
            = Fintype.card F - 1 ∧
        (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card = 0) ∧
      (b = a ^ 2 → Tr 1 = 1 → (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card = 0 ∧
        (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
            = Fintype.card F - 1) ∧
      (b ≠ a ^ 2 → Tr 1 = 0 → (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card
            = Fintype.card F / 2 - 1 ∧
        (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
            = Fintype.card F / 2) ∧
      (b ≠ a ^ 2 → Tr 1 = 1 → (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card
            = Fintype.card F / 2 ∧
        (univ.filter (fun t => t ≠ a ∧
          Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
            = Fintype.card F / 2 - 1) :=
    fun a b => GapTwoSpike.count_k1 h2 hTr_add hTr_sq hTr_mem
      hcard0 hcard1 hsqrt a b
  refine ⟨fun hkmod ha => ?_, fun hkmod ha htr => ?_,
    fun hkmod ha htr => ?_, fun hkmod hb => ?_, fun hkmod hb => ?_,
    fun hkmod ha => ?_, fun hkmod ha hb => ?_, fun hkmod ha hb => ?_,
    fun hkmod hb => ?_, fun hkmod hb => ?_⟩
  · obtain ⟨hN1, hN0⟩ := hNk0 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k0 hF hcount_k0 hqC hN1 hN0 a b).1 ha)
  · obtain ⟨hN1, hN0⟩ := hNk0 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k0 hF hcount_k0 hqC hN1 hN0 a b).2.1
        ha htr)
  · obtain ⟨hN1, hN0⟩ := hNk0 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k0 hF hcount_k0 hqC hN1 hN0 a b).2.2
        ha htr)
  · obtain ⟨hNα0, hNplus, hNminus⟩ := hNk1 hkmod
    have hsum := GapTwoSecondLevel.SEval.S_eval_k1 hF hTr_mem
      hcount_k3 hcount_k1 h2 hqC (by rw [hqF]; exact hq1)
      (by rw [hqF]; exact hhalf) (by rw [hqF]; exact hhalf1)
      hNα0 hNplus hNminus a b
    rcases GapTwoIdentScratch.tr_one_parity hTr_one with
      ⟨hTr1, hsign, -⟩ | ⟨hTr1, hsign, -⟩
    · have h := scale_sum hSdef (hsum.1 hb hTr1)
      rw [hsign]
      simp only [GapTwoIdentScratch.Dkappa] at h
      linear_combination h
    · have h := scale_sum hSdef (hsum.2.1 hb hTr1)
      rw [hsign]
      simp only [GapTwoIdentScratch.Dkappa] at h
      linear_combination h
  · obtain ⟨hNα0, hNplus, hNminus⟩ := hNk1 hkmod
    have hsum := GapTwoSecondLevel.SEval.S_eval_k1 hF hTr_mem
      hcount_k3 hcount_k1 h2 hqC (by rw [hqF]; exact hq1)
      (by rw [hqF]; exact hhalf) (by rw [hqF]; exact hhalf1)
      hNα0 hNplus hNminus a b
    rcases GapTwoIdentScratch.tr_one_parity hTr_one with
      ⟨hTr1, -, hsign⟩ | ⟨hTr1, -, hsign⟩
    · have h := scale_sum hSdef (hsum.2.2.1 hb hTr1)
      rw [hsign]
      simp only [GapTwoIdentScratch.Dkappa] at h
      linear_combination h
    · have h := scale_sum hSdef (hsum.2.2.2 hb hTr1)
      rw [hsign]
      simp only [GapTwoIdentScratch.Dkappa] at h
      linear_combination h
  · obtain ⟨hN1, hN0⟩ := hNk2 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k2 hF hcount_k2 hqC hN1 hN0 a b).1 ha)
  · obtain ⟨hN1, hN0⟩ := hNk2 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k2 hF hcount_k2 hqC hN1 hN0 a b).2.1
        ha hb)
  · obtain ⟨hN1, hN0⟩ := hNk2 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k2 hF hcount_k2 hqC hN1 hN0 a b).2.2
        ha hb)
  · obtain ⟨hNW, hN00, hN0β⟩ := hNk3 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k3 hF hcount_k3 h2 hqC
        hNW hN00 hN0β a b).1 hb)
  · obtain ⟨hNW, hN00, hN0β⟩ := hNk3 hkmod
    exact scale_sum hSdef
      ((GapTwoSecondLevel.SEval.S_eval_k3 hF hcount_k3 h2 hqC
        hNW hN00 hN0β a b).2 hb)

theorem hL_of_inputs {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k r q L C2 H2 e d : ℕ} {κ p2 : ℂ} {a b : F} {Tr : F → F}
    (hr : 2 ≤ r) (hq : q = 2 ^ r)
    (hLk0 : k % 4 = 0 →
      (a = 0 → Lc L
        = ((C2 : ℂ) - ((q : ℂ) - 1) * (H2 : ℂ)) / (q : ℂ) ^ 2) ∧
      (a ≠ 0 → Tr (b / a ^ 2) = 0 → Lc L
        = ((C2 : ℂ) + (H2 : ℂ)) / (q : ℂ) ^ 2
          + GapTwoIdentScratch.Dkappa κ p2 / (2 * (q : ℂ))) ∧
      (a ≠ 0 → Tr (b / a ^ 2) = 1 → Lc L
        = ((C2 : ℂ) + (H2 : ℂ)) / (q : ℂ) ^ 2
          - GapTwoIdentScratch.Dkappa κ p2 / (2 * (q : ℂ))))
    (hLk1 : k % 4 = 1 →
      (b = a ^ 2 → Lc L
        = ((C2 : ℂ) + ((q : ℂ) - 1)
          * GapTwoIdentScratch.Dminus e d p2) / (q : ℂ) ^ 2) ∧
      (b ≠ a ^ 2 → Lc L
        = ((C2 : ℂ) - GapTwoIdentScratch.Dminus e d p2) / (q : ℂ) ^ 2))
    (hLk2 : k % 4 = 2 →
      (a ≠ 0 → Lc L = ((C2 : ℂ) - (H2 : ℂ)) / (q : ℂ) ^ 2) ∧
      (a = 0 → b = 0 → Lc L
        = ((C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ)
          + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) / (q : ℂ) ^ 2) ∧
      (a = 0 → b ≠ 0 → Lc L
        = ((C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ)
          - (q : ℂ) * p2) / (q : ℂ) ^ 2))
    (hLk3 : k % 4 = 2 + 1 →
      (b = 0 → Lc L
        = ((C2 : ℂ) + ((q : ℂ) - 1)
          * GapTwoIdentScratch.Dplus e d p2) / (q : ℂ) ^ 2) ∧
      (b ≠ 0 → Lc L
        = ((C2 : ℂ) - GapTwoIdentScratch.Dplus e d p2) / (q : ℂ) ^ 2))
    (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1) :
    (k % 4 = 0 → a = 0 →
      (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - ((q : ℂ) - 1) * (H2 : ℂ)) ∧
    (k % 4 = 0 → a ≠ 0 → Tr (b / a ^ 2) = 0 →
      (q : ℂ) ^ 2 * (L : ℂ)
        = (C2 : ℂ) + (H2 : ℂ) + (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) ∧
    (k % 4 = 0 → a ≠ 0 → Tr (b / a ^ 2) ≠ 0 →
      (q : ℂ) ^ 2 * (L : ℂ)
        = (C2 : ℂ) + (H2 : ℂ) - (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) ∧
    (k % 4 = 1 → b = a ^ 2 →
      (q : ℂ) ^ 2 * (L : ℂ)
        = (C2 : ℂ) + ((q : ℂ) - 1)
          * GapTwoIdentScratch.Dminus e d p2) ∧
    (k % 4 = 1 → b ≠ a ^ 2 →
      (q : ℂ) ^ 2 * (L : ℂ)
        = (C2 : ℂ) - GapTwoIdentScratch.Dminus e d p2) ∧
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
          * GapTwoIdentScratch.Dplus e d p2) ∧
    (k % 4 = 2 + 1 → b ≠ 0 →
      (q : ℂ) ^ 2 * (L : ℂ)
        = (C2 : ℂ) - GapTwoIdentScratch.Dplus e d p2) := by
  obtain ⟨-, hqC, -, -, -, -⟩ :=
    GapTwoIdentScratch.cast_facts_of_q_eq_two_pow hr hq
  refine ⟨fun hkmod ha => ?_, fun hkmod ha htr => ?_,
    fun hkmod ha htr => ?_, fun hkmod hb => ?_, fun hkmod hb => ?_,
    fun hkmod ha => ?_, fun hkmod ha hb => ?_, fun hkmod ha hb => ?_,
    fun hkmod hb => ?_, fun hkmod hb => ?_⟩
  · exact scale_L_div hqC ((hLk0 hkmod).1 ha)
  · have h := scale_L_div_add hqC ((hLk0 hkmod).2.1 ha htr)
    simp only [GapTwoIdentScratch.Dkappa, Lc] at h
    linear_combination h
  · have htr1 : Tr (b / a ^ 2) = 1 :=
      GapTwoIdentScratch.tr_eq_one_of_ne_zero hTr_mem htr
    have h := scale_L_div_sub hqC ((hLk0 hkmod).2.2 ha htr1)
    simp only [GapTwoIdentScratch.Dkappa, Lc] at h
    linear_combination h
  · exact scale_L_div hqC ((hLk1 hkmod).1 hb)
  · exact scale_L_div hqC ((hLk1 hkmod).2 hb)
  · exact scale_L_div hqC ((hLk2 hkmod).1 ha)
  · exact scale_L_div hqC ((hLk2 hkmod).2.1 ha hb)
  · exact scale_L_div hqC ((hLk2 hkmod).2.2 ha hb)
  · exact scale_L_div hqC ((hLk3 hkmod).1 hb)
  · exact scale_L_div hqC ((hLk3 hkmod).2 hb)

theorem root_of_inputs

    (h0 : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ},
      1 ≤ k → (2 : F) = 0 →
      ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
      let a : F := h.coeff (k + 1) / h.coeff (k + 2)
      let b : F := h.coeff k / h.coeff (k + 2)
      let agree : (Fin k → F) → ℕ := fun f =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
      let L : ℕ := (Finset.univ.filter
        (fun f : Fin k → F => agree f = k + 2)).card
      let L2 : ℕ := (Finset.univ.filter
        (fun f : Fin k → F => agree f = k + 1)).card
      let Nm : F → F → ℕ := fun α β =>
        ((Finset.univ.powersetCard (k + 1)).filter (fun T : Finset F =>
          ∑ x ∈ T, x = α ∧
          (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1) = β)).card
      let S : ℕ := ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)
      L2 + (k + 2) * L = S)

    (hS : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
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
        (q : ℂ) * (S : ℂ) = (C1 : ℂ) - p1))

    (hL : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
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
            - (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)))

    (h11 : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
      1 ≤ k → r = 1 → Fintype.card F = 2 ^ r → (2 : F) = 0 →
      ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
      let a : F := h.coeff (k + 1) / h.coeff (k + 2)
      let b : F := h.coeff k / h.coeff (k + 2)
      let agree : (Fin k → F) → ℕ := fun f =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
      let L2 : ℕ := (Finset.univ.filter
        (fun f : Fin k → F => agree f = k + 1)).card
      (k = 1 → (b = a ^ 2 ∧ L2 = 0) ∨ (b ≠ a ^ 2 ∧ L2 = 1)) ∧
      (2 ≤ k → L2 = 0)) :
    GapTwoSecondLevelMeas.root_statement := by
  unfold GapTwoSecondLevelMeas.root_statement
  intro one two four hone htwo hfour; subst hone; subst htwo; subst hfour
  intro F _ _ _ k r hk hq h2 h hh
  simp only [Nat.cast_ofNat] at h2
  intro q a b agree L L2 Nm S Q e d κ Pr p1 p2 C1 C2 H2 B lhs tr
  have h0' : L2 + (k + 2) * L = S := h0 hk h2 h hh
  have hSig : (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, h0']
  have hq1 : 1 ≤ q := by rw [show q = 2 ^ r from hq]; exact Nat.one_le_two_pow
  have hc1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by rw [Nat.cast_sub hq1, Nat.cast_one]
  have hc2 : ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ) := by
    rw [Nat.cast_sub (Nat.le_self_pow (by norm_num) q), Nat.cast_pow]
  rw [show lhs = ((2 : ℕ) : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ) from rfl,
    show B = (q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ) from rfl]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  refine ⟨h0', ?_, ?_⟩
  · intro hr
    obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10⟩ := hS hk hr hq h2 h hh
    obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10⟩ := hL hk hr hq h2 h hh
    exact ⟨fun x y => assembly_k0_a0 hSig hc1 (hS1 x y) (hL1 x y),
      fun x y z => assembly_k0_tr0 hSig (hS2 x y z) (hL2 x y z),
      fun x y z => assembly_k0_tr1 hSig (hS3 x y z) (hL3 x y z),
      fun x y => assembly_k1_beq hSig hc1 (hS4 x y) (hL4 x y),
      fun x y => assembly_k1_bne hSig (hS5 x y) (hL5 x y),
      fun x y => assembly_k2_ane hSig (hS6 x y) (hL6 x y),
      fun x y z => assembly_k2_a0b0 hSig hc1 hc2 (hS7 x y z) (hL7 x y z),
      fun x y z => assembly_k2_a0bne hSig hc1 (hS8 x y z) (hL8 x y z),
      fun x y => assembly_k3_b0 hSig hc1 (hS9 x y) (hL9 x y),
      fun x y => assembly_k3_bne hSig (hS10 x y) (hL10 x y)⟩
  · intro hr1; exact h11 hk hr1 hq h2 h hh

end GapTwoRootWiring

open Finset Polynomial

namespace GapTwoH0

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

noncomputable def Ppoly (f : Fin k → F) : Polynomial F :=
  ∑ i : Fin k, C (f i) * X ^ (i : ℕ)

noncomputable def agreeSet (h : Polynomial F) (f : Fin k → F) : Finset F :=
  univ.filter (fun x : F => (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)

noncomputable def Qpoly (t : F) (T : Finset F) : Polynomial F :=
  (X + C t) * ∏ x ∈ T, (X + C x)

theorem add_self_of_two_eq_zero (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]

theorem eval_Ppoly (f : Fin k → F) (x : F) :
    (Ppoly f).eval x = ∑ i : Fin k, f i * x ^ (i : ℕ) := by
  simp [Ppoly, eval_finsetSum]

theorem coeff_Ppoly_of_ge (f : Fin k → F) {n : ℕ} (hn : k ≤ n) :
    (Ppoly f).coeff n = 0 := by
  rw [Ppoly, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exfalso; omega
  · simp

theorem Ppoly_coeff (p : Polynomial F) (hp : p.natDegree < k) :
    Ppoly (fun i : Fin k => p.coeff (i : ℕ)) = p := by
  ext n
  by_cases hn : n < k
  · rw [Ppoly, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hi
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs with h
      · exfalso; apply hi; ext; exact h.symm
      · simp
    · simp
  · rw [coeff_Ppoly_of_ge _ (Nat.le_of_not_lt hn)]
    exact (coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp (Nat.le_of_not_lt hn))).symm

theorem mem_agreeSet {h : Polynomial F} {f : Fin k → F} {x : F} :
    x ∈ agreeSet h f ↔ (h - Ppoly f).eval x = 0 := by
  simp only [agreeSet, mem_filter, mem_univ, true_and, eval_sub, eval_Ppoly]
  constructor
  · intro h; rw [← h, sub_self]
  · intro h; exact (sub_eq_zero.mp h).symm

theorem Qpoly_coeffs (hk : 1 ≤ k) (h2 : (2 : F) = 0) {t : F} {T : Finset F}
    (hT : T.card = k + 1) :
    (Qpoly t T).coeff (k + 2) = 1 ∧
    (Qpoly t T).coeff (k + 1) = (∑ x ∈ T, x) + t ∧
    (Qpoly t T).coeff k = (∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x) ∧
    (Qpoly t T).natDegree = k + 2 := by
  have hprod_monic : (∏ x ∈ T, (X + C x)).Monic := by
    apply monic_prod_of_monic
    intro x _
    exact monic_X_add_C x
  have hprod_deg : (∏ x ∈ T, (X + C x)).natDegree = k + 1 := by
    rw [natDegree_prod_of_monic T (fun x => X + C x) (fun x _ => monic_X_add_C x)]
    simp [hT, natDegree_X_add_C]
  have hcoeff_top : (∏ x ∈ T, (X + C x)).coeff (k + 1) = 1 := by
    rw [← hprod_deg]; exact hprod_monic.coeff_natDegree
  have hcoeff_next : (∏ x ∈ T, (X + C x)).coeff k = ∑ x ∈ T, x := by
    have h := prod_X_sub_C_coeff_card_pred T (fun x => -x) (by rw [hT]; omega)
    rw [hT] at h
    simp only [Nat.add_sub_cancel] at h
    have hprod : (∏ x ∈ T, (X + C x)) = ∏ i ∈ T, (X - C (-i)) := by
      apply Finset.prod_congr rfl
      intro x _
      simp
    rw [hprod, h, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp
  have hQ : Qpoly t T = X * (∏ x ∈ T, (X + C x)) + C t * (∏ x ∈ T, (X + C x)) := by
    rw [Qpoly, add_mul]
  have hcoeff : ∀ n : ℕ, (Qpoly t T).coeff (n + 1) =
      (∏ x ∈ T, (X + C x)).coeff n + t * (∏ x ∈ T, (X + C x)).coeff (n + 1) := by
    intro n
    rw [hQ, coeff_add, coeff_X_mul, coeff_C_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show k + 2 = (k + 1) + 1 from rfl, hcoeff, hcoeff_top,
      coeff_eq_zero_of_natDegree_lt (by rw [hprod_deg]; omega)]
    simp
  · rw [show k + 1 = k + 1 from rfl, hcoeff, hcoeff_next, hcoeff_top]
    ring
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [hcoeff, hcoeff_next]
  · have hmonic : (Qpoly t T).Monic := by
      rw [Qpoly]
      exact (monic_X_add_C t).mul hprod_monic
    rw [Qpoly, natDegree_mul (monic_X_add_C t).ne_zero hprod_monic.ne_zero,
      natDegree_X_add_C, hprod_deg]
    omega

theorem neg_eq_self (h2 : (2 : F) = 0) (x : F) : -x = x :=
  (eq_neg_of_add_eq_zero_left (add_self_of_two_eq_zero h2 x)).symm

theorem add_eq_zero_iff (h2 : (2 : F) = 0) {x y : F} : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = (x + y) + y := by
          rw [add_assoc, add_self_of_two_eq_zero h2, add_zero]
      _ = y := by rw [h, zero_add]
  · intro h; rw [h]; exact add_self_of_two_eq_zero h2 y

variable {h : Polynomial F}

theorem h_natDegree (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    h.natDegree = k + 2 := by
  rw [degree_eq_natDegree (by
    intro hh; rw [hh, degree_zero] at hdeg
    exact WithBot.bot_ne_coe (by exact_mod_cast hdeg))] at hdeg
  exact WithBot.coe_eq_coe.mp hdeg

theorem D_natDegree (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ))
    (f : Fin k → F) : (h - Ppoly f).natDegree = k + 2 := by
  apply le_antisymm
  · refine (natDegree_sub_le h (Ppoly f)).trans ?_
    rw [h_natDegree hdeg]
    apply max_le le_rfl
    by_contra hlt
    push Not at hlt
    have hne : (Ppoly f).coeff (Ppoly f).natDegree ≠ 0 :=
      leadingCoeff_ne_zero.mpr (by
        intro hh; rw [hh] at hlt; simp at hlt)
    exact hne (coeff_Ppoly_of_ge f (by omega))
  · by_contra hlt
    push Not at hlt
    have hc : (h - Ppoly f).coeff (k + 2) = h.coeff (k + 2) := by
      rw [coeff_sub, coeff_Ppoly_of_ge f (by omega), sub_zero]
    rw [coeff_eq_zero_of_natDegree_lt hlt] at hc
    have hlead : h.coeff (k + 2) ≠ 0 := by
      rw [← h_natDegree hdeg]
      exact leadingCoeff_ne_zero.mpr (by
        intro hh; rw [hh, degree_zero] at hdeg
        exact WithBot.bot_ne_coe (by exact_mod_cast hdeg))
    exact hlead hc.symm

theorem coeff_D (f : Fin k → F) {n : ℕ} (hn : k ≤ n) :
    (h - Ppoly f).coeff n = h.coeff n := by
  rw [coeff_sub, coeff_Ppoly_of_ge f hn, sub_zero]

theorem coeff_top_ne_zero (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    h.coeff (k + 2) ≠ 0 := by
  rw [← h_natDegree hdeg]
  exact leadingCoeff_ne_zero.mpr (by
    intro hh; rw [hh, degree_zero] at hdeg
    exact WithBot.bot_ne_coe (by exact_mod_cast hdeg))

theorem conditions_of_factor (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    {t : F} {T : Finset F} (hT : T.card = k + 1)
    (hfact : h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t T) :
    (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t ∧
    (∏ x ∈ T, (X + C x)).coeff (k - 1) =
      h.coeff k / h.coeff (k + 2) +
        (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2 := by
  obtain ⟨hq2, hq1, hqk, -⟩ := Qpoly_coeffs hk h2 hT
  have hc := coeff_top_ne_zero hdeg
  have h1 : h.coeff (k + 1) = h.coeff (k + 2) * ((∑ x ∈ T, x) + t) := by
    have := congrArg (fun p : Polynomial F => p.coeff (k + 1)) hfact
    rw [coeff_D f (by omega), coeff_C_mul, hq1] at this
    exact this
  have hk' : h.coeff k = h.coeff (k + 2) *
      ((∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x)) := by
    have := congrArg (fun p : Polynomial F => p.coeff k) hfact
    rw [coeff_D f le_rfl, coeff_C_mul, hqk] at this
    exact this
  have ha : (∑ x ∈ T, x) + t = h.coeff (k + 1) / h.coeff (k + 2) := by
    rw [eq_div_iff hc, mul_comm]
    exact h1.symm
  have hsum : (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t := by
    calc (∑ x ∈ T, x) = ((∑ x ∈ T, x) + t) + t := by
          rw [add_assoc, add_self_of_two_eq_zero h2, add_zero]
      _ = h.coeff (k + 1) / h.coeff (k + 2) + t := by rw [ha]
  refine ⟨hsum, ?_⟩
  have hb : (∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x) =
      h.coeff k / h.coeff (k + 2) := by
    rw [eq_div_iff hc, mul_comm]
    exact hk'.symm
  calc (∏ x ∈ T, (X + C x)).coeff (k - 1)
      = ((∏ x ∈ T, (X + C x)).coeff (k - 1) + t * (∑ x ∈ T, x)) +
          t * (∑ x ∈ T, x) := by
        rw [add_assoc, ← two_mul, h2, zero_mul, add_zero]
    _ = h.coeff k / h.coeff (k + 2) + t * (∑ x ∈ T, x) := by rw [hb]
    _ = h.coeff k / h.coeff (k + 2) +
          (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2 := by
        rw [hsum]; ring

theorem exists_f_of_conditions (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {t : F} {T : Finset F}
    (hT : T.card = k + 1)
    (hsum : (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t)
    (hcoeff : (∏ x ∈ T, (X + C x)).coeff (k - 1) =
      h.coeff k / h.coeff (k + 2) +
        (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2) :
    ∃ f : Fin k → F, agreeSet h f = insert t T ∧
      h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t T := by
  obtain ⟨hq2, hq1, hqk, hqdeg⟩ := Qpoly_coeffs hk h2 hT
  have hc := coeff_top_ne_zero hdeg
  set c := h.coeff (k + 2) with hcdef
  set a := h.coeff (k + 1) / c with hadef
  set b := h.coeff k / c with hbdef
  have hca : c * a = h.coeff (k + 1) := by
    rw [hadef]; exact mul_div_cancel₀ _ hc
  have hcb : c * b = h.coeff k := by
    rw [hbdef]; exact mul_div_cancel₀ _ hc
  have hPdeg : (h - C c * Qpoly t T).natDegree < k := by
    rw [Nat.lt_iff_le_pred hk, natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hn' : k ≤ n := by omega
    rw [coeff_sub, coeff_C_mul]
    by_cases hnk : n = k
    · rw [hnk, hqk, hcoeff, hsum, ← hcb]
      have hexpr : (b + a * t + t ^ 2) + t * (a + t) = b := by
        have htmp : (b + a * t + t ^ 2) + t * (a + t) =
            b + 2 * (a * t + t ^ 2) := by ring
        rw [htmp, h2]; simp
      rw [hexpr, sub_self]
    by_cases hnk1 : n = k + 1
    · rw [hnk1, hq1, hsum, ← hca]
      have hexpr : a + t + t = a := by
        rw [add_assoc, add_self_of_two_eq_zero h2, add_zero]
      rw [hexpr, sub_self]
    by_cases hnk2 : n = k + 2
    · rw [hnk2, hq2, mul_one, sub_self]
    · have h1 : h.coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [h_natDegree hdeg]; omega)
      have h2' : (Qpoly t T).coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hqdeg]; omega)
      rw [h1, h2', mul_zero, sub_zero]
  refine ⟨fun i : Fin k => (h - C c * Qpoly t T).coeff (i : ℕ), ?_, ?_⟩
  · ext x
    rw [mem_agreeSet, Ppoly_coeff _ hPdeg]
    have hD : h - (h - C c * Qpoly t T) = C c * Qpoly t T := by abel
    rw [hD]
    simp only [mem_insert]
    constructor
    · intro hx
      rw [eval_mul, eval_C, Qpoly, eval_mul, eval_add, eval_X, eval_C,
        eval_prod] at hx
      rcases mul_eq_zero.mp hx with hc0 | hx
      · exact absurd hc0 hc
      · rcases mul_eq_zero.mp hx with hxt | hx
        · left; exact (add_eq_zero_iff h2).mp hxt
        · right
          rw [Finset.prod_eq_zero_iff] at hx
          obtain ⟨y, hyT, hy⟩ := hx
          rw [eval_add, eval_X, eval_C] at hy
          have : x = y := (add_eq_zero_iff h2).mp hy
          rw [this]; exact hyT
    · intro hx
      rw [eval_mul, eval_C, Qpoly, eval_mul, eval_add, eval_X, eval_C,
        eval_prod]
      rcases hx with rfl | hxT
      · simp [add_self_of_two_eq_zero h2]
      · rw [← mul_assoc]
        apply mul_eq_zero_of_right
        rw [Finset.prod_eq_zero_iff]
        exact ⟨x, hxT, by simp [add_self_of_two_eq_zero h2]⟩
  · rw [Ppoly_coeff _ hPdeg]
    abel

theorem prod_sub_eq_prod_add (h2 : (2 : F) = 0) (T : Finset F) :
    (∏ x ∈ T, (X - C x)) = ∏ x ∈ T, (X + C x) := by
  apply Finset.prod_congr rfl
  intro x _
  rw [sub_eq_add_neg, ← map_neg, neg_eq_self h2]

theorem coeff_Ppoly_of_lt (f : Fin k → F) {n : ℕ} (hn : n < k) :
    (Ppoly f).coeff n = f ⟨n, hn⟩ := by
  rw [Ppoly, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply]
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with hji
    · exfalso; apply hj; ext; exact hji.symm
    · simp
  · simp

theorem agree_k2_factor (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    (hcard : (agreeSet h f).card = k + 2) {t : F} (ht : t ∈ agreeSet h f) :
    h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t ((agreeSet h f).erase t) := by
  have hDne : h - Ppoly f ≠ 0 := by
    intro hh
    have := D_natDegree hdeg f
    rw [hh] at this; simp at this
  have hroots : (h - Ppoly f).roots = (agreeSet h f).val := by
    apply roots_eq_of_degree_le_card_of_ne_zero _ _ hDne
    · intro x hx
      exact (mem_agreeSet).mp hx
    · rw [degree_eq_natDegree hDne, D_natDegree hdeg, hcard]
  have hfact := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (p := h - Ppoly f) (by rw [hroots, D_natDegree hdeg]; exact hcard)
  rw [hroots] at hfact
  have hlead : (h - Ppoly f).leadingCoeff = h.coeff (k + 2) := by
    rw [leadingCoeff, D_natDegree hdeg, coeff_D f (by omega)]
  rw [hlead] at hfact
  rw [← hfact]
  congr 1
  have hprod : ((agreeSet h f).val.map (fun a => X - C a)).prod =
      ∏ x ∈ agreeSet h f, (X - C x) := rfl
  rw [hprod, ← Finset.mul_prod_erase _ _ ht, Qpoly,
    prod_sub_eq_prod_add h2, sub_eq_add_neg, ← map_neg, neg_eq_self h2]

theorem agree_k1_factor (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    (hcard : (agreeSet h f).card = k + 1) :
    ∃ t : F, t ∈ agreeSet h f ∧
      h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t (agreeSet h f) := by
  have hDne : h - Ppoly f ≠ 0 := by
    intro hh
    have := D_natDegree hdeg f
    rw [hh] at this; simp at this
  have hdvd : (∏ x ∈ agreeSet h f, (X - C x)) ∣ h - Ppoly f := by
    have hle : (agreeSet h f).val ≤ (h - Ppoly f).roots := by
      rw [Finset.val_le_iff_val_subset]
      intro x hx
      exact (mem_roots hDne).mpr ((mem_agreeSet).mp hx)
    have h := (Multiset.prod_X_sub_C_dvd_iff_le_roots hDne
      (agreeSet h f).val).mpr hle
    exact h
  obtain ⟨Q0, hQ0⟩ := hdvd
  have hprod_monic : (∏ x ∈ agreeSet h f, (X - C x)).Monic :=
    monic_prod_X_sub_C _ _
  have hprod_deg : (∏ x ∈ agreeSet h f, (X - C x)).natDegree = k + 1 := by
    rw [natDegree_prod_of_monic (agreeSet h f) (fun x => X - C x)
      (fun x _ => monic_X_sub_C x)]
    simp [hcard]
  have hQ0ne : Q0 ≠ 0 := by
    intro hh; rw [hh, mul_zero] at hQ0; exact hDne hQ0
  have hQ0deg : Q0.natDegree = 1 := by
    have hdegD := D_natDegree hdeg f
    rw [hQ0, natDegree_mul hprod_monic.ne_zero hQ0ne, hprod_deg] at hdegD
    omega
  obtain ⟨u, hu, v, hQ0form⟩ := natDegree_eq_one.mp hQ0deg
  have hc := coeff_top_ne_zero hdeg
  have hu_eq : u = h.coeff (k + 2) := by
    have hlead : (h - Ppoly f).leadingCoeff =
        (∏ x ∈ agreeSet h f, (X - C x)).leadingCoeff * Q0.leadingCoeff := by
      rw [hQ0]; exact leadingCoeff_mul _ _
    rw [hprod_monic.leadingCoeff, one_mul] at hlead
    have hleadD : (h - Ppoly f).leadingCoeff = h.coeff (k + 2) := by
      rw [leadingCoeff, D_natDegree hdeg, coeff_D f (by omega)]
    rw [hleadD] at hlead
    have hleadQ0 : Q0.leadingCoeff = u := by
      rw [leadingCoeff, hQ0deg, ← hQ0form]
      simp
    rw [hleadQ0] at hlead
    exact hlead.symm
  refine ⟨v / h.coeff (k + 2), ?_, ?_⟩
  · rw [mem_agreeSet, hQ0, eval_mul]
    apply mul_eq_zero_of_right
    rw [← hQ0form]
    simp [hu_eq, mul_div_cancel₀ _ hc, add_self_of_two_eq_zero h2]
  · have hQ0eq : Q0 = C (h.coeff (k + 2)) * (X + C (v / h.coeff (k + 2))) := by
      rw [← hQ0form, hu_eq]
      rw [mul_add, mul_comm (C (h.coeff (k + 2))) X]
      congr 1
      rw [← C_mul, mul_div_cancel₀ _ hc]
    rw [hQ0, hQ0eq, Qpoly, prod_sub_eq_prod_add h2]
    ring

noncomputable def pairF (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) (t : F) (T : Finset F) :
    Fin k → F :=
  if hcond : T.card = k + 1 ∧
      (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t ∧
      (∏ x ∈ T, (X + C x)).coeff (k - 1) =
        h.coeff k / h.coeff (k + 2) +
          (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2 then
    Classical.choose (exists_f_of_conditions hk h2 hdeg hcond.1 hcond.2.1
      hcond.2.2)
  else 0

theorem pairF_spec (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {t : F} {T : Finset F}
    (hT : T.card = k + 1)
    (hsum : (∑ x ∈ T, x) = h.coeff (k + 1) / h.coeff (k + 2) + t)
    (hcoeff : (∏ x ∈ T, (X + C x)).coeff (k - 1) =
      h.coeff k / h.coeff (k + 2) +
        (h.coeff (k + 1) / h.coeff (k + 2)) * t + t ^ 2) :
    agreeSet h (pairF hk h2 hdeg t T) = insert t T ∧
    h - Ppoly (pairF hk h2 hdeg t T) = C (h.coeff (k + 2)) * Qpoly t T := by
  rw [pairF, dite_eq_left ⟨hT, hsum, hcoeff⟩]
  exact Classical.choose_spec (exists_f_of_conditions hk h2 hdeg hT hsum hcoeff)

noncomputable def k1tOf (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) (f : Fin k → F) : F :=
  if hcard : (agreeSet h f).card = k + 1 then
    Classical.choose (agree_k1_factor h2 hdeg hcard)
  else 0

theorem k1tOf_spec (h2 : (2 : F) = 0)
    (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) {f : Fin k → F}
    (hcard : (agreeSet h f).card = k + 1) :
    k1tOf h2 hdeg f ∈ agreeSet h f ∧
    h - Ppoly f = C (h.coeff (k + 2)) * Qpoly (k1tOf h2 hdeg f) (agreeSet h f) := by
  rw [k1tOf, dite_eq_left hcard]
  exact Classical.choose_spec (agree_k1_factor h2 hdeg hcard)

theorem f_eq_of_factor_eq {f g : Fin k → F} {t : F} {T : Finset F}
    (hf : h - Ppoly f = C (h.coeff (k + 2)) * Qpoly t T)
    (hg : h - Ppoly g = C (h.coeff (k + 2)) * Qpoly t T) : f = g := by
  have hP : Ppoly f = Ppoly g := by
    have h1 : h - Ppoly f = h - Ppoly g := by rw [hf, hg]
    linear_combination -h1
  funext i
  have h2 := congrArg (fun p : Polynomial F => p.coeff (i : ℕ)) hP
  rw [coeff_Ppoly_of_lt f i.isLt, coeff_Ppoly_of_lt g i.isLt] at h2
  exact h2

theorem t_eq_of_factor_eq (hdeg : h.degree = ((k + 2 : ℕ) : WithBot ℕ))
    {t s : F} {T : Finset F}
    (hfact : C (h.coeff (k + 2)) * Qpoly t T =
      C (h.coeff (k + 2)) * Qpoly s T) : t = s := by
  have hc : C (h.coeff (k + 2)) ≠ 0 := C_ne_zero.mpr (coeff_top_ne_zero hdeg)
  have hQ : Qpoly t T = Qpoly s T := mul_left_cancel₀ hc hfact
  rw [Qpoly, Qpoly] at hQ
  have hprod_ne : (∏ x ∈ T, (X + C x)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    exact monic_X_add_C x |>.ne_zero
  have hlin : X + C t = X + C s := mul_right_cancel₀ hprod_ne hQ
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff 0) hlin
  simpa using hcoeff

theorem h0 : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k : ℕ},
    1 ≤ k → (2 : F) = 0 →
    ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
    let a : F := h.coeff (k + 1) / h.coeff (k + 2)
    let b : F := h.coeff k / h.coeff (k + 2)
    let agree : (Fin k → F) → ℕ := fun f =>
      (Finset.univ.filter (fun x : F =>
        (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
    let L : ℕ := (Finset.univ.filter
      (fun f : Fin k → F => agree f = k + 2)).card
    let L2 : ℕ := (Finset.univ.filter
      (fun f : Fin k → F => agree f = k + 1)).card
    let Nm : F → F → ℕ := fun α β =>
      ((Finset.univ.powersetCard (k + 1)).filter (fun T : Finset F =>
        ∑ x ∈ T, x = α ∧
        (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1) = β)).card
    let S : ℕ := ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)
    L2 + (k + 2) * L = S := by
  intro F _ _ _ k hk h2 h hdeg
  dsimp only
  classical
  set a : F := h.coeff (k + 1) / h.coeff (k + 2) with hadef
  set b : F := h.coeff k / h.coeff (k + 2) with hbdef
  set Right : Finset (Σ t : F, Finset F) :=
    univ.sigma (fun t => (powersetCard (k + 1) univ).filter (fun T =>
      (∑ x ∈ T, x) = a + t ∧
      (∏ x ∈ T, (X + C x)).coeff (k - 1) = b + a * t + t ^ 2)) with hRightdef
  set Left : Finset ((Fin k → F) ⊕ (Σ f : Fin k → F, F)) :=
    (univ.filter (fun f => (agreeSet h f).card = k + 1)).disjSum
      ((univ.filter (fun f => (agreeSet h f).card = k + 2)).sigma
        (fun f => agreeSet h f)) with hLeftdef
  set i : (Σ t : F, Finset F) → (Fin k → F) ⊕ (Σ f : Fin k → F, F) :=
    fun p => if p.1 ∈ p.2 then Sum.inl (pairF hk h2 hdeg p.1 p.2)
      else Sum.inr ⟨pairF hk h2 hdeg p.1 p.2, p.1⟩ with hidef
  set j : (Fin k → F) ⊕ (Σ f : Fin k → F, F) → (Σ t : F, Finset F) :=
    fun q => match q with
      | Sum.inl f => ⟨k1tOf h2 hdeg f, agreeSet h f⟩
      | Sum.inr p => ⟨p.2, (agreeSet h p.1).erase p.2⟩ with hjdef
  have hRight_card : Right.card = ∑ t : F,
      ((powersetCard (k + 1) univ).filter (fun T =>
        (∑ x ∈ T, x) = a + t ∧
        (∏ x ∈ T, (X + C x)).coeff (k - 1) = b + a * t + t ^ 2)).card := by
    rw [hRightdef, card_sigma]
  have hLeft_card : Left.card =
      (univ.filter (fun f : Fin k → F => (agreeSet h f).card = k + 1)).card +
        (k + 2) * (univ.filter (fun f : Fin k → F =>
          (agreeSet h f).card = k + 2)).card := by
    rw [hLeftdef, card_disjSum, card_sigma]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => k + 2) (by
      intro f hf
      rw [mem_filter] at hf
      exact hf.2)]
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : Right.card = Left.card := by
    apply card_nbij' i j
    ·
      intro p hp
      rw [Finset.mem_coe] at hp ⊢
      obtain ⟨t, T⟩ := p
      rw [hRightdef, mem_sigma] at hp
      obtain ⟨-, hpT⟩ := hp
      rw [mem_filter, mem_powersetCard] at hpT
      obtain ⟨⟨-, hTcard⟩, hsum, hcoeff⟩ := hpT
      obtain ⟨hagree, -⟩ := pairF_spec hk h2 hdeg hTcard hsum hcoeff
      by_cases htT : t ∈ T
      · have hi_eq : i ⟨t, T⟩ = Sum.inl (pairF hk h2 hdeg t T) := by
          rw [hidef]; simp [htT]
        rw [hi_eq, hLeftdef, inl_mem_disjSum, mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hagree, insert_eq_of_mem htT]
        exact hTcard
      · have hi_eq : i ⟨t, T⟩ = Sum.inr ⟨pairF hk h2 hdeg t T, t⟩ := by
          rw [hidef]; simp [htT]
        rw [hi_eq, hLeftdef, inr_mem_disjSum, mem_sigma, mem_filter]
        refine ⟨⟨mem_univ _, ?_⟩, ?_⟩
        · rw [hagree, card_insert_of_notMem htT, hTcard]
        · rw [hagree]; exact mem_insert_self t T
    ·
      intro q hq
      rw [Finset.mem_coe] at hq ⊢
      cases q with
      | inl f =>
        rw [hLeftdef, inl_mem_disjSum, mem_filter] at hq
        obtain ⟨-, hfcard⟩ := hq
        obtain ⟨htmem, hfact⟩ := k1tOf_spec h2 hdeg hfcard
        have hj_eq : j (Sum.inl f) = ⟨k1tOf h2 hdeg f, agreeSet h f⟩ := rfl
        rw [hj_eq, hRightdef, mem_sigma, mem_filter, mem_powersetCard]
        refine ⟨mem_univ _, ⟨⟨subset_univ _, hfcard⟩, ?_⟩⟩
        exact conditions_of_factor hk h2 hdeg hfcard hfact
      | inr p =>
        obtain ⟨f, t⟩ := p
        rw [hLeftdef, inr_mem_disjSum, mem_sigma, mem_filter] at hq
        obtain ⟨⟨-, hfcard⟩, htmem⟩ := hq
        have hfact := agree_k2_factor h2 hdeg hfcard htmem
        have hTcard : ((agreeSet h f).erase t).card = k + 1 := by
          rw [card_erase_of_mem htmem, hfcard]; omega
        have hj_eq : j (Sum.inr ⟨f, t⟩) = ⟨t, (agreeSet h f).erase t⟩ := rfl
        rw [hj_eq, hRightdef, mem_sigma, mem_filter, mem_powersetCard]
        refine ⟨mem_univ _, ⟨⟨subset_univ _, hTcard⟩, ?_⟩⟩
        exact conditions_of_factor hk h2 hdeg hTcard hfact
    ·
      intro p hp
      rw [Finset.mem_coe] at hp
      obtain ⟨t, T⟩ := p
      rw [hRightdef, mem_sigma] at hp
      obtain ⟨-, hpT⟩ := hp
      rw [mem_filter, mem_powersetCard] at hpT
      obtain ⟨⟨-, hTcard⟩, hsum, hcoeff⟩ := hpT
      obtain ⟨hagree, hfact⟩ := pairF_spec hk h2 hdeg hTcard hsum hcoeff
      by_cases htT : t ∈ T
      · have hi_eq : i ⟨t, T⟩ = Sum.inl (pairF hk h2 hdeg t T) := by
          rw [hidef]; simp [htT]
        have hfcard : (agreeSet h (pairF hk h2 hdeg t T)).card = k + 1 := by
          rw [hagree, insert_eq_of_mem htT]; exact hTcard
        obtain ⟨-, hfact1⟩ := k1tOf_spec h2 hdeg hfcard
        have ht_eq : k1tOf h2 hdeg (pairF hk h2 hdeg t T) = t := by
          apply t_eq_of_factor_eq hdeg (T := T)
          rw [hagree, insert_eq_of_mem htT] at hfact1
          rw [← hfact, ← hfact1]
        show j (i ⟨t, T⟩) = ⟨t, T⟩
        rw [hi_eq]
        show (⟨k1tOf h2 hdeg (pairF hk h2 hdeg t T),
          agreeSet h (pairF hk h2 hdeg t T)⟩ : Σ t : F, Finset F) = ⟨t, T⟩
        rw [ht_eq, hagree, insert_eq_of_mem htT]
      · have hi_eq : i ⟨t, T⟩ = Sum.inr ⟨pairF hk h2 hdeg t T, t⟩ := by
          rw [hidef]; simp [htT]
        show j (i ⟨t, T⟩) = ⟨t, T⟩
        rw [hi_eq]
        show (⟨t, (agreeSet h (pairF hk h2 hdeg t T)).erase t⟩ :
          Σ t : F, Finset F) = ⟨t, T⟩
        rw [hagree, erase_insert htT]
    ·
      intro q hq
      rw [Finset.mem_coe] at hq
      cases q with
      | inl f =>
        rw [hLeftdef, inl_mem_disjSum, mem_filter] at hq
        obtain ⟨-, hfcard⟩ := hq
        obtain ⟨htmem, hfact⟩ := k1tOf_spec h2 hdeg hfcard
        obtain ⟨hsum, hcoeff⟩ := conditions_of_factor hk h2 hdeg hfcard hfact
        obtain ⟨hagree, hfact'⟩ :=
          pairF_spec hk h2 hdeg hfcard hsum hcoeff
        have hf_eq : pairF hk h2 hdeg (k1tOf h2 hdeg f) (agreeSet h f) = f :=
          f_eq_of_factor_eq hfact' hfact
        show i (j (Sum.inl f)) = Sum.inl f
        show i ⟨k1tOf h2 hdeg f, agreeSet h f⟩ = Sum.inl f
        have hi_eq : i ⟨k1tOf h2 hdeg f, agreeSet h f⟩ =
            Sum.inl (pairF hk h2 hdeg (k1tOf h2 hdeg f) (agreeSet h f)) := by
          rw [hidef]; simp [htmem]
        rw [hi_eq, hf_eq]
      | inr p =>
        obtain ⟨f, t⟩ := p
        rw [hLeftdef, inr_mem_disjSum, mem_sigma, mem_filter] at hq
        obtain ⟨⟨-, hfcard⟩, htmem⟩ := hq
        have hfact := agree_k2_factor h2 hdeg hfcard htmem
        have hTcard : ((agreeSet h f).erase t).card = k + 1 := by
          rw [card_erase_of_mem htmem, hfcard]; omega
        obtain ⟨hsum, hcoeff⟩ :=
          conditions_of_factor hk h2 hdeg hTcard hfact
        obtain ⟨hagree, hfact'⟩ :=
          pairF_spec hk h2 hdeg hTcard hsum hcoeff
        have hf_eq : pairF hk h2 hdeg t ((agreeSet h f).erase t) = f :=
          f_eq_of_factor_eq hfact' hfact
        show i (j (Sum.inr ⟨f, t⟩)) = Sum.inr ⟨f, t⟩
        show i ⟨t, (agreeSet h f).erase t⟩ = Sum.inr ⟨f, t⟩
        have ht_not : t ∉ (agreeSet h f).erase t := notMem_erase t _
        have hi_eq : i ⟨t, (agreeSet h f).erase t⟩ =
            Sum.inr ⟨pairF hk h2 hdeg t ((agreeSet h f).erase t), t⟩ := by
          rw [hidef]; simp [ht_not]
        rw [hi_eq, hf_eq]
  rw [hRight_card, hLeft_card] at hcard
  exact hcard.symm

end GapTwoH0

open Finset Polynomial
namespace GapTwoTrace
variable {F : Type*} [Field F] {r : ℕ}

def Tr (r : ℕ) (z : F) : F := ∑ i ∈ range r, z ^ (2 ^ i)

theorem hr_pos [Fintype F] (hcard : Fintype.card F = 2 ^ r) : 0 < r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · rw [h] at hcard
    simp at hcard
    exact absurd hcard (by
      have : 2 ≤ Fintype.card F := Fintype.one_lt_card
      omega)
  · exact h
theorem add_self (h2 : (2 : F) = 0) (x : F) : x + x = 0 := by
  rw [← two_mul, h2, zero_mul]
theorem sq_add (h2 : (2 : F) = 0) (x y : F) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * y) := by ring
  rw [h, h2, zero_mul, add_zero]
theorem pow_two_pow_add (h2 : (2 : F) = 0) (x y : F) (i : ℕ) :
    (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sq_add h2]
theorem sq_sum (h2 : (2 : F) = 0) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, sq_add h2, ih]
theorem pow_card' [Fintype F] (hcard : Fintype.card F = 2 ^ r) (z : F) : z ^ (2 ^ r) = z := by
  rw [← hcard]; exact FiniteField.pow_card z

theorem T1_add (h2 : (2 : F) = 0) (x y : F) : Tr r (x + y) = Tr r x + Tr r y := by
  unfold Tr
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => pow_two_pow_add h2 x y i

theorem T2_sq [Fintype F] (hcard : Fintype.card F = 2 ^ r) (z : F) : Tr r (z ^ 2) = Tr r z := by
  obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 :=
    ⟨r - 1, by have := hr_pos hcard; omega⟩
  subst hr'
  have hg : ∀ i : ℕ, (z ^ 2) ^ (2 ^ i) = z ^ (2 ^ (i + 1)) := by
    intro i
    rw [← pow_mul]
    congr 1
    rw [pow_succ]
    ring
  unfold Tr
  rw [sum_congr rfl (fun i _ => hg i), sum_range_succ, sum_range_succ']
  congr 1
  have := pow_card' hcard z
  simpa using this

theorem T3_mem [Fintype F] (h2 : (2 : F) = 0) (hcard : Fintype.card F = 2 ^ r) (z : F) : Tr r z = 0 ∨ Tr r z = 1 := by
  have hsq : (Tr r z) ^ 2 = Tr r z := by
    unfold Tr at *
    rw [sq_sum h2]
    have : ∀ i ∈ range r, (z ^ (2 ^ i)) ^ 2 = (z ^ 2) ^ (2 ^ i) := by
      intro i _
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [sum_congr rfl this]
    exact T2_sq hcard z
  have hfac : Tr r z * (Tr r z + 1) = 0 := by
    have h : Tr r z * (Tr r z + 1) = (Tr r z) ^ 2 + Tr r z := by ring
    rw [h, hsq, add_self h2]
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl h
  · right
    have h1 : (1 : F) + Tr r z = 1 + 1 := by
      rw [add_comm 1 (Tr r z), h]; exact (add_self h2 1).symm
    exact add_left_cancel h1

theorem tr_one : Tr r (1 : F) = (r : F) := by
  unfold Tr
  simp
theorem tr_one_eq (h2 : (2 : F) = 0) : Tr r (1 : F) = ((r % 2 : ℕ) : F) := by
  rw [tr_one]
  conv_lhs => rw [← Nat.div_add_mod r 2]
  push_cast
  rw [h2, zero_mul, zero_add]

theorem exists_tr_eq_one [Fintype F] (h2 : (2 : F) = 0) (hcard : Fintype.card F = 2 ^ r) : ∃ w : F, Tr r w = 1 := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ z : F, Tr r z = 0 := by
    intro z
    rcases T3_mem h2 hcard z with h | h
    · exact h
    · exact absurd h (hcon z)
  set P : F[X] := ∑ i ∈ range r, X ^ (2 ^ i) with hP
  have heval : ∀ z : F, P.eval z = 0 := by
    intro z
    rw [hP, eval_finsetSum]
    simp only [eval_pow, eval_X]
    exact hall z
  have hdeg : P.natDegree < Fintype.card F := by
    have hle : P.natDegree ≤ 2 ^ (r - 1) := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      refine le_trans natDegree_pow_le ?_
      simp only [natDegree_X, mul_one]
      apply Nat.pow_le_pow_right (by norm_num)
      have := mem_range.mp hi
      omega
    have hlt : 2 ^ (r - 1) < 2 ^ r := by
      apply Nat.pow_lt_pow_right (by norm_num)
      have := hr_pos hcard
      omega
    rw [hcard]
    exact lt_of_le_of_lt hle hlt
  have hP0 : P = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero P Function.injective_id heval hdeg
  have hcoeff : P.coeff 1 = 1 := by
    have hsum := map_sum (lcoeff F 1) (fun i => (X : F[X]) ^ (2 ^ i)) (range r)
    rw [hP]
    simp only [lcoeff_apply] at hsum
    rw [hsum]
    rw [sum_eq_single 0]
    · simp
    · intro i hi hi0
      simp only [coeff_X_pow]
      split_ifs with hcon2
      · have : 2 ^ i = 2 ^ 0 := by simp [hcon2]
        exact absurd (Nat.pow_right_injective (le_refl 2) this) hi0
      · rfl
    · intro h0
      exact absurd (mem_range.mpr (hr_pos hcard)) h0
  rw [hP0] at hcoeff
  simp at hcoeff

theorem T4_fiber_card [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0) (hcard : Fintype.card F = 2 ^ r) (c : F) (hc : c = 0 ∨ c = 1) :
    #((univ : Finset F).filter (fun z => Tr r z = c)) = Fintype.card F / 2 := by
  obtain ⟨w, hw⟩ := exists_tr_eq_one h2 hcard
  set A := (univ : Finset F).filter (fun z => Tr r z = 0) with hA
  set B := (univ : Finset F).filter (fun z => Tr r z = 1) with hB
  have hAB : #A = #B := by
    have himg : B = A.image (fun z => z + w) := by
      ext z
      simp only [hB, hA, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hz
        refine ⟨z + w, ?_, ?_⟩
        · rw [T1_add h2, hz, hw, add_self h2]
        · rw [add_assoc, add_self h2, add_zero]
      · rintro ⟨y, hy, rfl⟩
        rw [T1_add h2, hy, hw, zero_add]
    rw [himg, card_image_of_injective _ (fun a b hab => add_right_cancel hab)]
  have hunion : A ∪ B = univ := by
    ext z
    simp only [hA, hB, mem_union, mem_filter, mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => T3_mem h2 hcard z⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    simp only [hA, hB, mem_filter, mem_univ, true_and] at hzA hzB
    rw [hzA] at hzB
    exact zero_ne_one hzB
  have hsum : #A + #B = Fintype.card F := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ]
  have hA2 : #A = Fintype.card F / 2 := by omega
  rcases hc with rfl | rfl
  · show #A = Fintype.card F / 2; exact hA2
  · show #B = Fintype.card F / 2; omega

theorem T5_artin_schreier [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0) (hcard : Fintype.card F = 2 ^ r) (z : F) :
    Tr r z = 0 ↔ ∃ t : F, t ^ 2 + t = z := by
  constructor
  · intro hz

    set L : F → F := fun t => t ^ 2 + t with hL
    set K := (univ : Finset F).filter (fun y => Tr r y = 0) with hK
    have hsub : (univ : Finset F).image L ⊆ K := by
      intro y hy
      simp only [mem_image, mem_univ, true_and] at hy
      obtain ⟨t, rfl⟩ := hy
      simp only [hK, mem_filter, mem_univ, true_and]
      have h : Tr r (t ^ 2 + t) = Tr r t + Tr r t := by
        rw [T1_add h2, T2_sq hcard]
      rw [h, add_self h2]
    have hfiber : ∀ b ∈ (univ : Finset F).image L, #(univ.filter (fun t => L t = b)) ≤ 2 := by
      intro b hb
      simp only [mem_image, mem_univ, true_and] at hb
      obtain ⟨t, rfl⟩ := hb
      have hset : (univ : Finset F).filter (fun s => L s = L t) ⊆ {t, t + 1} := by
        intro s hs
        simp only [mem_filter, mem_univ, true_and, hL] at hs
        have hfac : (s + t) * (s + t + 1) = 0 := by
          have hexp : (s + t) * (s + t + 1)
              = (s ^ 2 + s) + (t ^ 2 + t) := by
            have hsq : (s + t) ^ 2 = s ^ 2 + t ^ 2 := sq_add h2 s t
            have h : (s + t) * (s + t + 1) = (s + t) ^ 2 + (s + t) := by ring
            rw [h, hsq]; ring
          rw [hexp, hs, add_self h2]
        rcases mul_eq_zero.mp hfac with h | h
        · have hst : s = t := by
            have : s + t = t + t := by rw [h, add_self h2]
            exact add_right_cancel this
          simp [hst]
        · have hst : s = t + 1 := by
            have h1 : s + t + 1 = 1 + 1 := by
              rw [h]; exact (add_self h2 1).symm
            have h2' : s + t = 1 := add_right_cancel h1
            have : s + t = (t + 1) + t := by
              rw [h2']
              have : (t + 1) + t = (t + t) + 1 := by ring
              rw [this, add_self h2, zero_add]
            exact add_right_cancel this
          simp [hst]
      calc #((univ : Finset F).filter (fun s => L s = L t)) ≤ #({t, t + 1} : Finset F) :=
            card_le_card hset
        _ ≤ 2 := by
            refine le_trans (card_insert_le _ _) ?_
            simp
    have hcount : Fintype.card F ≤ 2 * #((univ : Finset F).image L) := by
      have h := card_le_mul_card_image (univ : Finset F) 2 hfiber
      rwa [card_univ] at h
    have hKcard : #K = Fintype.card F / 2 := T4_fiber_card h2 hcard 0 (Or.inl rfl)
    have himg_le : #((univ : Finset F).image L) ≤ #K := card_le_card hsub
    have hcard_even : 2 ∣ Fintype.card F := by
      rw [hcard]
      exact dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp (hr_pos hcard))
    have heq : (univ : Finset F).image L = K :=
      eq_of_subset_of_card_le hsub (by omega)
    have hzK : z ∈ K := by
      simp only [hK, mem_filter, mem_univ, true_and]; exact hz
    rw [← heq] at hzK
    simp only [mem_image, mem_univ, true_and] at hzK
    exact hzK
  · rintro ⟨t, rfl⟩
    have h : Tr r (t ^ 2 + t) = Tr r t + Tr r t := by
      rw [T1_add h2, T2_sq hcard]
    rw [h, add_self h2]

end GapTwoTrace

open Polynomial Finset

namespace GapTwoInputs4448

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

noncomputable def Ncount (m : ℕ) (α β : F) : ℕ :=
  ((Finset.univ.powersetCard m).filter (fun T : Finset F =>
    ∑ x ∈ T, x = α ∧
    (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (m - 2) = β)).card

noncomputable def Lcount (m : ℕ) (h : F[X]) : ℕ :=
  {p : F[X] | p.natDegree < m - 2 ∧
    {x : F | p.eval x = h.eval x}.ncard = m}.ncard

noncomputable def centre (m : ℕ) (α β : F) : F[X] :=
  X ^ m + C α * X ^ (m - 1) + C β * X ^ (m - 2)

noncomputable def PrPoly (r : ℕ) : Polynomial ℂ :=
  (((1 : ℕ) : Polynomial ℂ) + Polynomial.X) ^ (2 ^ (r - 2) + 2 ^ ((r - 2) / 2)) *
  (((1 : ℕ) : Polynomial ℂ) - Polynomial.C Complex.I * Polynomial.X) ^
    (2 ^ (r - 2) + (r % 2) * 2 ^ ((r - 2) / 2)) *
  (((1 : ℕ) : Polynomial ℂ) - Polynomial.X) ^ (2 ^ (r - 2) - 2 ^ ((r - 2) / 2)) *
  (((1 : ℕ) : Polynomial ℂ) + Polynomial.C Complex.I * Polynomial.X) ^
    (2 ^ (r - 2) - (r % 2) * 2 ^ ((r - 2) / 2))

lemma add_self_char2 (h2 : (2 : F) = 0) (t : F) : t + t = 0 := by
  have h : t + t = 2 * t := by ring
  rw [h, h2, zero_mul]

lemma neg_eq_self (h2 : (2 : F) = 0) (x : F) : -x = x := by
  have h := add_self_char2 h2 x
  linear_combination -h

lemma prod_monic (T : Finset F) : (∏ x ∈ T, (X + C x : F[X])).Monic :=
  monic_prod_of_monic _ _ (fun x _ => monic_X_add_C x)

lemma prod_natDegree (T : Finset F) :
    (∏ x ∈ T, (X + C x : F[X])).natDegree = T.card := by
  rw [natDegree_prod_of_monic _ _ (fun x _ => monic_X_add_C x)]; simp

lemma prod_coeff_pred (h2 : (2 : F) = 0) {m : ℕ} (T : Finset F)
    (hT : T.card = m) (hm : 1 ≤ m) :
    (∏ x ∈ T, (X + C x : F[X])).coeff (m - 1) = ∑ x ∈ T, x := by
  have heq : (∏ x ∈ T, (X + C x : F[X])) = ∏ x ∈ T, (X - C (-x) : F[X]) := by
    apply prod_congr rfl; intro x _
    rw [sub_eq_add_neg, ← C_neg, neg_neg]
  rw [heq]
  have h := prod_X_sub_C_coeff_card_pred T (fun x => -x) (by rw [hT]; omega)
  rw [hT] at h
  rw [h]
  simp [neg_eq_self h2]

noncomputable def agreeSet (h p : F[X]) : Finset F :=
  Finset.univ.filter (fun x => p.eval x = h.eval x)

lemma agreeSet_card (h p : F[X]) :
    (agreeSet h p).card = {x : F | p.eval x = h.eval x}.ncard := by
  have hset : {x : F | p.eval x = h.eval x} = ↑(agreeSet h p) := by
    ext x
    simp [agreeSet]
  rw [hset, Set.ncard_coe_finset]

lemma prod_agreeSet_dvd (h2 : (2 : F) = 0) {h p : F[X]} (hq : h - p ≠ 0) :
    (∏ x ∈ agreeSet h p, (X + C x : F[X])) ∣ h - p := by
  have hsub : agreeSet h p ⊆ (h - p).roots.toFinset := by
    intro x hx
    simp only [agreeSet, mem_filter, mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, mem_roots hq]
    simp only [IsRoot, eval_sub]
    linear_combination -hx
  have hle : (agreeSet h p).val ≤ (h - p).roots := by
    rw [Multiset.le_iff_count]; intro x
    by_cases hx : x ∈ agreeSet h p
    · have hc : Multiset.count x (agreeSet h p).val = 1 :=
        Multiset.count_eq_one_of_mem (agreeSet h p).nodup hx
      rw [hc]
      exact Multiset.one_le_count_iff_mem.mpr
        (Multiset.mem_toFinset.mp (hsub hx))
    · simp [hx]
  have hdvd := (Multiset.prod_X_sub_C_dvd_iff_le_roots hq (agreeSet h p).val).mpr hle
  have heq : (∏ x ∈ agreeSet h p, (X + C x : F[X]))
      = ((agreeSet h p).val.map fun x => X - C x).prod := by
    rw [Finset.prod]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    rw [show X + C x = X - C x by rw [sub_eq_add_neg, ← C_neg, neg_eq_self h2]]
  rw [heq]; exact hdvd

lemma factor_of_agree (h2 : (2 : F) = 0) {m : ℕ} (hm : 3 ≤ m)
    {h p : F[X]} (hd : h.natDegree = m) (hp : p.natDegree < m - 2)
    (hc : (agreeSet h p).card = m) :
    h - p = C (h.coeff m) * ∏ x ∈ agreeSet h p, (X + C x : F[X]) ∧
    ∑ x ∈ agreeSet h p, x = h.coeff (m - 1) / h.coeff m ∧
    (∏ x ∈ agreeSet h p, (X + C x : F[X])).coeff (m - 2)
      = h.coeff (m - 2) / h.coeff m := by
  set c := h.coeff m with hcdef
  have hne : h ≠ 0 := by
    intro hh; rw [hh] at hd; simp at hd; omega
  have hc0 : c ≠ 0 := by
    have hlead : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    unfold leadingCoeff at hlead
    rw [hd] at hlead
    exact hlead
  have hpm : p.coeff m = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have htop : (h - p).coeff m = c := by
    rw [coeff_sub, hpm, sub_zero]
  have hq0 : h - p ≠ 0 := by
    intro hh; rw [hh] at htop; simp at htop; exact hc0 htop.symm
  obtain ⟨q0, hq0eq⟩ := prod_agreeSet_dvd h2 hq0
  have hdeg_sub : (h - p).natDegree = m := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by rw [htop]; exact hc0)
    exact (natDegree_sub_le h p).trans (by rw [hd]; exact max_le le_rfl (by omega))
  have hq0deg : q0.natDegree = 0 := by
    have hdeg := congrArg natDegree hq0eq
    rw [hdeg_sub, (prod_monic _).natDegree_mul' (by
      intro hh; rw [hh, mul_zero] at hq0eq; exact hq0 hq0eq),
      prod_natDegree, hc] at hdeg
    omega
  have hq0C : q0 = C (q0.coeff 0) := eq_C_of_natDegree_eq_zero hq0deg
  have hd_eq : q0.coeff 0 = c := by
    have hcoeff := congrArg (fun s : F[X] => s.coeff m) hq0eq
    rw [htop, hq0C] at hcoeff
    simp only [coeff_mul_C] at hcoeff
    have hprodc : (∏ x ∈ agreeSet h p, (X + C x : F[X])).coeff m = 1 := by
      rw [← hc, ← prod_natDegree]
      exact (prod_monic _).coeff_natDegree
    rw [hprodc, one_mul] at hcoeff
    exact hcoeff.symm
  have hfact : h - p = C c * ∏ x ∈ agreeSet h p, (X + C x : F[X]) := by
    rw [hq0eq, hq0C, hd_eq, mul_comm]
  refine ⟨hfact, ?_, ?_⟩
  · have hcoeff := congrArg (fun s : F[X] => s.coeff (m - 1)) hfact
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (p := p) (by omega), sub_zero,
      coeff_C_mul, prod_coeff_pred h2 _ hc (by omega)] at hcoeff
    rw [eq_div_iff hc0, mul_comm]
    exact hcoeff.symm
  · have hcoeff := congrArg (fun s : F[X] => s.coeff (m - 2)) hfact
    rw [coeff_sub, coeff_eq_zero_of_natDegree_lt hp, sub_zero,
      coeff_C_mul] at hcoeff
    rw [eq_div_iff hc0, mul_comm]
    exact hcoeff.symm

lemma of_subset (h2 : (2 : F) = 0) {m : ℕ} (hm : 3 ≤ m)
    {h : F[X]} (hd : h.natDegree = m)
    {T : Finset F} (hT : T.card = m)
    (hsum : ∑ x ∈ T, x = h.coeff (m - 1) / h.coeff m)
    (he2 : (∏ x ∈ T, (X + C x : F[X])).coeff (m - 2)
      = h.coeff (m - 2) / h.coeff m) :
    (h - C (h.coeff m) * ∏ x ∈ T, (X + C x : F[X])).natDegree < m - 2 ∧
    agreeSet h (h - C (h.coeff m) * ∏ x ∈ T, (X + C x : F[X])) = T := by
  set c := h.coeff m with hcdef
  have hne : h ≠ 0 := by
    intro hh; rw [hh] at hd; simp at hd; omega
  have hc0 : c ≠ 0 := by
    have hlead : h.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    unfold leadingCoeff at hlead
    rw [hd] at hlead
    exact hlead
  set p := h - C c * ∏ x ∈ T, (X + C x : F[X]) with hpdef
  have hcoeff_eq : ∀ n, m - 2 ≤ n → p.coeff n = 0 := by
    intro n hn
    rw [hpdef, coeff_sub, coeff_C_mul]
    by_cases hn1 : n = m
    · subst hn1
      have hprodc : (∏ x ∈ T, (X + C x : F[X])).coeff n = 1 := by
        rw [← hT, ← prod_natDegree]
        exact (prod_monic _).coeff_natDegree
      rw [hprodc, mul_one, sub_self]
    by_cases hn2 : n = m - 1
    · subst hn2
      rw [prod_coeff_pred h2 T hT (by omega), hsum,
        mul_div_cancel₀ _ hc0, sub_self]
    by_cases hn3 : n = m - 2
    · subst hn3
      rw [he2, mul_div_cancel₀ _ hc0, sub_self]
    · have hh0 : h.coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by omega)
      have hp0 : (∏ x ∈ T, (X + C x : F[X])).coeff n = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [prod_natDegree, hT]; omega)
      rw [hh0, hp0, mul_zero, sub_zero]
  constructor
  · by_cases hp0 : p = 0
    · rw [hp0]; simp; omega
    · rw [natDegree_lt_iff_degree_lt hp0, degree_lt_iff_coeff_zero]
      intro n hn
      exact hcoeff_eq n (by omega)
  · ext x
    simp only [agreeSet, mem_filter, mem_univ, true_and]
    have hprod0 : (∏ y ∈ T, (X + C y : F[X])).eval x = 0 ↔ x ∈ T := by
      rw [eval_prod]
      simp only [eval_add, eval_X, eval_C]
      rw [Finset.prod_eq_zero_iff]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have : x = y := by linear_combination hxy - y * h2
        rw [this]; exact hy
      · intro hx
        exact ⟨x, hx, add_self_char2 h2 x⟩
    constructor
    · intro hx
      have hloc : (C c * ∏ y ∈ T, (X + C y : F[X])).eval x = 0 := by
        have hpx : p.eval x = h.eval x := hx
        rw [hpdef] at hpx
        simp only [eval_sub] at hpx
        have h2' := congrArg (· + (C c * ∏ y ∈ T, (X + C y : F[X])).eval x) hpx
        simpa [add_self_char2 h2] using h2'.symm
      simp only [eval_mul, eval_C] at hloc
      rcases mul_eq_zero.mp hloc with hc' | hprod
      · exact absurd hc' hc0
      · exact hprod0.mp hprod
    · intro hx
      have hloc : (C c * ∏ y ∈ T, (X + C y : F[X])).eval x = 0 := by
        simp only [eval_mul, eval_C, hprod0.mpr hx, mul_zero]
      rw [hpdef]
      simp [eval_sub, hloc]

lemma Lcount_eq_Ncount (h2 : (2 : F) = 0) {m : ℕ} (hm : 3 ≤ m)
    {h : F[X]} (hd : h.natDegree = m) :
    Lcount m h = Ncount m (h.coeff (m - 1) / h.coeff m)
      (h.coeff (m - 2) / h.coeff m) := by
  unfold Lcount Ncount
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun p _ => agreeSet h p)
  · intro p hp
    obtain ⟨hpdeg, hpcard⟩ := hp
    have hc : (agreeSet h p).card = m := by
      rw [agreeSet_card]; exact hpcard
    obtain ⟨-, hsum, he2⟩ := factor_of_agree h2 hm hd hpdeg hc
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_powersetCard,
      subset_univ, true_and]
    exact ⟨hc, hsum, he2⟩
  · intro p p' hp hp' hEq
    obtain ⟨hpdeg, hpcard⟩ := hp
    obtain ⟨hp'deg, hp'card⟩ := hp'
    have hc : (agreeSet h p).card = m := by rw [agreeSet_card]; exact hpcard
    have hc' : (agreeSet h p').card = m := by rw [agreeSet_card]; exact hp'card
    obtain ⟨hfact, -, -⟩ := factor_of_agree h2 hm hd hpdeg hc
    obtain ⟨hfact', -, -⟩ := factor_of_agree h2 hm hd hp'deg hc'
    have hp_eq : p = h - C (h.coeff m) * ∏ x ∈ agreeSet h p, (X + C x : F[X]) := by
      rw [← hfact]; abel
    have hp'_eq : p' = h - C (h.coeff m) * ∏ x ∈ agreeSet h p', (X + C x : F[X]) := by
      rw [← hfact']; abel
    calc p = h - C (h.coeff m) * ∏ x ∈ agreeSet h p, (X + C x : F[X]) := hp_eq
    _ = h - C (h.coeff m) * ∏ x ∈ agreeSet h p', (X + C x : F[X]) := by rw [hEq]
    _ = p' := hp'_eq.symm
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_powersetCard,
      subset_univ, true_and] at hT
    obtain ⟨hTcard, hsum, he2⟩ := hT
    refine ⟨h - C (h.coeff m) * ∏ x ∈ T, (X + C x : F[X]), ?_, ?_⟩
    · obtain ⟨hpdeg, hagree⟩ := of_subset h2 hm hd hTcard hsum he2
      refine ⟨hpdeg, ?_⟩
      rw [← agreeSet_card, hagree, hTcard]
    · obtain ⟨-, hagree⟩ := of_subset h2 hm hd hTcard hsum he2
      exact hagree

lemma centre_coeffs {m : ℕ} (hm : 3 ≤ m) (α β : F) :
    (centre m α β).coeff m = 1 ∧
    (centre m α β).coeff (m - 1) = α ∧
    (centre m α β).coeff (m - 2) = β := by
  unfold centre
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [coeff_X_pow, show m - 1 ≠ m by omega, show m - 2 ≠ m by omega,
      show m ≠ m - 1 by omega, show m - 2 ≠ m - 1 by omega,
      show m ≠ m - 2 by omega, show m - 1 ≠ m - 2 by omega]

lemma centre_natDegree {m : ℕ} (hm : 3 ≤ m) (α β : F) :
    (centre m α β).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero _ (by
    rw [(centre_coeffs hm α β).1]; exact one_ne_zero)
  unfold centre
  refine ((natDegree_add_le _ _).trans (max_le ?_ ?_))
  · refine ((natDegree_add_le _ _).trans (max_le ?_ ?_))
    · simp
    · exact (natDegree_C_mul_X_pow_le α (m - 1)).trans (by omega)
  · exact (natDegree_C_mul_X_pow_le β (m - 2)).trans (by omega)

lemma Lcount_centre (h2 : (2 : F) = 0) {m : ℕ} (hm : 3 ≤ m) (α β : F) :
    Lcount m (centre m α β) = Ncount m α β := by
  rw [Lcount_eq_Ncount h2 hm (centre_natDegree hm α β),
    (centre_coeffs hm α β).1, (centre_coeffs hm α β).2.1,
    (centre_coeffs hm α β).2.2, div_one, div_one]

def GapTwoParityResult : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] [DecidableEq F], (2 : F) = 0 →
  let q : ℕ := Fintype.card F
  let Pol : Type _ := F[X]
  let L : ℕ → Pol → ℕ := fun k h =>
    {p : F[X] | p.natDegree < k ∧ {x : F | p.eval x = h.eval x}.ncard = k + 2}.ncard
  let R : ℕ → ℕ → Prop := fun k j => k % 4 = j
  let H : ℕ → Pol → Prop := fun k h => h.natDegree = k + 2
  let c : Pol → ℕ → F := fun h i => h.coeff i
  let A : ℕ → Pol → F := fun k h => c h (k + 1)
  let U : ℕ → Pol → Prop := fun k h => A k h ≠ 0
  let Z : ℕ → Pol → Prop := fun k h => c h k = 0
  let T : ℕ → Pol → Prop := fun k h =>
    c h k * c h (k + 2) / A k h ^ 2 ∈ Finset.univ.image (fun x : F => x ^ 2 + x)
  let S : ℕ → Pol → Prop := fun k h => A k h ^ 2 = c h k * c h (k + 2)
  let D : ℕ → Pol → Pol → ℂ := fun k h h' => (L k h : ℂ) - (L k h' : ℂ)
  let W : ℕ → Pol → Pol → ℕ := fun k h h' => q * (L k h + (q - 1) * L k h')
  let N : ℕ → ℕ := fun k => q.choose (k + 2)
  let N2 : ℕ → ℕ := fun k => (q / 2).choose ((k + 2) / 2)
  (∀ k : ℕ, R k 1 → k + 2 ≤ q → ∀ h h' : Pol, H k h → H k h' → S k h → ¬ S k h' →
    Odd (L k h + L k h') ∧ L k h ≠ L k h')
  ∧ (∀ k : ℕ, 1 ≤ k → R k 0 → k + 2 ≤ q → ∀ h h' : Pol, H k h → H k h' →
    U k h → U k h' → T k h → ¬ T k h' → Odd (L k h + L k h') ∧ L k h ≠ L k h')
  ∧ (∀ r : ℕ, q = 2 ^ r → 2 ≤ r →
    let Q : ℕ := 2 ^ (r - 2)
    let e : ℕ := 2 ^ ((r - 2) / 2)
    let d : ℕ := if r % 2 = 0 then 0 else e
    let f : ℂ → ℕ → Polynomial ℂ := fun z n => (1 + Polynomial.C z * Polynomial.X) ^ n
    let P : ℕ → ℂ := fun m =>
      (f 1 (Q + e) * f (-Complex.I) (Q + d) * f (-1) (Q - e) * f Complex.I (Q - d)).coeff m
    let E : ℂ := 2 * e
    let E' : ℂ := 2 * d * Complex.I
    (∀ k : ℕ, 1 ≤ k → R k 0 → k + 2 ≤ q → ∀ h : Pol, H k h → U k h →
      (Odd (L k h) ↔ (T k h ↔ k / 4 * r % 2 = 0)))
    ∧ (∀ k : ℕ, 1 ≤ k → R k 0 → ∀ h h' : Pol, H k h → H k h' → U k h → U k h' →
      T k h → ¬ T k h' →
      q * D k h h' = 2 * (if r % 2 = 0 then 1 else Complex.I) * P (k + 2) ∧
      q ^ 2 * (L k h + L k h') = 2 * (N k + N2 k))
    ∧ (∀ k : ℕ, 1 ≤ k → R k 0 → ∀ h : Pol, H k h → ¬ U k h →
      q ^ 2 * L k h + (q - 1) * N2 k = N k)
    ∧ (∀ k : ℕ, R k 1 → ∀ h h' : Pol, H k h → H k h' → S k h → ¬ S k h' →
      q * D k h h' = (E - E') * P (k + 2) ∧ W k h h' = N k)
    ∧ (∀ k : ℕ, R k 2 → ∀ h : Pol, H k h → U k h → q ^ 2 * L k h + N2 k = N k)
    ∧ (∀ k : ℕ, R k 2 → ∀ h h' : Pol, H k h → H k h' → ¬ U k h → ¬ U k h' →
      Z k h → ¬ Z k h' → D k h h' = P (k + 2) ∧ W k h h' = N k + (q - 1) * N2 k)
    ∧ (∀ k : ℕ, R k 3 → ∀ h h' : Pol, H k h → H k h' → Z k h → ¬ Z k h' →
      q * D k h h' = (E + E') * P (k + 2) ∧ W k h h' = N k))

lemma d_eq (r : ℕ) :
    (r % 2) * 2 ^ ((r - 2) / 2)
      = if r % 2 = 0 then 0 else 2 ^ ((r - 2) / 2) := by
  by_cases h : r % 2 = 0
  · rw [ite_eq_left h, h, zero_mul]
  · have h1 : r % 2 = 1 := by omega
    rw [ite_eq_right h, h1, one_mul]

lemma kappa_eq (r : ℕ) :
    (if r % 2 = 0 then (1 : ℂ) else Complex.I) = Complex.I ^ (r % 2) := by
  by_cases h : r % 2 = 0
  · rw [ite_eq_left h, h, pow_zero]
  · have h1 : r % 2 = 1 := by omega
    rw [ite_eq_right h, h1, pow_one]

lemma PrPoly_coeff_eq (r m : ℕ) :
    (PrPoly r).coeff m
      = ((1 + Polynomial.C 1 * Polynomial.X) ^ (2 ^ (r - 2) + 2 ^ ((r - 2) / 2)) *
        (1 + Polynomial.C (-Complex.I) * Polynomial.X) ^
          (2 ^ (r - 2) + (if r % 2 = 0 then 0 else 2 ^ ((r - 2) / 2))) *
        (1 + Polynomial.C (-1) * Polynomial.X) ^ (2 ^ (r - 2) - 2 ^ ((r - 2) / 2)) *
        (1 + Polynomial.C Complex.I * Polynomial.X) ^
          (2 ^ (r - 2) - (if r % 2 = 0 then 0 else 2 ^ ((r - 2) / 2)))).coeff m := by
  have hA : (((1 : ℕ) : Polynomial ℂ) + Polynomial.X)
      = 1 + Polynomial.C 1 * Polynomial.X := by simp
  have hB : (((1 : ℕ) : Polynomial ℂ) - Polynomial.C Complex.I * Polynomial.X)
      = 1 + Polynomial.C (-Complex.I) * Polynomial.X := by
    rw [map_neg, neg_mul, sub_eq_add_neg]; simp
  have hC : (((1 : ℕ) : Polynomial ℂ) - Polynomial.X)
      = 1 + Polynomial.C (-1) * Polynomial.X := by simp [sub_eq_add_neg]
  have hD : (((1 : ℕ) : Polynomial ℂ) + Polynomial.C Complex.I * Polynomial.X)
      = 1 + Polynomial.C Complex.I * Polynomial.X := by simp
  unfold PrPoly
  rw [d_eq r, hA, hB, hC, hD]

lemma exact_of_4448 (h4448 : GapTwoParityResult.{u}) (h2 : (2 : F) = 0)
    {r : ℕ} (hq : Fintype.card F = 2 ^ r) (hr : 2 ≤ r) :
    (∀ k : ℕ, 1 ≤ k → k % 4 = 0 → ∀ h h' : F[X],
      h.natDegree = k + 2 → h'.natDegree = k + 2 →
      h.coeff (k + 1) ≠ 0 → h'.coeff (k + 1) ≠ 0 →
      h.coeff k * h.coeff (k + 2) / (h.coeff (k + 1)) ^ 2
        ∈ Finset.univ.image (fun x : F => x ^ 2 + x) →
      ¬ (h'.coeff k * h'.coeff (k + 2) / (h'.coeff (k + 1)) ^ 2
        ∈ Finset.univ.image (fun x : F => x ^ 2 + x)) →
      ((Fintype.card F : ℕ) : ℂ) * ((Lcount (k + 2) h : ℂ) - (Lcount (k + 2) h' : ℂ))
        = 2 * Complex.I ^ (r % 2) * (PrPoly r).coeff (k + 2) ∧
      ((Fintype.card F : ℕ) : ℂ) ^ 2 * ((Lcount (k + 2) h : ℂ) + (Lcount (k + 2) h' : ℂ))
        = 2 * (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
          + ((Nat.choose (Fintype.card F / 2) ((k + 2) / 2) : ℕ) : ℂ))) ∧
    (∀ k : ℕ, 1 ≤ k → k % 4 = 0 → ∀ h : F[X],
      h.natDegree = k + 2 → h.coeff (k + 1) = 0 →
      (Fintype.card F) ^ 2 * Lcount (k + 2) h
        + (Fintype.card F - 1) * Nat.choose (Fintype.card F / 2) ((k + 2) / 2)
        = Nat.choose (Fintype.card F) (k + 2)) ∧
    (∀ k : ℕ, k % 4 = 1 → ∀ h h' : F[X],
      h.natDegree = k + 2 → h'.natDegree = k + 2 →
      (h.coeff (k + 1)) ^ 2 = h.coeff k * h.coeff (k + 2) →
      ¬ ((h'.coeff (k + 1)) ^ 2 = h'.coeff k * h'.coeff (k + 2)) →
      ((Fintype.card F : ℕ) : ℂ) * ((Lcount (k + 2) h : ℂ) - (Lcount (k + 2) h' : ℂ))
        = ((2 : ℂ) * (2 ^ ((r - 2) / 2) : ℕ)
            - (2 : ℂ) * ((r % 2) * 2 ^ ((r - 2) / 2) : ℕ) * Complex.I)
          * (PrPoly r).coeff (k + 2) ∧
      Fintype.card F * (Lcount (k + 2) h + (Fintype.card F - 1) * Lcount (k + 2) h')
        = Nat.choose (Fintype.card F) (k + 2)) ∧
    (∀ k : ℕ, k % 4 = 2 → ∀ h : F[X],
      h.natDegree = k + 2 → h.coeff (k + 1) ≠ 0 →
      (Fintype.card F) ^ 2 * Lcount (k + 2) h
        + Nat.choose (Fintype.card F / 2) ((k + 2) / 2)
        = Nat.choose (Fintype.card F) (k + 2)) ∧
    (∀ k : ℕ, k % 4 = 2 → ∀ h h' : F[X],
      h.natDegree = k + 2 → h'.natDegree = k + 2 →
      h.coeff (k + 1) = 0 → h'.coeff (k + 1) = 0 →
      h.coeff k = 0 → h'.coeff k ≠ 0 →
      (Lcount (k + 2) h : ℂ) - (Lcount (k + 2) h' : ℂ) = (PrPoly r).coeff (k + 2) ∧
      Fintype.card F * (Lcount (k + 2) h + (Fintype.card F - 1) * Lcount (k + 2) h')
        = Nat.choose (Fintype.card F) (k + 2)
          + (Fintype.card F - 1) * Nat.choose (Fintype.card F / 2) ((k + 2) / 2)) ∧
    (∀ k : ℕ, k % 4 = 3 → ∀ h h' : F[X],
      h.natDegree = k + 2 → h'.natDegree = k + 2 →
      h.coeff k = 0 → h'.coeff k ≠ 0 →
      ((Fintype.card F : ℕ) : ℂ) * ((Lcount (k + 2) h : ℂ) - (Lcount (k + 2) h' : ℂ))
        = ((2 : ℂ) * (2 ^ ((r - 2) / 2) : ℕ)
            + (2 : ℂ) * ((r % 2) * 2 ^ ((r - 2) / 2) : ℕ) * Complex.I)
          * (PrPoly r).coeff (k + 2) ∧
      Fintype.card F * (Lcount (k + 2) h + (Fintype.card F - 1) * Lcount (k + 2) h')
        = Nat.choose (Fintype.card F) (k + 2)) := by
  obtain ⟨-, -, hexact⟩ := h4448 (F := F) h2
  obtain ⟨-, h0pair, h0zero, h1pair, h2ane, h2pair, h3pair⟩ := hexact r hq hr
  dsimp only at h0pair h0zero h1pair h2ane h2pair h3pair
  have hP : ∀ m : ℕ, (PrPoly r).coeff m
      = ((1 + Polynomial.C 1 * Polynomial.X) ^ (2 ^ (r - 2) + 2 ^ ((r - 2) / 2)) *
        (1 + Polynomial.C (-Complex.I) * Polynomial.X) ^
          (2 ^ (r - 2) + (if r % 2 = 0 then 0 else 2 ^ ((r - 2) / 2))) *
        (1 + Polynomial.C (-1) * Polynomial.X) ^ (2 ^ (r - 2) - 2 ^ ((r - 2) / 2)) *
        (1 + Polynomial.C Complex.I * Polynomial.X) ^
          (2 ^ (r - 2) - (if r % 2 = 0 then 0 else 2 ^ ((r - 2) / 2)))).coeff m :=
    fun m => PrPoly_coeff_eq r m
  refine ⟨fun k hk hk4 h h' hd hd' ha ha' hT hT' => ?_,
    fun k hk hk4 h hd ha => ?_,
    fun k hk4 h h' hd hd' hS hS' => ?_,
    fun k hk4 h hd ha => ?_,
    fun k hk4 h h' hd hd' ha ha' hz hz' => ?_,
    fun k hk4 h h' hd hd' hz hz' => ?_⟩
  · obtain ⟨hD, hW⟩ := h0pair k hk hk4 h h' hd hd' ha ha' hT hT'
    refine ⟨?_, ?_⟩
    · rw [hP (k + 2), kappa_eq r] at *
      exact hD
    · have hW' := congrArg (fun n : ℕ => (n : ℂ)) hW
      push_cast at hW'
      exact hW'
  · exact h0zero k hk hk4 h hd (not_not.mpr ha)
  · obtain ⟨hD, hW⟩ := h1pair k hk4 h h' hd hd' hS hS'
    refine ⟨?_, hW⟩
    rw [hP (k + 2), d_eq r] at *
    unfold Lcount
    simp only [Nat.add_sub_cancel]
    linear_combination hD
  · exact h2ane k hk4 h hd ha
  · obtain ⟨hD, hW⟩ := h2pair k hk4 h h' hd hd' (not_not.mpr ha) (not_not.mpr ha') hz hz'
    exact ⟨by rw [hP (k + 2)] at *; exact hD, hW⟩
  · obtain ⟨hD, hW⟩ := h3pair k hk4 h h' hd hd' hz hz'
    refine ⟨?_, hW⟩
    rw [hP (k + 2), d_eq r] at *
    unfold Lcount
    simp only [Nat.add_sub_cancel]
    linear_combination hD

lemma solve_pair_W {qC x y C Δ : ℂ} (hq : qC ≠ 0)
    (hD : qC * (x - y) = Δ) (hW : qC * (x + (qC - 1) * y) = C) :
    x = (C + (qC - 1) * Δ) / qC ^ 2 ∧ y = (C - Δ) / qC ^ 2 := by
  constructor
  · field_simp
    linear_combination hW + (qC - 1) * hD
  · field_simp
    linear_combination hW - hD

lemma solve_pair_sum {qC x y C H Δ : ℂ} (hq : qC ≠ 0)
    (hD : qC * (x - y) = Δ) (hS : qC ^ 2 * (x + y) = 2 * (C + H)) :
    x = (C + H) / qC ^ 2 + Δ / (2 * qC) ∧
    y = (C + H) / qC ^ 2 - Δ / (2 * qC) := by
  have keyx : 2 * (qC ^ 2 * x) = 2 * (C + H) + qC * Δ := by
    linear_combination hS + qC * hD
  have keyy : 2 * (qC ^ 2 * y) = 2 * (C + H) - qC * Δ := by
    linear_combination hS - qC * hD
  constructor
  · calc x = (2 * (C + H) + qC * Δ) / (2 * qC ^ 2) := by
          field_simp
          linear_combination keyx
    _ = (C + H) / qC ^ 2 + Δ / (2 * qC) := by field_simp
  · calc y = (2 * (C + H) - qC * Δ) / (2 * qC ^ 2) := by
          field_simp
          linear_combination keyy
    _ = (C + H) / qC ^ 2 - Δ / (2 * qC) := by field_simp

lemma solve_m0_pair {qC x0 x1 C H p : ℂ} (hq : qC ≠ 0)
    (hD : x0 - x1 = p) (hW : qC * (x0 + (qC - 1) * x1) = C + (qC - 1) * H) :
    x0 = (C + (qC - 1) * H + (qC ^ 2 - qC) * p) / qC ^ 2 ∧
    x1 = (C + (qC - 1) * H - qC * p) / qC ^ 2 := by
  constructor
  · field_simp
    linear_combination hW + (qC ^ 2 - qC) * hD
  · field_simp
    linear_combination hW - qC * hD

lemma cast_W {q L L' C : ℕ} (hq : 1 ≤ q)
    (h : q * (L + (q - 1) * L') = C) :
    ((q : ℕ) : ℂ) * ((L : ℂ) + (((q : ℕ) : ℂ) - 1) * (L' : ℂ)) = ((C : ℕ) : ℂ) := by
  have h' := congrArg (fun n : ℕ => (n : ℂ)) h
  push_cast [Nat.cast_sub hq] at h'
  linear_combination h'

lemma cast_direct_sub {q L H C : ℕ} (hq : 1 ≤ q)
    (h : q ^ 2 * L + (q - 1) * H = C) :
    ((q : ℕ) : ℂ) ^ 2 * (L : ℂ) = ((C : ℕ) : ℂ) - (((q : ℕ) : ℂ) - 1) * ((H : ℕ) : ℂ) := by
  have h' := congrArg (fun n : ℕ => (n : ℂ)) h
  push_cast [Nat.cast_sub hq] at h'
  linear_combination h'

lemma cast_direct {q L H C : ℕ}
    (h : q ^ 2 * L + H = C) :
    ((q : ℕ) : ℂ) ^ 2 * (L : ℂ) = ((C : ℕ) : ℂ) - ((H : ℕ) : ℂ) := by
  have h' := congrArg (fun n : ℕ => (n : ℂ)) h
  push_cast at h'
  linear_combination h'

lemma exists_not_AS (h2 : (2 : F) = 0) :
    ∃ c : F, c ∉ Finset.univ.image (fun x : F => x ^ 2 + x) := by
  by_contra hcon
  push_neg at hcon
  have hsurj : Function.Surjective (fun x : F => x ^ 2 + x) := by
    intro c
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (hcon c)
    exact ⟨x, hx⟩
  have hinj : Function.Injective (fun x : F => x ^ 2 + x) :=
    Finite.injective_iff_surjective.mpr hsurj
  have h01 : (0 : F) = 1 := by
    apply hinj
    simp [add_self_char2 h2]
  exact zero_ne_one h01

def NcountValuesType (Tr : F → F) (r m : ℕ) : Prop :=
  (m % 4 = 1 →
      (∀ α : F, ((Ncount m α 0 : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * (((2 : ℂ) * (2 ^ ((r - 2) / 2) : ℕ)
                  + (2 : ℂ) * ((r % 2) * 2 ^ ((r - 2) / 2) : ℕ) * Complex.I)
                * (PrPoly r).coeff m))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (∀ α β : F, β ≠ 0 → ((Ncount m α β : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            - (((2 : ℂ) * (2 ^ ((r - 2) / 2) : ℕ)
                  + (2 : ℂ) * ((r % 2) * 2 ^ ((r - 2) / 2) : ℕ) * Complex.I)
                * (PrPoly r).coeff m))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) ∧
    (m % 4 = 2 →
      (∀ β : F, ((Ncount m (0 : F) β : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            - (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 → ((Ncount m α β : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ))
            / ((Fintype.card F : ℕ) : ℂ) ^ 2
          + (2 * Complex.I ^ (r % 2) * (PrPoly r).coeff m)
            / (2 * ((Fintype.card F : ℕ) : ℂ))) ∧
      (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 → ((Ncount m α β : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ))
            / ((Fintype.card F : ℕ) : ℂ) ^ 2
          - (2 * Complex.I ^ (r % 2) * (PrPoly r).coeff m)
            / (2 * ((Fintype.card F : ℕ) : ℂ)))) ∧
    (m % 4 = 3 →
      (∀ α : F, ((Ncount m α (α ^ 2) : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * (((2 : ℂ) * (2 ^ ((r - 2) / 2) : ℕ)
                  - (2 : ℂ) * ((r % 2) * 2 ^ ((r - 2) / 2) : ℕ) * Complex.I)
                * (PrPoly r).coeff m))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (∀ α β : F, β ≠ α ^ 2 → ((Ncount m α β : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            - (((2 : ℂ) * (2 ^ ((r - 2) / 2) : ℕ)
                  - (2 : ℂ) * ((r % 2) * 2 ^ ((r - 2) / 2) : ℕ) * Complex.I)
                * (PrPoly r).coeff m))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) ∧
    (m % 4 = 0 →
      (∀ α β : F, α ≠ 0 → ((Ncount m α β : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            - ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      ((Ncount m (0 : F) (0 : F) : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) ^ 2 - ((Fintype.card F : ℕ) : ℂ))
              * (PrPoly r).coeff m)
          / ((Fintype.card F : ℕ) : ℂ) ^ 2 ∧
      (∀ β : F, β ≠ 0 → ((Ncount m (0 : F) β : ℕ) : ℂ)
        = (((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ)
            - ((Fintype.card F : ℕ) : ℂ) * (PrPoly r).coeff m)
          / ((Fintype.card F : ℕ) : ℂ) ^ 2))

theorem Ncount_values_ge_three (h4448 : GapTwoParityResult.{u}) (h2 : (2 : F) = 0)
    {r : ℕ} {Tr : F → F} (hq : Fintype.card F = 2 ^ r) (hr : 2 ≤ r)
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    {m : ℕ} (hm : 3 ≤ m) : NcountValuesType Tr r m := by
  unfold NcountValuesType
  obtain ⟨h0pair, h0zero, h1pair, h2ane, h2pair, h3pair⟩ :=
    exact_of_4448 h4448 h2 hq hr
  have hqpos : 1 ≤ Fintype.card F := by rw [hq]; exact Nat.one_le_two_pow
  have hqC : ((Fintype.card F : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card F ≠ 0)
  have hdeg : ∀ α β : F, (centre m α β).natDegree = m - 2 + 2 := by
    intro α β; rw [centre_natDegree hm]; omega
  have hcoeff1 : ∀ α β : F, (centre m α β).coeff (m - 2 + 1) = α := by
    intro α β
    rw [show m - 2 + 1 = m - 1 by omega]
    exact (centre_coeffs hm α β).2.1
  have hcoeff0 : ∀ α β : F, (centre m α β).coeff (m - 2) = β :=
    fun α β => (centre_coeffs hm α β).2.2
  have hcoefftop : ∀ α β : F, (centre m α β).coeff (m - 2 + 2) = 1 := by
    intro α β
    rw [show m - 2 + 2 = m by omega]
    exact (centre_coeffs hm α β).1
  have hnorm : ∀ {P : Prop}, (m - 2 + 2 = m) → P → P := fun _ h => h
  refine ⟨fun hm4 => ?_, fun hm4 => ?_, fun hm4 => ?_, fun hm4 => ?_⟩
  ·
    constructor
    · intro α
      obtain ⟨hD, hW⟩ := h3pair (m - 2) (by omega) (centre m α 0) (centre m α 1)
        (hdeg α 0) (hdeg α 1) (hcoeff0 α 0) (by rw [hcoeff0 α 1]; exact one_ne_zero)
      rw [show m - 2 + 2 = m by omega] at hD hW
      simp only [Lcount_centre h2 hm] at hD hW
      exact (solve_pair_W hqC hD (cast_W hqpos hW)).1
    · intro α β hβ
      obtain ⟨hD, hW⟩ := h3pair (m - 2) (by omega) (centre m α 0) (centre m α β)
        (hdeg α 0) (hdeg α β) (hcoeff0 α 0) (by rw [hcoeff0 α β]; exact hβ)
      rw [show m - 2 + 2 = m by omega] at hD hW
      simp only [Lcount_centre h2 hm] at hD hW
      exact (solve_pair_W hqC hD (cast_W hqpos hW)).2
  ·
    refine ⟨fun β => ?_, fun α β hα hTr => ?_, fun α β hα hTr => ?_⟩
    · have h := h0zero (m - 2) (by omega) (by omega) (centre m 0 β)
        (hdeg 0 β) (hcoeff1 0 β)
      rw [show m - 2 + 2 = m by omega] at h
      simp only [Lcount_centre h2 hm] at h
      have hC := cast_direct_sub hqpos h
      field_simp
      linear_combination hC
    · obtain ⟨c, hc⟩ := exists_not_AS h2
      have hT : (centre m α β).coeff (m - 2) * (centre m α β).coeff (m - 2 + 2)
          / ((centre m α β).coeff (m - 2 + 1)) ^ 2
          ∈ Finset.univ.image (fun x : F => x ^ 2 + x) := by
        rw [hcoeff0, hcoefftop, hcoeff1, mul_one]
        obtain ⟨x, hx⟩ := (hAS (β / α ^ 2)).mpr hTr
        exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
      have hT' : ¬ ((centre m α (α ^ 2 * c)).coeff (m - 2)
          * (centre m α (α ^ 2 * c)).coeff (m - 2 + 2)
          / ((centre m α (α ^ 2 * c)).coeff (m - 2 + 1)) ^ 2
          ∈ Finset.univ.image (fun x : F => x ^ 2 + x)) := by
        rw [hcoeff0, hcoefftop, hcoeff1, mul_one]
        have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
        rw [mul_div_cancel_left₀ c hα2]
        exact hc
      obtain ⟨hD, hS⟩ := h0pair (m - 2) (by omega) (by omega)
        (centre m α β) (centre m α (α ^ 2 * c))
        (hdeg α β) (hdeg α (α ^ 2 * c))
        (by rw [hcoeff1]; exact hα) (by rw [hcoeff1]; exact hα) hT hT'
      rw [show m - 2 + 2 = m by omega] at hD hS
      simp only [Lcount_centre h2 hm] at hD hS
      exact (solve_pair_sum hqC hD hS).1
    · have hT : (centre m α 0).coeff (m - 2) * (centre m α 0).coeff (m - 2 + 2)
          / ((centre m α 0).coeff (m - 2 + 1)) ^ 2
          ∈ Finset.univ.image (fun x : F => x ^ 2 + x) := by
        rw [hcoeff0, hcoefftop, hcoeff1, zero_mul, zero_div]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, by simp⟩
      have hT' : ¬ ((centre m α β).coeff (m - 2) * (centre m α β).coeff (m - 2 + 2)
          / ((centre m α β).coeff (m - 2 + 1)) ^ 2
          ∈ Finset.univ.image (fun x : F => x ^ 2 + x)) := by
        rw [hcoeff0, hcoefftop, hcoeff1, mul_one]
        intro hmem
        obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
        have hTr0 : Tr (β / α ^ 2) = 0 := (hAS (β / α ^ 2)).mp ⟨x, hx⟩
        rw [hTr] at hTr0
        exact one_ne_zero hTr0
      obtain ⟨hD, hS⟩ := h0pair (m - 2) (by omega) (by omega)
        (centre m α 0) (centre m α β)
        (hdeg α 0) (hdeg α β)
        (by rw [hcoeff1]; exact hα) (by rw [hcoeff1]; exact hα) hT hT'
      rw [show m - 2 + 2 = m by omega] at hD hS
      simp only [Lcount_centre h2 hm] at hD hS
      exact (solve_pair_sum hqC hD hS).2
  ·
    constructor
    · intro α
      obtain ⟨hD, hW⟩ := h1pair (m - 2) (by omega) (centre m α (α ^ 2))
        (centre m α (α ^ 2 + 1)) (hdeg α (α ^ 2)) (hdeg α (α ^ 2 + 1))
        (by rw [hcoeff1, hcoeff0, hcoefftop, mul_one])
        (by
          rw [hcoeff1, hcoeff0, hcoefftop, mul_one]
          intro hbad
          have : (1 : F) = 0 := by linear_combination -hbad
          exact one_ne_zero this)
      rw [show m - 2 + 2 = m by omega] at hD hW
      simp only [Lcount_centre h2 hm] at hD hW
      exact (solve_pair_W hqC hD (cast_W hqpos hW)).1
    · intro α β hβ
      obtain ⟨hD, hW⟩ := h1pair (m - 2) (by omega) (centre m α (α ^ 2))
        (centre m α β) (hdeg α (α ^ 2)) (hdeg α β)
        (by rw [hcoeff1, hcoeff0, hcoefftop, mul_one])
        (by rw [hcoeff1, hcoeff0, hcoefftop, mul_one]; exact fun h => hβ h.symm)
      rw [show m - 2 + 2 = m by omega] at hD hW
      simp only [Lcount_centre h2 hm] at hD hW
      exact (solve_pair_W hqC hD (cast_W hqpos hW)).2
  ·
    refine ⟨fun α β hα => ?_, ?_, fun β hβ => ?_⟩
    · have h := h2ane (m - 2) (by omega) (centre m α β) (hdeg α β)
        (by rw [hcoeff1]; exact hα)
      rw [show m - 2 + 2 = m by omega] at h
      simp only [Lcount_centre h2 hm] at h
      have hC := cast_direct h
      field_simp
      linear_combination hC
    · obtain ⟨hD, hW⟩ := h2pair (m - 2) (by omega) (centre m 0 0) (centre m 0 1)
        (hdeg 0 0) (hdeg 0 1) (hcoeff1 0 0) (hcoeff1 0 1) (hcoeff0 0 0)
        (by rw [hcoeff0 0 1]; exact one_ne_zero)
      rw [show m - 2 + 2 = m by omega] at hD hW
      simp only [Lcount_centre h2 hm] at hD hW
      have hW' : ((Fintype.card F : ℕ) : ℂ)
          * (((Ncount m (0 : F) (0 : F) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1) * ((Ncount m (0 : F) (1 : F) : ℕ) : ℂ))
          = ((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ) := by
        have hcast := congrArg (fun n : ℕ => (n : ℂ)) hW
        push_cast [Nat.cast_sub hqpos] at hcast
        linear_combination hcast
      exact (solve_m0_pair hqC hD hW').1
    · obtain ⟨hD, hW⟩ := h2pair (m - 2) (by omega) (centre m 0 0) (centre m 0 β)
        (hdeg 0 0) (hdeg 0 β) (hcoeff1 0 0) (hcoeff1 0 β) (hcoeff0 0 0)
        (by rw [hcoeff0 0 β]; exact hβ)
      rw [show m - 2 + 2 = m by omega] at hD hW
      simp only [Lcount_centre h2 hm] at hD hW
      have hW' : ((Fintype.card F : ℕ) : ℂ)
          * (((Ncount m (0 : F) (0 : F) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1) * ((Ncount m (0 : F) β : ℕ) : ℂ))
          = ((Nat.choose (Fintype.card F) m : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) (m / 2) : ℕ) : ℂ) := by
        have hcast := congrArg (fun n : ℕ => (n : ℂ)) hW
        push_cast [Nat.cast_sub hqpos] at hcast
        linear_combination hcast
      exact (solve_m0_pair hqC hD hW').2

theorem Ncount_two {Tr : F → F} (h2 : (2 : F) = 0)
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    (α β : F) :
    Ncount 2 α β = if α ≠ 0 ∧ Tr (β / α ^ 2) = 0 then 1 else 0 := by
  have hadd : ∀ a : F, a + a = 0 := by
    intro a
    have h : a + a = 2 * a := by ring
    rw [h, h2, zero_mul]
  have hcoeff : ∀ T : Finset F,
      (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (2 - 2) = ∏ x ∈ T, x := by
    intro T
    show (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff 0 = ∏ x ∈ T, x
    simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have hmem : ∀ T : Finset F,
      T ∈ (Finset.univ.powersetCard 2).filter (fun T : Finset F =>
        ∑ x ∈ T, x = α ∧
        (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (2 - 2) = β) ↔
      ∃ x y : F, x ≠ y ∧ T = {x, y} ∧ x + y = α ∧ x * y = β := by
    intro T
    constructor
    · intro hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hT
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT.1
      refine ⟨x, y, hxy, rfl, ?_, ?_⟩
      · have h := hT.2.1
        rwa [Finset.sum_pair hxy] at h
      · have h := hT.2.2
        rw [hcoeff, Finset.prod_pair hxy] at h
        exact h
    · rintro ⟨x, y, hxy, rfl, hsum, hprod⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨Finset.card_pair hxy, ?_, ?_⟩
      · rwa [Finset.sum_pair hxy]
      · rw [hcoeff, Finset.prod_pair hxy]
        exact hprod
  split_ifs with hcond
  ·
    obtain ⟨hα, hTr⟩ := hcond
    obtain ⟨u, hu⟩ := (hAS (β / α ^ 2)).mpr hTr
    set x : F := u * α with hxdef
    have hxprod : x * (x + α) = β := by
      have h1 : x * (x + α) = α ^ 2 * (u ^ 2 + u) := by
        rw [hxdef]
        ring
      rw [h1, hu, mul_comm (α ^ 2) (β / α ^ 2),
        div_mul_cancel₀ β (pow_ne_zero 2 hα)]
    have hxne : x ≠ x + α := by
      intro h
      apply hα
      linear_combination -h
    have hSeq :
        (Finset.univ.powersetCard 2).filter (fun T : Finset F =>
          ∑ x ∈ T, x = α ∧
          (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (2 - 2) = β) =
        {{x, x + α}} := by
      ext T
      rw [hmem T]
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨a, b, hab, rfl, hsum, hprod⟩
        have hb : b = a + α := by
          linear_combination hsum - a * h2
        have haprod : a * (a + α) = β := by
          rw [← hb]
          exact hprod
        have hfactor : (a + x) * (a + x + α) = 0 := by
          linear_combination haprod + hxprod + (a * x + β) * h2
        rcases mul_eq_zero.mp hfactor with h | h
        · have ha : a = x := by
            linear_combination h - x * h2
          rw [ha, hb, ha]
        · have ha : a = x + α := by
            linear_combination h - (x + α) * h2
          have hb' : b = x := by
            rw [hb, ha, add_assoc, hadd α, add_zero]
          rw [ha, hb', Finset.pair_comm]
      · intro hT
        refine ⟨x, x + α, hxne, hT, ?_, hxprod⟩
        rw [← add_assoc, hadd x, zero_add]
    unfold Ncount
    rw [hSeq]
    simp
  · have hempty :
        (Finset.univ.powersetCard 2).filter (fun T : Finset F =>
          ∑ x ∈ T, x = α ∧
          (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (2 - 2) = β) =
        ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro T hT
      rw [hmem T] at hT
      obtain ⟨a, b, hab, _hTeq, hsum, hprod⟩ := hT
      have hα : α ≠ 0 := by
        intro hα0
        apply hab
        rw [hα0] at hsum
        linear_combination hsum - b * h2
      apply hcond
      refine ⟨hα, ?_⟩
      apply (hAS (β / α ^ 2)).mp
      refine ⟨a / α, ?_⟩
      have hb : b = a + α := by
        linear_combination hsum - a * h2
      have haprod : a * (a + α) = β := by
        rw [← hb]
        exact hprod
      have h1 : (a / α) ^ 2 + a / α = (a * (a + α)) / α ^ 2 := by
        field_simp
      rw [h1, haprod]
    unfold Ncount
    rw [hempty]
    simp

lemma coeff_zero_mul (p q : Polynomial ℂ) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := by
  simp [Polynomial.coeff_mul]

lemma coeff_one_mul (p q : Polynomial ℂ) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.antidiagonal]

lemma coeff_two_mul (p q : Polynomial ℂ) :
    (p * q).coeff 2 =
      p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.antidiagonal]
  ring

lemma coeff_linear_pow (u : ℂ) (n : ℕ) :
    ((1 + Polynomial.C u * Polynomial.X) ^ n).coeff 0 = 1 ∧
    ((1 + Polynomial.C u * Polynomial.X) ^ n).coeff 1 = (n : ℂ) * u ∧
    ((1 + Polynomial.C u * Polynomial.X) ^ n).coeff 2 =
      (n : ℂ) * ((n : ℂ) - 1) / 2 * u ^ 2 := by
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [Polynomial.coeff_one]
  | succ n ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have h0 : ((1 : Polynomial ℂ) + Polynomial.C u * Polynomial.X).coeff 0 = 1 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X]
        simp
      have h1 : ((1 : Polynomial ℂ) + Polynomial.C u * Polynomial.X).coeff 1 = u := by
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X]
        simp
      have h2 : ((1 : Polynomial ℂ) + Polynomial.C u * Polynomial.X).coeff 2 = 0 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
          Polynomial.coeff_X]
        simp
      rw [pow_succ]
      refine ⟨?_, ?_, ?_⟩
      · rw [coeff_zero_mul, ih0, h0, mul_one]
      · rw [coeff_one_mul, ih0, ih1, h0, h1]
        push_cast
        ring
      · rw [coeff_two_mul, ih0, ih1, ih2, h0, h1, h2]
        push_cast
        ring

lemma coeff_zero_linear_pow (u : ℂ) (n : ℕ) :
    ((1 + Polynomial.C u * Polynomial.X) ^ n).coeff 0 = 1 :=
  (coeff_linear_pow u n).1

lemma coeff_one_linear_pow (u : ℂ) (n : ℕ) :
    ((1 + Polynomial.C u * Polynomial.X) ^ n).coeff 1 = (n : ℂ) * u :=
  (coeff_linear_pow u n).2.1

lemma coeff_two_linear_pow (u : ℂ) (n : ℕ) :
    ((1 + Polynomial.C u * Polynomial.X) ^ n).coeff 2 =
      (n : ℂ) * ((n : ℂ) - 1) / 2 * u ^ 2 :=
  (coeff_linear_pow u n).2.2

theorem two_kappa_coeff_two {r : ℕ} (hr : 2 ≤ r) :
    (2 : ℂ) * Complex.I ^ (r % 2) * (PrPoly r).coeff 2 = ((2 ^ r : ℕ) : ℂ) := by
  have hmodlt : r % 2 < 2 := Nat.mod_lt r (by norm_num)
  have heQ : 2 ^ ((r - 2) / 2) ≤ 2 ^ (r - 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hdQ : (r % 2) * 2 ^ ((r - 2) / 2) ≤ 2 ^ (r - 2) := by
    calc (r % 2) * 2 ^ ((r - 2) / 2) ≤ 1 * 2 ^ ((r - 2) / 2) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ ((r - 2) / 2) := one_mul _
      _ ≤ 2 ^ (r - 2) := heQ
  have hcoeff : (PrPoly r).coeff 2 =
      2 * (((2 ^ ((r - 2) / 2) : ℕ) : ℂ) -
        (((r % 2) * 2 ^ ((r - 2) / 2) : ℕ) : ℂ) * Complex.I) ^ 2 := by
    have hA : (((1 : ℕ) : Polynomial ℂ) + Polynomial.X) =
        1 + Polynomial.C (1 : ℂ) * Polynomial.X := by simp
    have hB : (((1 : ℕ) : Polynomial ℂ) - Polynomial.C Complex.I * Polynomial.X) =
        1 + Polynomial.C (-Complex.I) * Polynomial.X := by
      simp only [Nat.cast_one, Polynomial.C_neg, neg_mul]
      ring
    have hC : (((1 : ℕ) : Polynomial ℂ) - Polynomial.X) =
        1 + Polynomial.C (-1 : ℂ) * Polynomial.X := by
      simp only [Nat.cast_one, Polynomial.C_neg, Polynomial.C_1, neg_mul, one_mul]
      ring
    have hD : (((1 : ℕ) : Polynomial ℂ) + Polynomial.C Complex.I * Polynomial.X) =
        1 + Polynomial.C Complex.I * Polynomial.X := by simp
    unfold PrPoly
    rw [hA, hB, hC, hD]
    simp only [coeff_two_mul, coeff_one_mul, coeff_zero_mul,
      coeff_zero_linear_pow, coeff_one_linear_pow, coeff_two_linear_pow,
      Nat.cast_add, Nat.cast_sub heQ, Nat.cast_sub hdQ]
    linear_combination (-(((2 ^ (r - 2) : ℕ) : ℂ))) * Complex.I_sq
  rw [hcoeff]
  rcases (by omega : r % 2 = 0 ∨ r % 2 = 1) with hmod | hmod
  · have he_sq : (2 ^ ((r - 2) / 2)) ^ 2 = 2 ^ (r - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hpow_nat : 2 ^ r = 4 * (2 ^ ((r - 2) / 2)) ^ 2 := by
      rw [he_sq]
      calc 2 ^ r = 2 ^ ((r - 2) + 2) := by congr 1; omega
        _ = 2 ^ (r - 2) * 2 ^ 2 := pow_add _ _ _
        _ = 4 * 2 ^ (r - 2) := by ring
    have hpow_c : ((2 ^ r : ℕ) : ℂ) =
        4 * (((2 ^ ((r - 2) / 2) : ℕ) : ℂ)) ^ 2 := by
      exact_mod_cast hpow_nat
    rw [hmod, hpow_c]
    simp only [pow_zero, zero_mul, Nat.cast_zero]
    ring
  · have he_sq : (2 ^ ((r - 2) / 2)) ^ 2 = 2 ^ (r - 3) := by
      rw [← pow_mul]
      congr 1
      omega
    have hpow_nat : 2 ^ r = 8 * (2 ^ ((r - 2) / 2)) ^ 2 := by
      rw [he_sq]
      calc 2 ^ r = 2 ^ ((r - 3) + 3) := by congr 1; omega
        _ = 2 ^ (r - 3) * 2 ^ 3 := pow_add _ _ _
        _ = 8 * 2 ^ (r - 3) := by ring
    have hpow_c : ((2 ^ r : ℕ) : ℂ) =
        8 * (((2 ^ ((r - 2) / 2) : ℕ) : ℂ)) ^ 2 := by
      exact_mod_cast hpow_nat
    rw [hmod, hpow_c]
    simp only [pow_one, one_mul]
    linear_combination
      (4 * (((2 ^ ((r - 2) / 2) : ℕ) : ℂ)) ^ 2 * Complex.I -
        8 * (((2 ^ ((r - 2) / 2) : ℕ) : ℂ)) ^ 2) * Complex.I_sq

theorem Ncount_values (h4448 : GapTwoParityResult.{u}) (h2 : (2 : F) = 0)
    {r : ℕ} {Tr : F → F} (hq : Fintype.card F = 2 ^ r) (hr : 2 ≤ r)
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    {m : ℕ} (hm : 2 ≤ m) :
    NcountValuesType Tr r m := by
  by_cases hm2 : m = 2
  · subst hm2
    unfold NcountValuesType
    have hqpos : 1 ≤ Fintype.card F := by rw [hq]; exact Nat.one_le_two_pow
    have hqC : ((Fintype.card F : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by omega : Fintype.card F ≠ 0)
    have hΔ : 2 * Complex.I ^ (r % 2) * (PrPoly r).coeff 2
        = ((Fintype.card F : ℕ) : ℂ) := by
      rw [two_kappa_coeff_two hr, ← hq]
    have keyC : 2 * ((Nat.choose (Fintype.card F) 2 : ℕ) : ℂ)
        = ((Fintype.card F : ℕ) : ℂ) * (((Fintype.card F : ℕ) : ℂ) - 1) := by
      have hnat : 2 * Nat.choose (Fintype.card F) 2
          = Fintype.card F * (Fintype.card F - 1) := by
        rw [Nat.choose_two_right]
        exact (mul_comm 2 _).trans
          (Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self _))
      have hcast := congrArg (fun n : ℕ => (n : ℂ)) hnat
      push_cast [Nat.cast_sub hqpos] at hcast
      linear_combination hcast
    have keyH : ((Fintype.card F : ℕ) : ℂ)
        = 2 * ((Nat.choose (Fintype.card F / 2) (2 / 2) : ℕ) : ℂ) := by
      have hnat : Fintype.card F = 2 * Nat.choose (Fintype.card F / 2) (2 / 2) := by
        show Fintype.card F = 2 * Nat.choose (Fintype.card F / 2) 1
        rw [Nat.choose_one_right, hq]
        have h1 : 2 ^ r / 2 = 2 ^ (r - 1) := by
          rw [← Nat.pow_div (by omega) (by norm_num)]
        rw [h1]
        calc 2 ^ r = 2 ^ ((r - 1) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (r - 1) := by rw [pow_succ]; ring
      exact_mod_cast hnat
    refine ⟨fun hm4 => by omega, fun _ => ?_, fun hm4 => by omega,
      fun hm4 => by omega⟩
    refine ⟨fun β => ?_, fun α β hα hTr => ?_, fun α β hα hTr => ?_⟩
    · have hN0 : Ncount 2 (0 : F) β = 0 := by simp [Ncount_two h2 hAS]
      rw [hN0]
      simp only [Nat.cast_zero]
      have key : 2 * (((Nat.choose (Fintype.card F) 2 : ℕ) : ℂ)
          - (((Fintype.card F : ℕ) : ℂ) - 1)
            * ((Nat.choose (Fintype.card F / 2) (2 / 2) : ℕ) : ℂ)) = 0 := by
        linear_combination keyC + (((Fintype.card F : ℕ) : ℂ) - 1) * keyH
      have hzero : ((Nat.choose (Fintype.card F) 2 : ℕ) : ℂ)
          - (((Fintype.card F : ℕ) : ℂ) - 1)
            * ((Nat.choose (Fintype.card F / 2) (2 / 2) : ℕ) : ℂ) = 0 := by
        rcases mul_eq_zero.mp key with h | h
        · norm_num at h
        · exact h
      rw [hzero, zero_div]
    · rw [Ncount_two h2 hAS, ite_eq_left ⟨hα, hTr⟩]
      have key : 2 * (((Nat.choose (Fintype.card F) 2 : ℕ) : ℂ)
          + ((Nat.choose (Fintype.card F / 2) (2 / 2) : ℕ) : ℂ))
          = ((Fintype.card F : ℕ) : ℂ) ^ 2 := by
        linear_combination keyC - keyH
      have hCH : (((Nat.choose (Fintype.card F) 2 : ℕ) : ℂ)
            + ((Nat.choose (Fintype.card F / 2) (2 / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2 = 1 / 2 := by
        field_simp
        linear_combination key
      rw [hΔ, hCH]
      have hhalf : ((Fintype.card F : ℕ) : ℂ)
          / (2 * ((Fintype.card F : ℕ) : ℂ)) = 1 / 2 := by field_simp
      rw [hhalf]
      norm_num
    · rw [Ncount_two h2 hAS, ite_eq_right (by
        rintro ⟨-, hTr0⟩; rw [hTr] at hTr0; exact one_ne_zero hTr0)]
      have key : 2 * (((Nat.choose (Fintype.card F) 2 : ℕ) : ℂ)
          + ((Nat.choose (Fintype.card F / 2) (2 / 2) : ℕ) : ℂ))
          = ((Fintype.card F : ℕ) : ℂ) ^ 2 := by
        linear_combination keyC - keyH
      have hCH : (((Nat.choose (Fintype.card F) 2 : ℕ) : ℂ)
            + ((Nat.choose (Fintype.card F / 2) (2 / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2 = 1 / 2 := by
        field_simp
        linear_combination key
      simp only [Nat.cast_zero]
      rw [hΔ, hCH]
      have hhalf : ((Fintype.card F : ℕ) : ℂ)
          / (2 * ((Fintype.card F : ℕ) : ℂ)) = 1 / 2 := by field_simp
      rw [hhalf, sub_self]
  · exact Ncount_values_ge_three h4448 h2 hq hr hAS (by omega)

noncomputable def codePoly {k : ℕ} (f : Fin k → F) : F[X] :=
  ∑ i : Fin k, C (f i) * X ^ (i : ℕ)

lemma eval_codePoly {k : ℕ} (f : Fin k → F) (x : F) :
    (codePoly f).eval x = ∑ i : Fin k, f i * x ^ (i : ℕ) := by
  show Polynomial.evalRingHom x (codePoly f) = _
  unfold codePoly
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp

lemma coeff_codePoly_apply {k : ℕ} (f : Fin k → F) (i : Fin k) :
    (codePoly f).coeff (i : ℕ) = f i := by
  have h : (codePoly f).coeff (i : ℕ)
      = ∑ j : Fin k, if (i : ℕ) = (j : ℕ) then f j else 0 := by
    simp [codePoly]
  rw [h, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Fin.val_ne_of_ne (Ne.symm hji)]
  · simp

lemma coeff_codePoly_of_ge {k : ℕ} (f : Fin k → F) {n : ℕ} (hn : k ≤ n) :
    (codePoly f).coeff n = 0 := by
  have h : (codePoly f).coeff n
      = ∑ j : Fin k, if n = (j : ℕ) then f j else 0 := by
    simp [codePoly]
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  simp [ne_of_gt (lt_of_lt_of_le j.isLt hn)]

lemma natDegree_codePoly_lt {k : ℕ} (hk : 1 ≤ k) (f : Fin k → F) :
    (codePoly f).natDegree < k := by
  by_cases h0 : codePoly f = 0
  · rw [h0]; simp; omega
  · rw [natDegree_lt_iff_degree_lt h0, degree_lt_iff_coeff_zero]
    intro n hn
    exact coeff_codePoly_of_ge f (by omega)

lemma codePoly_coeff {k : ℕ} {p : F[X]} (hp : p.natDegree < k) :
    codePoly (fun i : Fin k => p.coeff (i : ℕ)) = p := by
  ext n
  by_cases hn : n < k
  · rw [coeff_codePoly_apply _ ⟨n, hn⟩]
  · rw [coeff_codePoly_of_ge _ (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega)]

lemma fin_count_eq_Lcount {k : ℕ} (hk : 1 ≤ k) (h : F[X]) :
    (Finset.univ.filter (fun f : Fin k → F =>
      (Finset.univ.filter (fun x : F =>
        (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
    = Lcount (k + 2) h := by
  unfold Lcount
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun f _ => codePoly f)
  · intro f hf
    simp only [Finset.coe_filter, Finset.mem_coe, mem_filter, mem_univ, true_and] at hf
    refine ⟨natDegree_codePoly_lt hk f, ?_⟩
    have hset : {x : F | (codePoly f).eval x = h.eval x}
        = ↑(Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)) := by
      ext x
      simp [eval_codePoly]
    rw [hset, Set.ncard_coe_finset]
    exact hf
  · intro f g _ _ hEq
    funext i
    have h1 := coeff_codePoly_apply f i
    have h2 := coeff_codePoly_apply g i
    rw [hEq] at h1
    rw [h1] at h2
    exact h2
  · intro p hp
    obtain ⟨hpdeg, hpcard⟩ := hp
    have hpdeg' : p.natDegree < k := by omega
    refine ⟨fun i : Fin k => p.coeff (i : ℕ), ?_, codePoly_coeff hpdeg'⟩
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_setOf_eq]
    have hfilter : (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, p.coeff (i : ℕ) * x ^ (i : ℕ)) = h.eval x))
        = Finset.univ.filter (fun x : F => p.eval x = h.eval x) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      have hev : ∀ x : F, (∑ i : Fin k, p.coeff (i : ℕ) * x ^ (i : ℕ))
          = p.eval x := by
        intro x
        rw [← eval_codePoly, codePoly_coeff hpdeg']
      simp only [mem_filter, mem_univ, true_and, hev]
    rw [hfilter]
    show (agreeSet h p).card = k + 2
    rw [agreeSet_card]
    exact hpcard

theorem N_values (h4448 : GapTwoParityResult.{u}) (h2 : (2 : F) = 0)
    {k r : ℕ} {Tr : F → F} {Nm : F → F → ℕ}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hq : Fintype.card F = 2 ^ r)
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    (hNm : ∀ α β : F, Nm α β = Ncount (k + 1) α β) :
    (k % 4 = 0 →
      (∀ α : F, GapTwoIdentScratch.Ncast Nm α 0
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * GapTwoIdentScratch.Dplus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 1)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (∀ α β : F, β ≠ 0 → GapTwoIdentScratch.Ncast Nm α β
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            - GapTwoIdentScratch.Dplus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 1)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) ∧
    (k % 4 = 1 →
      (∀ β : F, GapTwoIdentScratch.Ncast Nm 0 β
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            - (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) ((k + 1) / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 →
        GapTwoIdentScratch.Ncast Nm α β
          = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
              + ((Nat.choose (Fintype.card F / 2) ((k + 1) / 2) : ℕ) : ℂ))
              / ((Fintype.card F : ℕ) : ℂ) ^ 2
            + GapTwoIdentScratch.Dkappa (Complex.I ^ (r % 2))
                ((PrPoly r).coeff (k + 1))
              / (2 * ((Fintype.card F : ℕ) : ℂ))) ∧
      (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 →
        GapTwoIdentScratch.Ncast Nm α β
          = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
              + ((Nat.choose (Fintype.card F / 2) ((k + 1) / 2) : ℕ) : ℂ))
              / ((Fintype.card F : ℕ) : ℂ) ^ 2
            - GapTwoIdentScratch.Dkappa (Complex.I ^ (r % 2))
                ((PrPoly r).coeff (k + 1))
              / (2 * ((Fintype.card F : ℕ) : ℂ)))) ∧
    (k % 4 = 2 →
      (∀ α : F, GapTwoIdentScratch.Ncast Nm α (α ^ 2)
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * GapTwoIdentScratch.Dminus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 1)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (∀ α β : F, β ≠ α ^ 2 → GapTwoIdentScratch.Ncast Nm α β
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            - GapTwoIdentScratch.Dminus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 1)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) ∧
    (k % 4 = 2 + 1 →
      (∀ α β : F, α ≠ 0 → GapTwoIdentScratch.Ncast Nm α β
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            - ((Nat.choose (Fintype.card F / 2) ((k + 1) / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (GapTwoIdentScratch.Ncast Nm 0 0
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) ((k + 1) / 2) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) ^ 2 - ((Fintype.card F : ℕ) : ℂ))
              * (PrPoly r).coeff (k + 1))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (∀ β : F, β ≠ 0 → GapTwoIdentScratch.Ncast Nm 0 β
        = (((Nat.choose (Fintype.card F) (k + 1) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) ((k + 1) / 2) : ℕ) : ℂ)
            - ((Fintype.card F : ℕ) : ℂ) * (PrPoly r).coeff (k + 1))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) := by
  have hvals := Ncount_values h4448 h2 hq hr hAS (m := k + 1) (by omega)
  unfold NcountValuesType at hvals
  obtain ⟨v1, v2, v3, v0⟩ := hvals
  have hcast : ∀ α β : F, GapTwoIdentScratch.Ncast Nm α β
      = ((Ncount (k + 1) α β : ℕ) : ℂ) := by
    intro α β
    unfold GapTwoIdentScratch.Ncast
    rw [hNm α β]
  refine ⟨fun hk4 => ?_, fun hk4 => ?_, fun hk4 => ?_, fun hk4 => ?_⟩
  · obtain ⟨h1, h2'⟩ := v1 (by omega)
    exact ⟨fun α => by rw [hcast]; exact h1 α,
      fun α β hβ => by rw [hcast]; exact h2' α β hβ⟩
  · obtain ⟨h1, h2', h3⟩ := v2 (by omega)
    exact ⟨fun β => by rw [hcast]; exact h1 β,
      fun α β hα hTr => by rw [hcast]; exact h2' α β hα hTr,
      fun α β hα hTr => by rw [hcast]; exact h3 α β hα hTr⟩
  · obtain ⟨h1, h2'⟩ := v3 (by omega)
    exact ⟨fun α => by rw [hcast]; exact h1 α,
      fun α β hβ => by rw [hcast]; exact h2' α β hβ⟩
  · obtain ⟨h1, h2', h3⟩ := v0 (by omega)
    exact ⟨fun α β hα => by rw [hcast]; exact h1 α β hα,
      by rw [hcast]; exact h2',
      fun β hβ => by rw [hcast]; exact h3 β hβ⟩

theorem L_values (h4448 : GapTwoParityResult.{u}) (h2 : (2 : F) = 0)
    {k r : ℕ} {Tr : F → F}
    (hk : 1 ≤ k) (hr : 2 ≤ r) (hq : Fintype.card F = 2 ^ r)
    (hAS : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0)
    (h : F[X]) (hh : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    (k % 4 = 0 →
      (h.coeff (k + 1) / h.coeff (k + 2) = 0 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            - (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) ((k + 2) / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (h.coeff (k + 1) / h.coeff (k + 2) ≠ 0 →
        Tr ((h.coeff k / h.coeff (k + 2))
          / (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2) = 0 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            + ((Nat.choose (Fintype.card F / 2) ((k + 2) / 2) : ℕ) : ℂ))
            / ((Fintype.card F : ℕ) : ℂ) ^ 2
          + GapTwoIdentScratch.Dkappa (Complex.I ^ (r % 2))
              ((PrPoly r).coeff (k + 2))
            / (2 * ((Fintype.card F : ℕ) : ℂ))) ∧
      (h.coeff (k + 1) / h.coeff (k + 2) ≠ 0 →
        Tr ((h.coeff k / h.coeff (k + 2))
          / (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2) = 1 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            + ((Nat.choose (Fintype.card F / 2) ((k + 2) / 2) : ℕ) : ℂ))
            / ((Fintype.card F : ℕ) : ℂ) ^ 2
          - GapTwoIdentScratch.Dkappa (Complex.I ^ (r % 2))
              ((PrPoly r).coeff (k + 2))
            / (2 * ((Fintype.card F : ℕ) : ℂ)))) ∧
    (k % 4 = 1 →
      (h.coeff k / h.coeff (k + 2)
          = (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * GapTwoIdentScratch.Dminus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 2)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (h.coeff k / h.coeff (k + 2)
          ≠ (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            - GapTwoIdentScratch.Dminus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 2)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) ∧
    (k % 4 = 2 →
      (h.coeff (k + 1) / h.coeff (k + 2) ≠ 0 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            - ((Nat.choose (Fintype.card F / 2) ((k + 2) / 2) : ℕ) : ℂ))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (h.coeff (k + 1) / h.coeff (k + 2) = 0 →
        h.coeff k / h.coeff (k + 2) = 0 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) ((k + 2) / 2) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) ^ 2 - ((Fintype.card F : ℕ) : ℂ))
              * (PrPoly r).coeff (k + 2))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (h.coeff (k + 1) / h.coeff (k + 2) = 0 →
        h.coeff k / h.coeff (k + 2) ≠ 0 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * ((Nat.choose (Fintype.card F / 2) ((k + 2) / 2) : ℕ) : ℂ)
            - ((Fintype.card F : ℕ) : ℂ) * (PrPoly r).coeff (k + 2))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) ∧
    (k % 4 = 2 + 1 →
      (h.coeff k / h.coeff (k + 2) = 0 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            + (((Fintype.card F : ℕ) : ℂ) - 1)
              * GapTwoIdentScratch.Dplus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 2)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2) ∧
      (h.coeff k / h.coeff (k + 2) ≠ 0 →
        GapTwoRootWiring.Lc (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
        = (((Nat.choose (Fintype.card F) (k + 2) : ℕ) : ℂ)
            - GapTwoIdentScratch.Dplus (2 ^ ((r - 2) / 2))
                  ((r % 2) * 2 ^ ((r - 2) / 2)) ((PrPoly r).coeff (k + 2)))
          / ((Fintype.card F : ℕ) : ℂ) ^ 2)) := by
  have hd : h.natDegree = k + 2 := natDegree_eq_of_degree_eq_some hh
  have hbridge : (Finset.univ.filter (fun f : Fin k → F =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 2)).card
      = Ncount (k + 2) (h.coeff (k + 1) / h.coeff (k + 2))
          (h.coeff k / h.coeff (k + 2)) := by
    rw [fin_count_eq_Lcount hk h, Lcount_eq_Ncount h2 (by omega) hd]
    congr 2 <;> congr 1 <;> omega
  have hvals := Ncount_values h4448 h2 hq hr hAS (m := k + 2) (by omega)
  unfold NcountValuesType at hvals
  obtain ⟨v1, v2, v3, v0⟩ := hvals
  have hLc : ∀ n : ℕ, GapTwoRootWiring.Lc n = (n : ℂ) := fun n => rfl
  refine ⟨fun hk4 => ?_, fun hk4 => ?_, fun hk4 => ?_, fun hk4 => ?_⟩
  · obtain ⟨h1, h2', h3⟩ := v2 (by omega)
    refine ⟨fun ha => ?_, fun ha hTr => ?_, fun ha hTr => ?_⟩
    · rw [hLc, hbridge, ha]; exact h1 _
    · rw [hLc, hbridge]; exact h2' _ _ ha hTr
    · rw [hLc, hbridge]; exact h3 _ _ ha hTr
  · obtain ⟨h1, h2'⟩ := v3 (by omega)
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hLc, hbridge, hb]; exact h1 _
    · rw [hLc, hbridge]; exact h2' _ _ hb
  · obtain ⟨h1, h2', h3⟩ := v0 (by omega)
    refine ⟨fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
    · rw [hLc, hbridge]; exact h1 _ _ ha
    · rw [hLc, hbridge, ha, hb]; exact h2'
    · rw [hLc, hbridge, ha]; exact h3 _ hb
  · obtain ⟨h1, h2'⟩ := v1 (by omega)
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hLc, hbridge, hb]; exact h1 _
    · rw [hLc, hbridge]; exact h2' _ _ hb

end GapTwoInputs4448

open Polynomial Finset

namespace GapTwoQ2

variable {F : Type} [Field F] {h : Polynomial F}

noncomputable def agreeC [Fintype F] [DecidableEq F] (h : Polynomial F) (c : F) : Finset F :=
  Finset.univ.filter (fun x => c = h.eval x)

lemma add_self_char2 (h2 : (2 : F) = 0) (t : F) : t + t = 0 := by
  have ht : t + t = 2 * t := by ring
  rw [ht, h2, zero_mul]

lemma univ_eq_zero_one [Fintype F] [DecidableEq F] (hq : Fintype.card F = 2) :
    (Finset.univ : Finset F) = {0, 1} := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, hq]
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  simp [h01]

lemma eq_zero_or_one [Fintype F] [DecidableEq F] (hq : Fintype.card F = 2) (x : F) :
    x = 0 ∨ x = 1 := by
  have hx := Finset.mem_univ x
  rw [univ_eq_zero_one hq] at hx
  simpa using hx

lemma cubic_eval (h2 : (2 : F) = 0) (hh : h.Monic) (hd : h.natDegree = 3) :
    h.eval 1 + h.eval 0 = 1 + h.coeff 2 + h.coeff 1 := by
  have hform : h = X ^ 3 + C (h.coeff 2) * X ^ 2 + C (h.coeff 1) * X + C (h.coeff 0) := by
    ext n
    by_cases hn : n ≤ 3
    · have h3 : h.coeff 3 = 1 := by rw [← hd]; exact hh.coeff_natDegree
      interval_cases n <;> simp [h3]
    · rw [coeff_eq_zero_of_natDegree_lt (p := h) (by omega)]
      simp [coeff_X_pow, coeff_X, coeff_C, show n ≠ 3 by omega, show n ≠ 2 by omega,
        show (1 : ℕ) ≠ n by omega, show n ≠ 0 by omega]
  rw [hform]
  simp
  linear_combination (h.coeff 0) * h2

lemma q2_k1_count [Fintype F] [DecidableEq F] (h2 : (2 : F) = 0) (hq : Fintype.card F = 2)
    (hh : h.Monic) (hd : h.natDegree = 3) :
    (Finset.univ.filter (fun c : F => (agreeC h c).card = 2)).card
      = if h.coeff 1 = (h.coeff 2) ^ 2 then 0 else 1 := by
  have hmem : ∀ x : F, x = 0 ∨ x = 1 := fun x => eq_zero_or_one hq x
  have hsq : ∀ x : F, x ^ 2 = x := by
    intro x; rcases hmem x with rfl | rfl <;> simp
  have heval := cubic_eval h2 hh hd
  have hiff : h.eval 0 = h.eval 1 ↔ h.coeff 1 ≠ (h.coeff 2) ^ 2 := by
    rw [hsq]
    constructor
    · intro he hbad
      rw [← hbad] at heval
      have hsum : h.eval 1 + h.eval 0 = 1 := by
        linear_combination heval + (h.coeff 1) * h2
      rw [← he, add_self_char2 h2] at hsum
      exact zero_ne_one hsum
    · intro hne
      rcases hmem (h.coeff 2) with ha | ha <;> rcases hmem (h.coeff 1) with hb | hb <;>
        simp [ha, hb] at hne heval ⊢ <;> linear_combination heval - (h.eval 1) * h2 + h2
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have hagree_eq : ∀ c : F, (agreeC h c).card = 2 → agreeC h c = {0, 1} := by
    intro c hc
    apply Finset.eq_of_subset_of_card_le
    · rw [← univ_eq_zero_one hq]; exact Finset.subset_univ _
    · rw [hc]; simp [h01]
  by_cases hbad : h.coeff 1 = (h.coeff 2) ^ 2
  · simp only [hbad, ite_true]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _ hc
    have heq := hagree_eq c hc
    have h0 : (0 : F) ∈ agreeC h c := by rw [heq]; simp
    have h1 : (1 : F) ∈ agreeC h c := by rw [heq]; simp
    simp only [agreeC, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    exact (hiff.mp (h0.symm.trans h1)) hbad
  · simp only [hbad, ite_false]
    have he : h.eval 0 = h.eval 1 := hiff.mpr hbad
    have hfilter : Finset.univ.filter (fun c : F => (agreeC h c).card = 2)
        = {h.eval 0} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hc
        have heq := hagree_eq c hc
        have h0 : (0 : F) ∈ agreeC h c := by rw [heq]; simp
        simp only [agreeC, Finset.mem_filter, Finset.mem_univ, true_and] at h0
        exact h0
      · intro rfl
        have heq : agreeC h (h.eval 0) = {0, 1} := by
          ext x
          simp only [agreeC, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          rcases hmem x with rfl | rfl
          · simp
          · simp [he]
        rw [heq]; simp [h01]
    rw [hfilter, Finset.card_singleton]

theorem q_eq_two_clause :
∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
  1 ≤ k → r = 1 → Fintype.card F = 2 ^ r → (2 : F) = 0 →
  ∀ h : Polynomial F, h.degree = ((k + 2 : ℕ) : WithBot ℕ) →
  let a : F := h.coeff (k + 1) / h.coeff (k + 2)
  let b : F := h.coeff k / h.coeff (k + 2)
  let agree : (Fin k → F) → ℕ := fun f =>
    (Finset.univ.filter (fun x : F =>
      (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
  let L2 : ℕ := (Finset.univ.filter
    (fun f : Fin k → F => agree f = k + 1)).card
  (k = 1 → (b = a ^ 2 ∧ L2 = 0) ∨ (b ≠ a ^ 2 ∧ L2 = 1)) ∧
  (2 ≤ k → L2 = 0) := by
  intro F _ _ _ k r _hk hr hcard h2 h hdeg
  subst hr
  have hcard2 : Fintype.card F = 2 := by simpa using hcard

  show (k = 1 →
      (h.coeff k / h.coeff (k + 2) = (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 1)).card = 0) ∨
      (h.coeff k / h.coeff (k + 2) ≠ (h.coeff (k + 1) / h.coeff (k + 2)) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin k → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 1)).card = 1)) ∧
    (2 ≤ k →
      (Finset.univ.filter (fun f : Fin k → F =>
        (Finset.univ.filter (fun x : F =>
          (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card = k + 1)).card = 0)
  constructor
  · intro hk1
    subst hk1

    show (h.coeff 1 / h.coeff 3 = (h.coeff 2 / h.coeff 3) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin 1 → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x)).card = 2)).card = 0) ∨
      (h.coeff 1 / h.coeff 3 ≠ (h.coeff 2 / h.coeff 3) ^ 2 ∧
        (Finset.univ.filter (fun f : Fin 1 → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x)).card = 2)).card = 1)
    have hdeg3 : h.natDegree = 3 :=
      natDegree_eq_of_degree_eq_some (by simpa using hdeg)
    have hh0 : h ≠ 0 := by
      intro hh
      rw [hh] at hdeg
      simp at hdeg
    have hc3ne : h.coeff 3 ≠ 0 := by
      have hlc := leadingCoeff_ne_zero.mpr hh0
      unfold leadingCoeff at hlc
      rwa [hdeg3] at hlc
    have hc3 : h.coeff 3 = 1 := by
      rcases eq_zero_or_one hcard2 (h.coeff 3) with h0 | h1
      · exact absurd h0 hc3ne
      · exact h1
    have hmonic : h.Monic := by
      unfold Monic leadingCoeff
      rw [hdeg3, hc3]

    have hL2 : (Finset.univ.filter (fun f : Fin 1 → F =>
          (Finset.univ.filter (fun x : F =>
            (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x)).card = 2)).card
        = (Finset.univ.filter (fun c : F => (agreeC h c).card = 2)).card := by
      refine Finset.card_bij' (fun f _ => f 0) (fun c _ => fun _ => c) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfilter : agreeC h (f 0)
            = Finset.univ.filter (fun x : F =>
                (∑ i : Fin 1, f i * x ^ (i : ℕ)) = h.eval x) := by
          ext x
          simp [agreeC]
        rw [hfilter]
        exact hf.2
      · intro c hc
        rw [Finset.mem_filter] at hc ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfilter : Finset.univ.filter (fun x : F =>
              (∑ i : Fin 1, (fun _ => c) i * x ^ (i : ℕ)) = h.eval x)
            = agreeC h c := by
          ext x
          simp [agreeC]
        rw [hfilter]
        exact hc.2
      · intro f _
        funext i
        rw [Fin.fin_one_eq_zero i]
      · intro c _
        rfl
    rw [hc3, hL2, q2_k1_count h2 hcard2 hmonic hdeg3]
    by_cases hbad : h.coeff 1 = (h.coeff 2) ^ 2
    · have hif : (if h.coeff 1 = (h.coeff 2) ^ 2 then (0 : ℕ) else 1) = 0 := by
        simp [hbad]
      rw [hif]
      exact Or.inl ⟨by simpa using hbad, rfl⟩
    · have hif : (if h.coeff 1 = (h.coeff 2) ^ 2 then (0 : ℕ) else 1) = 1 := by
        simp [hbad]
      rw [hif]
      exact Or.inr ⟨by simpa using hbad, rfl⟩
  · intro hk2

    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro f _ hf
    have hle : (Finset.univ.filter (fun x : F =>
        (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
        ≤ (Finset.univ : Finset F).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_univ, hcard2] at hle
    omega

end GapTwoQ2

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

#print axioms GapTwoGlue.root_of_4448
