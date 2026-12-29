/-
MEASUREMENT ONLY (2026-12-29, Muse 4). Root statement draft for the
gap-two second level in characteristic 2, from
2026-12-29-gap-two-paper-regate.md §§1-3,6. Declared as an `axiom`
purely so the file is sorry-free scaffolding for size measurement;
this is NOT a proof and was NOT compiled in this run (no Lean
toolchain available locally; importing/building fetched repo code
was out of scope for this run). In the submission bundle this must
be a `theorem` with the same type.

Design (re-gate §6): baseline (Mathlib) names only, no self-defined
constants in the statement, local `let`s, abstract numerals
(`one two four`, pinned by hypotheses) in the structural/type
positions (degrees, agreement counts, residues, `q = two^r`).
One centre `h` quantified once; conjuncts:
  (0) Sigma_t identity  L2 + (k+2) * L = S(a,b),  S = sum_t N_{k+1};
  (1)-(10) closed L2 values in every class, r >= 2, as
      2 * q^2 * L2 = 2 * B + correction   in ℂ,
      B = q * C(q,k+1) - (k+2) * C(q,k+2);
  (11) q = 2 clause (r = 1).
Separation/parity are corollaries of the exact values (re-gate §4)
and are deliberately NOT conjuncts (size risk, §6).
Trace is written as the Frobenius sum, so no trace instance is
needed: Tr(z) = sum_{i<r} z^(2^i) ∈ {0,1}. The Tr = 1 branch is
stated as `tr ≠ 0` (equivalent under the hypotheses, since the
absolute trace lies in {0,1}) so the class partition is
syntactically exhaustive. Casts into ℂ / WithBot ℕ are explicit
(audit 2026-12-29, statement/FINDINGS.md).
N_m(alpha,beta) is the card of m-subsets with sum alpha and
second elementary symmetric function beta, the latter read off as
a coefficient of prod_{x in S} (X + x) (valid here: m = k+1 >= 2).
Delta combinations are written out per residue (re-gate §1):
  m = 1 mod 4: (2e + 2di) p_m    m = 2 mod 4: 2 * kappa * p_m
  m = 3 mod 4: (2e - 2di) p_m    m = 0 mod 4: p_m (raw)
with Q = 2^(r-2), e = 2^((r-2)/2), d = (r%2) * e,
kappa = I^(r%2), P_r as in re-gate §1, p_m = coeff of P_r.
-/
import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

open Polynomial Finset

namespace GapTwoSecondLevelMeas

axiom root_statement :
    ∀ (one two four : ℕ), one = 1 → two = 2 → four = 4 →
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (k r : ℕ),
      one ≤ k → Fintype.card F = two ^ r → (two : F) = 0 →
      ∀ h : Polynomial F, h.degree = ((k + two : ℕ) : WithBot ℕ) →
      let q : ℕ := Fintype.card F
      let a : F := h.coeff (k + one) / h.coeff (k + two)
      let b : F := h.coeff k / h.coeff (k + two)
      -- codewords counted via coefficient functions Fin k → F
      -- (Polynomial F itself has no Fintype instance)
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
      -- (0) Sigma_t identity, all q
      L2 + (k + two) * L = S ∧
      (two ≤ r →
        -- k = 0 mod 4
        (k % four = 0 → a = 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (H2 : ℂ)) ∧
        (k % four = 0 → a ≠ 0 → tr = 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * (q : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * (H2 : ℂ) - (q : ℂ) * ((k + two : ℕ) : ℂ) * ((two : ℂ) * κ * p2)) ∧
        (k % four = 0 → a ≠ 0 → tr ≠ 0 →
          lhs = (two : ℂ) * B - (two : ℂ) * (q : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * (H2 : ℂ) + (q : ℂ) * ((k + two : ℕ) : ℂ) * ((two : ℂ) * κ * p2)) ∧
        -- k = 1 mod 4
        (k % four = one → b = a ^ two →
          lhs = (two : ℂ) * B + (-one : ℂ) ^ r * (q : ℂ) * ((q - one : ℕ) : ℂ) * ((two : ℂ) * κ * p1)
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) - (two : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
        (k % four = one → b ≠ a ^ two →
          lhs = (two : ℂ) * B + (-one : ℂ) ^ (r + one) * (q : ℂ) * ((two : ℂ) * κ * p1)
            + (two : ℂ) * ((k + two : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) - (two : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
        -- k = 2 mod 4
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
        -- k = 3 mod 4
        (k % four = two + one → b = 0 →
          lhs = (two : ℂ) * B + (two : ℂ) * (q : ℂ) * ((q - one : ℕ) : ℂ) * p1
            - (two : ℂ) * ((k + two : ℕ) : ℂ) * ((q - one : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p2)) ∧
        (k % four = two + one → b ≠ 0 →
          lhs = (two : ℂ) * B - (two : ℂ) * (q : ℂ) * p1
            + (two : ℂ) * ((k + two : ℕ) : ℂ) * (((two : ℂ) * (e : ℂ) + (two : ℂ) * (d : ℂ) * Complex.I) * p2))) ∧
      -- (11) q = 2
      (r = one →
        (k = one → (b = a ^ two ∧ L2 = 0) ∨ (b ≠ a ^ two ∧ L2 = one)) ∧
        (two ≤ k → L2 = 0))

end GapTwoSecondLevelMeas
