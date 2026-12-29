/-
SCRATCH DRAFT ONLY (2026-12-29, Muse 4, worker C).  Root numeral/let
plumbing + conjunct dispatch for the gap-two second level in
characteristic 2.  UNCOMPILED (no toolchain in this run; nothing
fetched was built/installed).  No placeholder proofs: every unproved
input is an explicit hypothesis of `root_of_inputs` below.

Assumed in scope above this draft in the eventual bundle file (this
file is therefore NOT standalone): the 10 theorems of
`../assembly/Assembly.lean`, namespace `GapTwoAssemblyScratch`,
names `assembly_k0_a0`, `assembly_k0_tr0`, `assembly_k0_tr1`,
`assembly_k1_beq`, `assembly_k1_bne`, `assembly_k2_ane`,
`assembly_k2_a0b0`, `assembly_k2_a0bne`, `assembly_k3_b0`,
`assembly_k3_bne`, with signatures exactly as drafted there
(section hypothesis order `hSigmaC`, `hcast_qm1`, `hcast_q2mq`,
then theorem hypotheses `hS`, `hL`; section variables are included
per-theorem only when mentioned, so no `@`-application is used --
every included implicit occurs in `hSigmaC`/`hS`/`hL`/the goal).

Explicit inputs (owners per ../interface/INTERFACE.md):
  `h0`  conjunct (0), Sigma_t identity in N, all q.  Muse 1.
  `hS`  10 S-evaluations in C, Assembly `hS` shapes verbatim.
        Muse 4 (S_eval port + identification
        `∑ t, Nℂ (a+t) (b+a*t+t^2) = (S : ℂ)`; classes 4/5 also
        need Muse 3's Tr 1 parity sign conversion to `(-1)^r`).
  `hL`  10 values of `(q : ℂ)^2 * (L : ℂ)`, Assembly `hL` shapes
        verbatim.  Muse 1 / #4448 (INTERFACE §3b delivers the
        divided form; multiplying through by `q^2` is still owed
        by the provider/caller; class 3 also needs Muse 3's T3
        to turn root `tr ≠ 0` into `Tr (b / a^2) = 1`).
  `h11` conjunct (11), q = 2 clause.  Muse 1.
Muse 3 trace package is NOT used by the dispatch itself; it enters
only inside the providers of `hS` classes 4/5 and `hL` class 3.

The hypothesis types spell the Meas.lean lets out (pins already
substituted: `one ↦ 1`, `two ↦ 2`, `four ↦ 4`), including
`Pr` with factors `(((1 : ℕ) : Polynomial ℂ) + …)`: that is what
`subst hone` produces from Meas.lean's `(one : Polynomial ℂ)`
(`Nat.cast one`), and it is deliberately NOT normalised to
`(1 + Polynomial.X)` here, so the let values match the root goal
syntactically after substitution.  Whoever identifies `Pr` with
the copied `basePoly r` (INTERFACE §3) owes that `Nat.cast_one`
rewrite on their side.  Class antecedents likewise match the root
verbatim, in particular `k % 4 = 2 + 1` (not `= 3`; defeq, and the
provider may restate with `3`).

Final bundle: replace the four hypotheses by the proved theorems
(or inline them) and rename `root_of_inputs` to the agreed root
name (INTERFACE §6 proposes `GapTwoSecondLevel.result`); the type
after `:` is Meas.lean's root type verbatim.
-/
import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

open Polynomial Finset GapTwoAssemblyScratch

namespace GapTwoSecondLevel

theorem root_of_inputs
    -- (0) Sigma_t identity, all q (Muse 1; INTERFACE §1).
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
    -- S-evaluations, r ≥ 2, Assembly `hS` shapes (Muse 4).
    (hS : ∀ {F : Type} [Field F] [Fintype F] [DecidableEq F] {k r : ℕ},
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
      let p2 : ℂ := Pr.coeff (k + 2)
      let C1 : ℕ := Nat.choose q (k + 1)
      let C2 : ℕ := Nat.choose q (k + 2)
      let H2 : ℕ := Nat.choose (q / 2) ((k + 2) / 2)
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
    -- L values × q^2, r ≥ 2, Assembly `hL` shapes (Muse 1 / #4448).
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
      let p2 : ℂ := Pr.coeff (k + 2)
      let C1 : ℕ := Nat.choose q (k + 1)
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
    -- (11) q = 2 clause (Muse 1; INTERFACE §4).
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
    -- Root type, verbatim from Meas.lean.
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
        (two ≤ k → L2 = 0)) := by
  -- Abstract numerals first, before anything depends on them:
  -- `subst` then cannot be blocked by later hypotheses.
  -- Fallback if `subst` fails: `rw [hone, htwo, hfour]` (rewriting
  -- under the ∀/let binders; motive may fail -- see FINDINGS.md).
  intro one two four hone htwo hfour
  subst hone
  subst htwo
  subst hfour
  intro F _ _ _ k r hk hq h2 h hh
  -- Now: hk : 1 ≤ k, hq : Fintype.card F = 2 ^ r,
  -- h2 : ((2 : ℕ) : F) = 0 (Nat.cast, from `(two : F)`),
  -- hh : h.degree = ((k + 2 : ℕ) : WithBot ℕ).
  -- Normalise the cast numeral in h2 to INTERFACE's `(2 : F) = 0`.
  -- (No simp on the goal yet: the goal is still a let tower and
  -- simp's default zeta reduction would expand all 21 lets.)
  simp only [Nat.cast_ofNat] at h2
  -- Introduce the 21 lets as let-bound local definitions, in
  -- definition (dependency) order.  They stay folded in the goal;
  -- hypotheses about them are accepted up to zeta-defeq.
  intro q a b agree L L2 Nm S Q e d κ Pr p1 p2 C1 C2 H2 B lhs tr
  have hq_eq : q = 2 ^ r := hq
  -- Conjunct (0), restated about the let-bound L, L2, S.
  have h0' : L2 + (k + 2) * L = S := h0 hk h2 h hh
  -- Cast to ℂ landing exactly as `((k + 2 : ℕ) : ℂ) * (L : ℂ)`
  -- (Assembly `hSigmaC`); no push_cast, which would expand the
  -- cast of `k + 2` to `(k : ℂ) + 2`.
  have hSigmaC : (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, h0']
  -- Cast interface (valid for every r, so proved before the split).
  have hq1 : 1 ≤ q := by
    rw [hq_eq]; positivity
  have hcast_qm1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub hq1, Nat.cast_one]
  have hq_le_sq : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  have hcast_q2mq : ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ) := by
    rw [Nat.cast_sub hq_le_sq, Nat.cast_pow]
  -- Unfold only `lhs` and `B` (Assembly goals have them unfolded).
  -- `lhs`'s value still contains `((2 : ℕ) : ℂ)` (Nat.cast two);
  -- the simp after the rewrites normalises every such cast numeral
  -- in the (now let-free) goal body to `(2 : ℂ)` / `(-1 : ℂ)`,
  -- matching Assembly.  `((k + 2 : ℕ) : ℂ)`, `((q - 1 : ℕ) : ℂ)`,
  -- `((q ^ 2 - q : ℕ) : ℂ)` are untouched (arguments not literals).
  have hlhs : lhs = ((2 : ℕ) : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ) := rfl
  have hB : B = (q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ) := rfl
  rw [hlhs, hB]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  -- Class-condition extraction / exhaustiveness.  The dispatch
  -- below needs no case split (each conjunct is an implication
  -- whose antecedents are fed verbatim to the matching `hS`/`hL`
  -- component); these record that the antecedents partition all
  -- centres, i.e. no centre falls between classes.  Deletable in
  -- the final bundle (~250 B) if `hS`/`hL` keep implication form.
  have _hkmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 2 + 1 := by
    omega
  have _ha : a = 0 ∨ a ≠ 0 := eq_or_ne a 0
  have _htr : tr = 0 ∨ tr ≠ 0 := eq_or_ne tr 0
  have _hb1 : b = a ^ 2 ∨ b ≠ a ^ 2 := eq_or_ne b (a ^ 2)
  have _hb0 : b = 0 ∨ b ≠ 0 := eq_or_ne b 0
  refine ⟨h0', ?_, ?_⟩
  · -- Conjuncts (1)-(10), r ≥ 2.
    intro hr
    obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10⟩ :=
      hS hk hr hq h2 h hh
    obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10⟩ :=
      hL hk hr hq h2 h hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hkmod ha
      exact assembly_k0_a0 hSigmaC hcast_qm1 (hS1 hkmod ha) (hL1 hkmod ha)
    · intro hkmod ha htr
      exact assembly_k0_tr0 hSigmaC (hS2 hkmod ha htr) (hL2 hkmod ha htr)
    · intro hkmod ha htr
      exact assembly_k0_tr1 hSigmaC (hS3 hkmod ha htr) (hL3 hkmod ha htr)
    · intro hkmod hb
      exact assembly_k1_beq hSigmaC hcast_qm1 (hS4 hkmod hb) (hL4 hkmod hb)
    · intro hkmod hb
      exact assembly_k1_bne hSigmaC (hS5 hkmod hb) (hL5 hkmod hb)
    · intro hkmod ha
      exact assembly_k2_ane hSigmaC (hS6 hkmod ha) (hL6 hkmod ha)
    · intro hkmod ha hb
      exact assembly_k2_a0b0 hSigmaC hcast_qm1 hcast_q2mq
        (hS7 hkmod ha hb) (hL7 hkmod ha hb)
    · intro hkmod ha hb
      exact assembly_k2_a0bne hSigmaC hcast_qm1
        (hS8 hkmod ha hb) (hL8 hkmod ha hb)
    · intro hkmod hb
      exact assembly_k3_b0 hSigmaC hcast_qm1 (hS9 hkmod hb) (hL9 hkmod hb)
    · intro hkmod hb
      exact assembly_k3_bne hSigmaC (hS10 hkmod hb) (hL10 hkmod hb)
  · -- Conjunct (11), q = 2 (r = 1).
    intro hr1
    have h11' : (k = 1 → (b = a ^ 2 ∧ L2 = 0) ∨ (b ≠ a ^ 2 ∧ L2 = 1)) ∧
        (2 ≤ k → L2 = 0) :=
      h11 hk hr1 hq h2 h hh
    exact h11'

end GapTwoSecondLevel
