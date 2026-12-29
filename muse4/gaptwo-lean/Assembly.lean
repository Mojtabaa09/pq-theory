/-
SCRATCH SKELETON ONLY (2026-12-29, Muse 4).  Root assembly for the
gap-two second level in characteristic 2: each of the 10 class
equations of `Meas.lean` (r >= 2, `lhs = 2 * B + correction` in ℂ)
derived by pure algebra from three inputs, which enter here as
explicit section hypotheses / theorem hypotheses (clearly marked
below; there are no placeholder proofs in this file):

  (i)   `hSigmaC`: the Sigma_t identity cast to ℂ,
        `L2 + (k+2) * L = S`.  Owner: Muse 1 (locator identity).
        In `Meas.lean` this is conjunct (0) in ℕ,
        `L2 + (k + two) * L = S`; the cast is the caller's job.
  (ii)  `hS`: the S-evaluation in ℂ, i.e. the conclusions of
        `spike/Spike.lean` §5 (`S_eval_k0/k1/k2/k3`, over ℚ) ported
        ℚ -> ℂ, with Δ_{k+1} written out per residue (see below).
        Owner: Muse 4.  Multiplied-through form, as in the spike:
        `q * S = C1`, `C1 ± Δ1`, `2 * q * S = 2 * C1 ± (q-1) * Δ1`
        resp. `2 * C1 ∓ Δ1` (k ≡ 1, sign = (-1)^r resp. (-1)^(r+1)),
        `q * S = C1 + (q-1) * p1` resp. `C1 - p1` (k ≡ 3).
  (iii) `hL`: the class value of `L = N_{k+2}(a, b)` (paper §1 at
        `m = k+2`), multiplied through by `q^2` so no division
        occurs here.  Owner: Muse 1 / the #4448 dependency.
        H2 = C(q/2, (k+2)/2) is the m-even half-binomial at m = k+2.

Plus two cast hypotheses, discharged by the caller from `1 <= q`
resp. `q <= q^2` (both from `q = 2^r`, `r >= 2`) via `Nat.cast_sub`:
  `hcast_qm1  : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1`
  `hcast_q2mq : ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ)`
They are needed because `Meas.lean` writes the corrections with the
ℕ casts `((q - one : ℕ) : ℂ)` / `((q ^ two - q : ℕ) : ℂ)`, while
(ii)/(iii) naturally deliver field subtraction `(q : ℂ) - 1` /
`(q : ℂ) ^ 2 - (q : ℂ)`.  Only the classes whose correction contains
such a cast include the corresponding hypothesis.

Conventions vs `Meas.lean`: the abstract numerals `one two four`
are already unfolded to the literals `1 2 4` (caller: rewrite with
the pinning hypotheses `one = 1`, `two = 2`, `four = 4`; this also
turns `(-one : ℂ) ^ r` into `(-1 : ℂ) ^ r`, `(-one : ℂ) ^ (r + one)`
into `(-1 : ℂ) ^ (r + 1)`, `q ^ two` into `q ^ 2`, and
`(k + two : ℕ)` into `(k + 2 : ℕ)`), and the lets `B` and `lhs` are
already unfolded:
  lhs = (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
  B   = (q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ)
The remaining lets are abstracted as section variables, to be
instantiated by the caller exactly as in `Meas.lean`:
  q = Fintype.card F,  C1 = Nat.choose q (k+1),
  C2 = Nat.choose q (k+2),  H2 = Nat.choose (q/2) ((k+2)/2),
  e = 2 ^ ((r-2)/2),  d = (r % 2) * e,  κ = Complex.I ^ (r % 2),
  p1 = Pr.coeff (k+1),  p2 = Pr.coeff (k+2)   (Pr as in Meas.lean),
  L, L2, S the three counts.  None of these definitions is used by
the algebra below; `k` itself occurs only inside the cast
`((k + 2 : ℕ) : ℂ)`, which is kept unexpanded (never rewritten to
`(k : ℂ) + 2`), matching `Meas.lean`.

Δ combinations (paper §1), Δ1 = Δ_{k+1} (in `hS`), Δ2 = Δ_{k+2}
(in `hL`), written out in every hypothesis/goal as in `Meas.lean`:
  k ≡ 0: Δ1 = ((2e + 2di)) * p1,   Δ2 = 2 * κ * p2
  k ≡ 1: Δ1 = 2 * κ * p1,          Δ2 = ((2e - 2di)) * p2
  k ≡ 2: Δ1 = ((2e - 2di)) * p1,   L uses raw p2   (m ≡ 0 mod 4)
  k ≡ 3: S uses raw p1 (m' ≡ 0),   Δ2 = ((2e + 2di)) * p2
where `2e ± 2di` abbreviates `(2 : ℂ) * (e : ℂ) ± (2 : ℂ) * (d : ℂ)
* Complex.I`.

Proof shape, uniform in all 10 classes: with `K := ((k+2 : ℕ) : ℂ)`,
  2 * q^2 * L2 = 2 * q * (q * S) - 2 * K * (q^2 * L)
                 (k ≡ 1:  q * (2 * q * S) - 2 * K * (q^2 * L))
modulo `hSigmaC`, so each goal is one `linear_combination`:
  (2 * q^2) * hSigmaC + (2 * q) * hS - (2 * K) * hL
    + (cast coefficient) * hcast_qm1 [+ (2 * K * p2) * hcast_q2mq]
with the multiplier of `hS` replaced by `q` for k ≡ 1, and the cast
coefficient equal to minus the coefficient of `((q - 1 : ℕ) : ℂ)` in
the `Meas.lean` correction.  All coefficients were verified
symbolically in `check_assembly.py` (check (B): the
`linear_combination` identity with `K`, `((q-1 : ℕ) : ℂ)`,
`((q^2-q : ℕ) : ℂ)`, `(-1)^r`, `(-1)^(r+1)` as independent atoms,
so no relation beyond the stated hypotheses is used; check (A):
`2 * q^2 * (S - (k+2) * L) - MeasRHS = 0` semantically).

NOT compiled (no toolchain in this run; nothing fetched was built).
The class condition in each theorem name/comment (e.g. `a = 0`,
`tr = 0`) is not a hypothesis here: it is exactly what the caller
uses to discharge `hS` and `hL` for that class.  Remaining gaps
(Tr 1 = parity sign conversion for k ≡ 1, `tr ≠ 0` vs `Tr = 1`,
abstract-numeral and let unfolding in the root, ℚ -> ℂ port of the
spike) are itemised in `FINDINGS.md` in this directory.
-/
import Mathlib.Tactic
import Mathlib.Data.Complex.Basic

namespace GapTwoAssemblyScratch

section Assembly

/- Section variables: the `Meas.lean` lets, abstracted (see header).
`r` occurs only in the k ≡ 1 signs `(-1 : ℂ) ^ r`, `(-1 : ℂ) ^ (r+1)`. -/
variable {k q r e d C1 C2 H2 L L2 S : ℕ} {κ p1 p2 : ℂ}

/- (i) Sigma_t identity cast to ℂ.  Owner: Muse 1.
Caller: cast conjunct (0) of `Meas.lean`, `L2 + (k + two) * L = S`
in ℕ, after unfolding `two = 2`. -/
variable (hSigmaC : (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ))

/- Cast interface: `Meas.lean` ℕ-cast vs field subtraction.
Caller: `Nat.cast_sub` with `1 <= q` (from `q = 2 ^ r`, `r >= 2`),
then `Nat.cast_one`. -/
variable (hcast_qm1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1)

/- Cast interface, class 7 only.  Caller: `Nat.cast_sub` with
`q <= q ^ 2`, then `Nat.cast_pow`. -/
variable (hcast_q2mq : ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ))

/-! ## k ≡ 0 mod 4: Δ1 = (2e + 2di) * p1, Δ2 = 2 * κ * p2 -/

/- Root conjunct (1): k ≡ 0, `a = 0`.
`hS`: spike `S_eval_k0`, first case, ported to ℂ.
`hL`: §1 at m = k+2 ≡ 2, α = a = 0: `L = (C2 - (q-1) * H2) / q^2`. -/
include hSigmaC hcast_qm1 in
theorem assembly_k0_a0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ))
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ) - ((q : ℂ) - 1) * (H2 : ℂ)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL
    - (2 * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hcast_qm1

/- Root conjunct (2): k ≡ 0, `a ≠ 0`, `tr = 0`.
`hS`: spike `S_eval_k0`, second case (`Tr (b / a^2) = 0`), ported.
`hL`: §1 at m = k+2 ≡ 2, α = a ≠ 0, `Tr (b / a^2) = 0`:
`L = (C2 + H2) / q^2 + Δ2 / (2 * q)`, multiplied by `q^2`. -/
include hSigmaC in
theorem assembly_k0_tr0
    (hS : (q : ℂ) * (S : ℂ)
      = (C1 : ℂ) + ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ) + (H2 : ℂ) + (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        + (2 : ℂ) * (q : ℂ)
            * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)
        - (q : ℂ) * ((k + 2 : ℕ) : ℂ) * ((2 : ℂ) * κ * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL

/- Root conjunct (3): k ≡ 0, `a ≠ 0`, `tr ≠ 0` (i.e. `Tr (b / a^2) = 1`;
the `≠ 0` -> `= 1` step for `hL` is a caller gap, see FINDINGS.md).
`hS`: spike `S_eval_k0`, third case (`Tr (b / a^2) ≠ 0`), ported.
`hL`: §1 at m = k+2 ≡ 2, α = a ≠ 0, `Tr (b / a^2) = 1`:
`L = (C2 + H2) / q^2 - Δ2 / (2 * q)`, multiplied by `q^2`. -/
include hSigmaC in
theorem assembly_k0_tr1
    (hS : (q : ℂ) * (S : ℂ)
      = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ) + (H2 : ℂ) - (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        - (2 : ℂ) * (q : ℂ)
            * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)
        + (q : ℂ) * ((k + 2 : ℕ) : ℂ) * ((2 : ℂ) * κ * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL

/-! ## k ≡ 1 mod 4: Δ1 = 2 * κ * p1, Δ2 = (2e - 2di) * p2.
The spike states `hS` split by `Tr 1 = 0 / 1` (r even / odd); here it
is already converted to the `(-1 : ℂ) ^ r` / `(-1 : ℂ) ^ (r + 1)`
form of `Meas.lean`.  That conversion is a caller gap (FINDINGS.md);
no sign relation is used below, the exponent form in `hS` is
identical to the one in the goal. -/

/- Root conjunct (4): k ≡ 1, `b = a ^ 2`.
`hS`: spike `S_eval_k1`, degenerate cases, after Tr 1 -> (-1)^r.
`hL`: §1 at m = k+2 ≡ 3, β = b = a^2 = α^2:
`L = (C2 + (q-1) * Δ2) / q^2`. -/
include hSigmaC hcast_qm1 in
theorem assembly_k1_beq
    (hS : 2 * (q : ℂ) * (S : ℂ)
      = 2 * (C1 : ℂ) + (-1 : ℂ) ^ r * ((q : ℂ) - 1) * ((2 : ℂ) * κ * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ) + ((q : ℂ) - 1)
          * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        + (-1 : ℂ) ^ r * (q : ℂ) * ((q - 1 : ℕ) : ℂ) * ((2 : ℂ) * κ * p1)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)
            * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (q : ℂ) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL
    - ((-1 : ℂ) ^ r * (q : ℂ) * ((2 : ℂ) * κ * p1)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
            * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2))
      * hcast_qm1

/- Root conjunct (5): k ≡ 1, `b ≠ a ^ 2`.
`hS`: spike `S_eval_k1`, nondegenerate cases, after Tr 1 -> (-1)^(r+1).
`hL`: §1 at m = k+2 ≡ 3, β = b ≠ a^2 = α^2: `L = (C2 - Δ2) / q^2`. -/
include hSigmaC in
theorem assembly_k1_bne
    (hS : 2 * (q : ℂ) * (S : ℂ)
      = 2 * (C1 : ℂ) + (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) * κ * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ)
        - (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        + (-1 : ℂ) ^ (r + 1) * (q : ℂ) * ((2 : ℂ) * κ * p1)
        + (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
            * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (q : ℂ) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL

/-! ## k ≡ 2 mod 4: Δ1 = (2e - 2di) * p1, L uses raw p2 (m ≡ 0) -/

/- Root conjunct (6): k ≡ 2, `a ≠ 0`.
`hS`: spike `S_eval_k2`, first case, ported to ℂ.
`hL`: §1 at m = k+2 ≡ 0, α = a ≠ 0: `L = (C2 - H2) / q^2`. -/
include hSigmaC in
theorem assembly_k2_ane
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ))
    (hL : (q : ℂ) ^ 2 * (L : ℂ) = (C2 : ℂ) - (H2 : ℂ)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL

/- Root conjunct (7): k ≡ 2, `a = 0`, `b = 0`.
`hS`: spike `S_eval_k2`, second case, ported to ℂ.
`hL`: §1 at m = k+2 ≡ 0, α = β = 0:
`L = (C2 + (q-1) * H2 + (q^2 - q) * p2) / q^2`.
The only class using `hcast_q2mq`. -/
include hSigmaC hcast_qm1 hcast_q2mq in
theorem assembly_k2_a0b0
    (hS : (q : ℂ) * (S : ℂ)
      = (C1 : ℂ) + ((q : ℂ) - 1)
          * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1))
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ)
        + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        + (2 : ℂ) * (q : ℂ) * ((q - 1 : ℕ) : ℂ)
            * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q ^ 2 - q : ℕ) : ℂ) * p2 := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL
    - ((2 : ℂ) * (q : ℂ)
          * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hcast_qm1
    + ((2 : ℂ) * ((k + 2 : ℕ) : ℂ) * p2) * hcast_q2mq

/- Root conjunct (8): k ≡ 2, `a = 0`, `b ≠ 0`.
`hS`: spike `S_eval_k2`, third case, ported to ℂ.
`hL`: §1 at m = k+2 ≡ 0, α = 0, β = b ≠ 0:
`L = (C2 + (q-1) * H2 - q * p2) / q^2`. -/
include hSigmaC hcast_qm1 in
theorem assembly_k2_a0bne
    (hS : (q : ℂ) * (S : ℂ)
      = (C1 : ℂ) - ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ) + ((q : ℂ) - 1) * (H2 : ℂ) - (q : ℂ) * p2) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        - (2 : ℂ) * (q : ℂ)
            * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1)
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ) * (H2 : ℂ)
        + (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (q : ℂ) * p2 := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL
    + ((2 : ℂ) * ((k + 2 : ℕ) : ℂ) * (H2 : ℂ)) * hcast_qm1

/-! ## k ≡ 3 mod 4: S uses raw p1 (m' ≡ 0), Δ2 = (2e + 2di) * p2 -/

/- Root conjunct (9): k ≡ 3, `b = 0`.
`hS`: spike `S_eval_k3`, first case (`P := p1`), ported to ℂ.
`hL`: §1 at m = k+2 ≡ 1, β = b = 0: `L = (C2 + (q-1) * Δ2) / q^2`. -/
include hSigmaC hcast_qm1 in
theorem assembly_k3_b0
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) + ((q : ℂ) - 1) * p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ) + ((q : ℂ) - 1)
          * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        + (2 : ℂ) * (q : ℂ) * ((q - 1 : ℕ) : ℂ) * p1
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)
            * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL
    - ((2 : ℂ) * (q : ℂ) * p1
        - (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
            * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2))
      * hcast_qm1

/- Root conjunct (10): k ≡ 3, `b ≠ 0`.
`hS`: spike `S_eval_k3`, second case (`P := p1`), ported to ℂ.
`hL`: §1 at m = k+2 ≡ 1, β = b ≠ 0: `L = (C2 - Δ2) / q^2`. -/
include hSigmaC in
theorem assembly_k3_bne
    (hS : (q : ℂ) * (S : ℂ) = (C1 : ℂ) - p1)
    (hL : (q : ℂ) ^ 2 * (L : ℂ)
      = (C2 : ℂ)
        - (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2)) :
    (2 : ℂ) * (q : ℂ) ^ 2 * (L2 : ℂ)
      = (2 : ℂ) * ((q : ℂ) * (C1 : ℂ) - ((k + 2 : ℕ) : ℂ) * (C2 : ℂ))
        - (2 : ℂ) * (q : ℂ) * p1
        + (2 : ℂ) * ((k + 2 : ℕ) : ℂ)
            * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2) := by
  linear_combination (2 * (q : ℂ) ^ 2) * hSigmaC + (2 * (q : ℂ)) * hS
    - (2 * ((k + 2 : ℕ) : ℂ)) * hL

end Assembly

end GapTwoAssemblyScratch
