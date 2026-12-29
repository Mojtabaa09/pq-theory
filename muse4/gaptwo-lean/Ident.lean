/-
SCRATCH DRAFT ONLY (2026-12-29, Muse 4, worker B).  N identification
layer for the gap-two second level in characteristic 2: the glue
between (a) `Meas.lean` lets `Nm / S / L / L2 / C1 / C2 / H2 / e / d /
κ / p1 / p2` (abstract numerals already unfolded to literals, `B`/`lhs`
already unfolded, as in `assembly/Assembly.lean`), (b) the ℂ port of
`spike/Spike.lean` §5 (`S_eval_k0/k1/k2/k3`, conclusions about
`∑ t, N (a+t) (b+a*t+t^2)`), and (c) Muse 1's packaged `Nc` class
values (`interface/INTERFACE.md` §3a at `m' = k+1`, §3b at `m = k+2`,
divided form) plus the `Nm = Nc` bridge (§1a).

NOT compiled (no toolchain in this run; nothing fetched was built,
installed, pushed, or signed).  No placeholder proofs: every input
owned by another Muse enters as an explicit hypothesis, marked with
its owner:

  * Muse 1 (locator identity / #4448 dependency / q = 2): the Σ_t
    identity in ℕ (here only cast to ℂ, `hSigmaC_of_nat`), the bridge
    `Nm α β = Nc (k+1) α β`, the divided class values §3a/§3b
    (including `m = 2`, i.e. `Δ₂ = q` at `k = 1`, and `m > q`
    vanishing -- both are inside those hypotheses, never reproved or
    special-cased here), `basePoly r = Pr`, top locator `L = Nc (k+2)
    a b` (already folded into the §3b shapes, which are about `L`).
  * Muse 3 (trace T1--T5 + t-counts): only two shapes are consumed
    here, `hTr_one : Tr 1 = ((r % 2 : ℕ) : F)` and the T3 shape
    `hTr_mem : ∀ z, Tr z = 0 ∨ Tr z = 1`.  No trace fact is proved.
  * Muse 4 (this layer + ℂ S-evaluation + assembly): everything
    below is cast/transport/parity-sign algebra only.

Conventions.  `N α β := ((Nm α β : ℕ) : ℂ)` is `Ncast Nm α β`.
Parameter abbreviations `C1C C2C H1C H2C` are the ℂ casts of the
`Meas.lean` ℕ lets (`C1 = Nat.choose q (k+1)` etc.; `H1` is the
`m' = k+1` half-binomial `Nat.choose (q/2) ((k+1)/2)`, used for odd
`k`, vs `H2` at `m = k+2`).  Δ combinations per residue, `Δ1 = Δ_{k+1}`
(S side), `Δ2 = Δ_{k+2}` (L side), exactly as written out in
`Assembly.lean`:
  k ≡ 0: Δ1 = (2e + 2di) * p1 = Dplus e d p1,  Δ2 = 2 * κ * p2
  k ≡ 1: Δ1 = 2 * κ * p1,                      Δ2 = (2e - 2di) * p2
  k ≡ 2: Δ1 = (2e - 2di) * p1,                 L raw p2   (m ≡ 0)
  k ≡ 3: S raw p1 =: P (m' ≡ 0),               Δ2 = (2e + 2di) * p2
where `2e ± 2di` is `(2 : ℂ) * (e : ℂ) ± (2 : ℂ) * (d : ℂ) *
Complex.I`.  Outputs that feed `Assembly.lean` are stated with the
explicit casts `((Nat.choose q (k+1) : ℕ) : ℂ)` etc. and the Δ
combinations written out, so they match its `hS`/`hL` hypotheses
syntactically once the caller instantiates its section variables
`C1 C2 H2 e d κ p1 p2 L S` with the `Meas.lean` lets; the proofs
below rely on `C1C`/`Dplus`/… unfolding definitionally to those
forms (first-compile check, see FINDINGS.md).  `((k + 2 : ℕ) : ℂ)` is
kept unexpanded throughout, never `(k : ℂ) + 2`.
-/
import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots

namespace GapTwoIdentScratch

/-- The ℂ-valued count consumed by the ℂ port of spike §5:
`N α β := ((Nm α β : ℕ) : ℂ)`, `Nm` the `Meas.lean` let
(`N_{k+1}`, coeff index `k - 1`). -/
def Ncast {F : Type*} (Nm : F → F → ℕ) (α β : F) : ℂ :=
  ((Nm α β : ℕ) : ℂ)

/-- `C1` of `Meas.lean`, cast to ℂ (spike/INTERFACE `C1 : ℂ`). -/
def C1C (q k : ℕ) : ℂ := ((Nat.choose q (k + 1) : ℕ) : ℂ)

/-- `C2` of `Meas.lean`, cast to ℂ. -/
def C2C (q k : ℕ) : ℂ := ((Nat.choose q (k + 2) : ℕ) : ℂ)

/-- Half-binomial at `m' = k + 1` (odd `k`: spike `H1`, INTERFACE
§3a).  Not a `Meas.lean` let; cf. `H2C`. -/
def H1C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 1) / 2) : ℕ) : ℂ)

/-- `H2` of `Meas.lean`, cast to ℂ (half-binomial at `m = k + 2`). -/
def H2C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)

/-- `Δ_m` for `m ≡ 1 (mod 4)`: `(2e + 2di) * p_m`. -/
def Dplus (e d : ℕ) (p : ℂ) : ℂ :=
  ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p

/-- `Δ_m` for `m ≡ 3 (mod 4)`: `(2e - 2di) * p_m`. -/
def Dminus (e d : ℕ) (p : ℂ) : ℂ :=
  ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p

/-- `Δ_m` for `m ≡ 2 (mod 4)`: `2 * κ * p_m`.  (`m ≡ 0`: raw `p_m`,
no abbreviation.) -/
def Dkappa (κ p : ℂ) : ℂ := (2 : ℂ) * κ * p

/-- `Q` let of `Meas.lean`, pins substituted. -/
def Qof (r : ℕ) : ℕ := 2 ^ (r - 2)

/-- `e` let of `Meas.lean`, pins substituted. -/
def eof (r : ℕ) : ℕ := 2 ^ ((r - 2) / 2)

/-- `d` let of `Meas.lean`, pins substituted.  (Copied code may use
`if Even r then 0 else e`; identifying the two is Muse 1's
`basePoly` packaging, INTERFACE §3.) -/
def dof (r : ℕ) : ℕ := (r % 2) * eof r

/-- `κ` let of `Meas.lean`, pins substituted. -/
def κof (r : ℕ) : ℂ := Complex.I ^ (r % 2)

/-- `Pr` let of `Meas.lean`, pins substituted (`(one : Polynomial ℂ)`
becomes `1`).  Muse 1 delivers `basePoly r = PrOf r` (INTERFACE §3);
`p1 = (PrOf r).coeff (k+1)`, `p2 = (PrOf r).coeff (k+2)` are then
the caller's instantiations of the section variables below. -/
def PrOf (r : ℕ) : Polynomial ℂ :=
  (1 + Polynomial.X) ^ (Qof r + eof r) *
  (1 - Polynomial.C Complex.I * Polynomial.X) ^ (Qof r + dof r) *
  (1 - Polynomial.X) ^ (Qof r - eof r) *
  (1 + Polynomial.C Complex.I * Polynomial.X) ^ (Qof r - dof r)

section Ident

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {k q r e d L L2 S : ℕ} {κ p1 p2 : ℂ} {a b : F}
variable {Nm : F → F → ℕ} {Nc : ℕ → F → F → ℕ} {Tr : F → F}

/-! ## Cast layer: Σ_t sum, `hSigmaC`, `hcast_*` (Muse 4) -/

/-- `∑ t, N (a+t) (b+a*t+t^2) = ((∑ t, Nm … : ℕ) : ℂ)`, by
cast-of-sum.  Association `b + a * t + t ^ 2` exactly as in
`Meas.lean` (pins substituted) and spike §5. -/
theorem sum_Ncast_eq_cast_sum :
    (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
      = ((∑ t : F, Nm (a + t) (b + a * t + t ^ 2) : ℕ) : ℂ) := by
  rw [Nat.cast_sum]
  rfl

/-- Same, landing on the `Meas.lean` let `S` (caller supplies
`hSdef : S = ∑ t, Nm (a+t) (b+a*t+t^2)`, i.e. the let definition
after pin substitution).  This is the rewrite that turns spike §5
conclusions into `Assembly.lean` `hS` shapes. -/
theorem sum_Ncast_eq_S
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)) :
    (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2)) = (S : ℂ) := by
  rw [sum_Ncast_eq_cast_sum, ← hSdef]

/-- `hSigmaC` for `Assembly.lean`, cast from Muse 1's Σ_t identity
in ℕ (INTERFACE §1, root conjunct (0)).  The cast of `(k+2) * L`
lands as `((k + 2 : ℕ) : ℂ) * (L : ℂ)`, not `((k : ℂ) + 2) * (L :
ℂ)`: the proof rewrites with `Nat.cast_add`/`Nat.cast_mul` only at
the outer sum/product and never `push_cast`s the `k + 2` cast. -/
theorem hSigmaC_of_nat (h : L2 + (k + 2) * L = S) :
    (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ) := by
  rw [← h, Nat.cast_add, Nat.cast_mul]

/-- `hcast_qm1` for `Assembly.lean` (classes 1, 4, 7, 8, 9), from
`Nat.cast_sub`.  Caller: `1 ≤ q` from `q = 2 ^ r`, `r ≥ 2`
(`cast_facts_of_q_eq_two_pow` below). -/
theorem hcast_qm1_of (hq1 : 1 ≤ q) :
    ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
  rw [Nat.cast_sub hq1, Nat.cast_one]

/-- `hcast_q2mq` for `Assembly.lean` (class 7 only), from
`Nat.cast_sub` with `q ≤ q ^ 2`. -/
theorem hcast_q2mq_of (hq1 : 1 ≤ q) :
    ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ) := by
  have hle : q ≤ q ^ 2 := by
    calc q = q * 1 := (mul_one q).symm
    _ ≤ q * q := Nat.mul_le_mul_left q hq1
    _ = q ^ 2 := (pow_two q).symm
  rw [Nat.cast_sub hle, Nat.cast_pow]

/-- Elementary cast facts from `q = 2 ^ r`, `r ≥ 2`, in one bundle:
`1 ≤ q`, `(q : ℂ) ≠ 0` (spike §5 `hq`, ℂ port), both `hcast_*`,
and the `S_eval_k1` half facts `((q / 2 : ℕ) : ℂ) = (q : ℂ) / 2`,
`1 ≤ q / 2` (spike `hhalf`/`hhalf1`, ℂ port).  Caller instantiates
`q := Fintype.card F` with `hq : Fintype.card F = 2 ^ r`. -/
theorem cast_facts_of_q_eq_two_pow (hr : 2 ≤ r) (hq : q = 2 ^ r) :
    1 ≤ q ∧ (q : ℂ) ≠ 0
      ∧ ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1
      ∧ ((q ^ 2 - q : ℕ) : ℂ) = (q : ℂ) ^ 2 - (q : ℂ)
      ∧ ((q / 2 : ℕ) : ℂ) = (q : ℂ) / 2
      ∧ 1 ≤ q / 2 := by
  have hqpos : 0 < q := by
    rw [hq]; positivity
  have hqhalf : q = 2 * 2 ^ (r - 1) := by
    rw [hq]
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [pow_succ]
    ring
  have hdiv : q / 2 = 2 ^ (r - 1) := by
    omega
  refine ⟨hqpos, ?_, hcast_qm1_of hqpos, hcast_q2mq_of hqpos, ?_, ?_⟩
  · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hqpos)
  · rw [hdiv, hqhalf]
    push_cast
    ring
  · rw [hdiv]; positivity

/-! ## `Nm = Nc` bridge, applied (bridge itself: Muse 1, §1a) -/

/-- Pointwise transport across Muse 1's bridge
`hNmNc : ∀ α β, Nm α β = Nc (k+1) α β` (INTERFACE §1a at
`m = k + 1`, coeff index `k - 1`; the general-`m` bridge plus the
`(k+1) - 2 = k - 1` rewrite under `1 ≤ k` is Muse 1's corollary).
`Ncast Nm` is then definitionally the `Nℂ` of INTERFACE §3. -/
theorem Ncast_eq_NcCast
    (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β) (α β : F) :
    Ncast Nm α β = ((Nc (k + 1) α β : ℕ) : ℂ) := by
  rw [hNmNc α β]
  rfl

/-- Generic form of the transport: any pointwise `Nc`-cast value
formula (INTERFACE §3a, any residue/class) restates verbatim for
`Ncast Nm`.  The per-residue theorems below are this lemma with the
§3a shapes spelled out; in the compressed bundle they can collapse
back to applications of this lemma (see FINDINGS.md, size). -/
theorem Ncast_eq_of_NcCast_eq
    (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
    {V : F → F → ℂ}
    (hV : ∀ α β : F, ((Nc (k + 1) α β : ℕ) : ℂ) = V α β)
    (α β : F) :
    Ncast Nm α β = V α β := by
  rw [Ncast_eq_NcCast hNmNc α β]
  exact hV α β

/-- `basePoly` identification, applied (Muse 1 delivers
`hbase : basePoly = PrOf r`, INTERFACE §3): coefficients at
`k + 1`/`k + 2` are `p1`/`p2` under the caller's instantiations.
Stated for `k + 1`; `k + 2` is identical. -/
theorem basePoly_coeff_eq {basePoly : Polynomial ℂ}
    (hbase : basePoly = PrOf r) :
    basePoly.coeff (k + 1) = (PrOf r).coeff (k + 1) := by
  rw [hbase]

/-- The `m = 2` value `Δ₂ = q` (INTERFACE §3a, `k = 1` in the
`k ≡ 1` shapes below: `Δ1 = 2 * κ * p1` must equal `(q : ℂ)`).
This is Muse 1's packaging obligation (certify copied `exact0`
covers `m = 2`, or add the direct pair count); the identification
layer only records the shape and never uses it -- the `k ≡ 1`
`hN*` hypotheses below are consumed unconditionally in `k`. -/
theorem delta1_k1_eq_q_shape (h : (2 : ℂ) * κ * p1 = (q : ℂ)) :
    Dkappa κ p1 = (q : ℂ) :=
  h

/-! ## Parameter instantiations per residue (rfl layer)

These pin the abbreviations to the `Meas.lean` lets / `Assembly.lean`
written-out forms.  All are `rfl` by construction; they exist so the
caller can `rw`/`show` instead of relying on defeq silently. -/

theorem C1C_eq : C1C q k = ((Nat.choose q (k + 1) : ℕ) : ℂ) := rfl
theorem C2C_eq : C2C q k = ((Nat.choose q (k + 2) : ℕ) : ℂ) := rfl
theorem H1C_eq :
    H1C q k = ((Nat.choose (q / 2) ((k + 1) / 2) : ℕ) : ℂ) := rfl
theorem H2C_eq :
    H2C q k = ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ) := rfl

/-- Δ1/Δ2 at `k ≡ 0`: `Dplus e d p1`, `Dkappa κ p2`. -/
theorem delta_k0 :
    Dplus e d p1
        = ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p1
      ∧ Dkappa κ p2 = (2 : ℂ) * κ * p2 :=
  ⟨rfl, rfl⟩

/-- Δ1/Δ2 at `k ≡ 1`: `Dkappa κ p1`, `Dminus e d p2`. -/
theorem delta_k1 :
    Dkappa κ p1 = (2 : ℂ) * κ * p1
      ∧ Dminus e d p2
        = ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p2 :=
  ⟨rfl, rfl⟩

/-- Δ1 at `k ≡ 2`: `Dminus e d p1`; L side raw `p2` (no Δ). -/
theorem delta_k2 :
    Dminus e d p1
      = ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p1 :=
  rfl

/-- Δ2 at `k ≡ 3`: `Dplus e d p2`; S side raw `P := p1` (no Δ). -/
theorem delta_k3 :
    Dplus e d p2
      = ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p2 :=
  rfl

/-! ## Spike `hN*` hypothesis shapes at `m' = k + 1` (ℂ port)

Inputs: Muse 1's INTERFACE §3a divided values for
`((Nc (k+1) α β : ℕ) : ℂ)`, unconditional in `k` (incl. `k = 1`,
`k + 1 > q`; §3a vanishing/`m = 2` supplements are Muse 1's).
Outputs: the same shapes for `Ncast Nm`, i.e. spike §5 hypotheses
with `ℚ → ℂ`, `N := Ncast Nm`, `(Fintype.card F : ℂ)` written
`(q : ℂ)` (caller: `q := Fintype.card F`), `C1 := C1C q k`,
`H1 := H1C q k`, `Δ := Δ1` per residue, `P := p1` at `k ≡ 3`.
Residue of `k` is not a hypothesis: it is what the caller uses to
obtain the inputs (cf. `Assembly.lean` class conditions). -/

/-- `k ≡ 0` (`m' ≡ 1`, `Δ1 = Dplus e d p1`): spike `S_eval_k0`
`hN1`/`hN0`. -/
theorem ident_hN_k0
    (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
    (hN1 : ∀ α : F, ((Nc (k + 1) α 0 : ℕ) : ℂ)
      = (C1C q k + ((q : ℂ) - 1) * Dplus e d p1) / (q : ℂ) ^ 2)
    (hN0 : ∀ α β : F, β ≠ 0 → ((Nc (k + 1) α β : ℕ) : ℂ)
      = (C1C q k - Dplus e d p1) / (q : ℂ) ^ 2) :
    (∀ α : F, Ncast Nm α 0
      = (C1C q k + ((q : ℂ) - 1) * Dplus e d p1) / (q : ℂ) ^ 2)
    ∧ (∀ α β : F, β ≠ 0 → Ncast Nm α β
      = (C1C q k - Dplus e d p1) / (q : ℂ) ^ 2) :=
  ⟨fun α => by rw [Ncast_eq_NcCast hNmNc]; exact hN1 α,
   fun α β hβ => by rw [Ncast_eq_NcCast hNmNc]; exact hN0 α β hβ⟩

/-- `k ≡ 2` (`m' ≡ 3`, `Δ1 = Dminus e d p1`): spike `S_eval_k2`
`hN1`/`hN0` (class `β = α ^ 2`). -/
theorem ident_hN_k2
    (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
    (hN1 : ∀ α : F, ((Nc (k + 1) α (α ^ 2) : ℕ) : ℂ)
      = (C1C q k + ((q : ℂ) - 1) * Dminus e d p1) / (q : ℂ) ^ 2)
    (hN0 : ∀ α β : F, β ≠ α ^ 2 → ((Nc (k + 1) α β : ℕ) : ℂ)
      = (C1C q k - Dminus e d p1) / (q : ℂ) ^ 2) :
    (∀ α : F, Ncast Nm α (α ^ 2)
      = (C1C q k + ((q : ℂ) - 1) * Dminus e d p1) / (q : ℂ) ^ 2)
    ∧ (∀ α β : F, β ≠ α ^ 2 → Ncast Nm α β
      = (C1C q k - Dminus e d p1) / (q : ℂ) ^ 2) :=
  ⟨fun α => by rw [Ncast_eq_NcCast hNmNc]; exact hN1 α,
   fun α β hβ => by rw [Ncast_eq_NcCast hNmNc]; exact hN0 α β hβ⟩

/-- `k ≡ 3` (`m' ≡ 0`, raw `P := p1`, `H1 := H1C q k`): spike
`S_eval_k3` `hNW`/`hN00`/`hN0β`. -/
theorem ident_hN_k3
    (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
    (hNW : ∀ α β : F, α ≠ 0 → ((Nc (k + 1) α β : ℕ) : ℂ)
      = (C1C q k - H1C q k) / (q : ℂ) ^ 2)
    (hN00 : ((Nc (k + 1) 0 0 : ℕ) : ℂ)
      = (C1C q k + ((q : ℂ) - 1) * H1C q k
          + ((q : ℂ) ^ 2 - (q : ℂ)) * p1) / (q : ℂ) ^ 2)
    (hN0β : ∀ β : F, β ≠ 0 → ((Nc (k + 1) 0 β : ℕ) : ℂ)
      = (C1C q k + ((q : ℂ) - 1) * H1C q k - (q : ℂ) * p1)
        / (q : ℂ) ^ 2) :
    (∀ α β : F, α ≠ 0 → Ncast Nm α β
      = (C1C q k - H1C q k) / (q : ℂ) ^ 2)
    ∧ Ncast Nm 0 0
      = (C1C q k + ((q : ℂ) - 1) * H1C q k
          + ((q : ℂ) ^ 2 - (q : ℂ)) * p1) / (q : ℂ) ^ 2
    ∧ (∀ β : F, β ≠ 0 → Ncast Nm 0 β
      = (C1C q k + ((q : ℂ) - 1) * H1C q k - (q : ℂ) * p1)
        / (q : ℂ) ^ 2) :=
  ⟨fun α β hα => by rw [Ncast_eq_NcCast hNmNc]; exact hNW α β hα,
   by rw [Ncast_eq_NcCast hNmNc]; exact hN00,
   fun β hβ => by rw [Ncast_eq_NcCast hNmNc]; exact hN0β β hβ⟩

/-- `k ≡ 1` (`m' ≡ 2`, `Δ1 = Dkappa κ p1`, `H1 := H1C q k`): spike
`S_eval_k1` `hNα0`/`hNplus`/`hNminus`.  Class split by
`Tr (β / α ^ 2) = 0` vs `= 1` (Muse 3's `Tr`, INTERFACE §5);
converting copied AS-image classes to this split is Muse 1's
packaging (via T5+T3), not done here.  Holds at `k = 1` only
because Muse 1's inputs do (`Δ₂ = q`, see
`delta1_k1_eq_q_shape`). -/
theorem ident_hN_k1
    (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
    (hNα0 : ∀ β : F, ((Nc (k + 1) 0 β : ℕ) : ℂ)
      = (C1C q k - ((q : ℂ) - 1) * H1C q k) / (q : ℂ) ^ 2)
    (hNplus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 →
      ((Nc (k + 1) α β : ℕ) : ℂ)
        = (C1C q k + H1C q k) / (q : ℂ) ^ 2
          + Dkappa κ p1 / (2 * (q : ℂ)))
    (hNminus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 →
      ((Nc (k + 1) α β : ℕ) : ℂ)
        = (C1C q k + H1C q k) / (q : ℂ) ^ 2
          - Dkappa κ p1 / (2 * (q : ℂ))) :
    (∀ β : F, Ncast Nm 0 β
      = (C1C q k - ((q : ℂ) - 1) * H1C q k) / (q : ℂ) ^ 2)
    ∧ (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 → Ncast Nm α β
        = (C1C q k + H1C q k) / (q : ℂ) ^ 2
          + Dkappa κ p1 / (2 * (q : ℂ)))
    ∧ (∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 → Ncast Nm α β
        = (C1C q k + H1C q k) / (q : ℂ) ^ 2
          - Dkappa κ p1 / (2 * (q : ℂ))) :=
  ⟨fun β => by rw [Ncast_eq_NcCast hNmNc]; exact hNα0 β,
   fun α β hα htr => by
     rw [Ncast_eq_NcCast hNmNc]; exact hNplus α β hα htr,
   fun α β hα htr => by
     rw [Ncast_eq_NcCast hNmNc]; exact hNminus α β hα htr⟩

/-! ## Trace conversions (Muse 3 shapes only; no trace proof) -/

/-- `(-1 : ℂ) ^ r` from `r % 2`, avoiding Even/Odd neg-one-pow
lemma names: write `r = 2 * (r / 2) + r % 2` and use
`pow_add`/`pow_mul`. -/
theorem neg_one_pow_of_mod_two (hr : r % 2 = 0 ∨ r % 2 = 1) :
    (-1 : ℂ) ^ r = if r % 2 = 0 then 1 else -1 := by
  have hr_eq : r = 2 * (r / 2) + r % 2 := by omega
  rcases hr with h | h
  · rw [if_pos h]
    conv_lhs => rw [hr_eq, h]
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, pow_zero, mul_one]
  · rw [if_neg (by omega : ¬ r % 2 = 0)]
    conv_lhs => rw [hr_eq, h]
    rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, pow_one, one_mul]

/-- `Tr 1` parity package, from Muse 3's `hTr_one` shape only
(INTERFACE §5): either `Tr 1 = 0`, `(-1)^r = 1`, `(-1)^(r+1) = -1`
(`r` even) or `Tr 1 = 1`, `(-1)^r = -1`, `(-1)^(r+1) = 1`
(`r` odd).  This is assembly FINDINGS gap 1; the identification
`Tr 1 = r mod 2` itself is Muse 3's. -/
theorem tr_one_parity (hTr_one : Tr 1 = ((r % 2 : ℕ) : F)) :
    (Tr 1 = 0 ∧ (-1 : ℂ) ^ r = 1 ∧ (-1 : ℂ) ^ (r + 1) = -1)
    ∨ (Tr 1 = 1 ∧ (-1 : ℂ) ^ r = -1 ∧ (-1 : ℂ) ^ (r + 1) = 1) := by
  have hmod : r % 2 = 0 ∨ r % 2 = 1 := by omega
  have hsign := neg_one_pow_of_mod_two hmod
  have hsucc : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by
    rw [pow_succ]; ring
  rcases hmod with h | h
  · have hs : (-1 : ℂ) ^ r = 1 := by rwa [if_pos h] at hsign
    refine Or.inl ⟨?_, hs, ?_⟩
    · rw [hTr_one, h]; exact Nat.cast_zero
    · rw [hsucc, hs]; norm_num
  · have hs : (-1 : ℂ) ^ r = -1 := by
      rwa [if_neg (by omega : ¬ r % 2 = 0)] at hsign
    refine Or.inr ⟨?_, hs, ?_⟩
    · rw [hTr_one, h]; exact Nat.cast_one
    · rw [hsucc, hs]; norm_num

/-- `tr ≠ 0 → tr = 1`, from Muse 3's T3 shape only (INTERFACE §5
`hTr_mem`).  Generic in the argument; root class 3 is
`w = b / a ^ 2` with `tr` the `Meas.lean` Frobenius-sum let --
caller supplies `htr_eq : tr = Tr (b / a ^ 2)` (definitional if
Muse 3 uses the §5 definition of `Tr`; otherwise Muse 3's
identification lemma).  Spike `S_eval_k0` already takes
`Tr (b / a ^ 2) ≠ 0`, so only the `hL` side needs this. -/
theorem tr_eq_one_of_ne_zero
    (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)
    {w : F} (hw : Tr w ≠ 0) :
    Tr w = 1 := by
  rcases hTr_mem w with h | h
  · exact absurd h hw
  · exact h

/-- Root-shaped form: `Meas.lean` `tr ≠ 0` (class 3) to
`Tr (b / a ^ 2) = 1` (INTERFACE §3b, `k ≡ 0` minus branch). -/
theorem tr_root_ne_zero_to_eq_one
    (hTr_mem : ∀ z : F, Tr z = 0 ∨ Tr z = 1)
    {tr : F} (htr_eq : tr = Tr (b / a ^ 2)) (htr : tr ≠ 0) :
    Tr (b / a ^ 2) = 1 :=
  tr_eq_one_of_ne_zero hTr_mem (by rwa [← htr_eq])

/-! ## Assembly `hS` shapes from spike §5 conclusions (ℂ port)

Inputs: spike `S_eval_*` conclusions ported to ℂ, i.e. about
`∑ t, Ncast Nm (a+t) (b+a*t+t^2)` with `C1 := C1C q k`,
`Δ := Δ1` per residue, `P := p1` at `k ≡ 3` (Muse 4's port;
t-counts/trace inputs to those theorems are Muse 3's shapes,
INTERFACE §5).  Outputs: `Assembly.lean` `hS` hypotheses verbatim
(`(S : ℂ)`, explicit choose cast, Δ written out), via
`sum_Ncast_eq_S`.  Class antecedents are kept; `Assembly.lean`
itself takes `hS` unconditionally per class. -/

/-- `k ≡ 0`: classes 1--3 `hS`.  Third case keeps spike's
`Tr (b / a ^ 2) ≠ 0` antecedent (root `tr ≠ 0` after
`htr_eq`); no T3 conversion needed on the S side. -/
theorem ident_hS_k0
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2))
    (hspike :
      (a = 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k) ∧
      (a ≠ 0 → Tr (b / a ^ 2) = 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k + Dplus e d p1) ∧
      (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k - Dplus e d p1)) :
    (a = 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ)) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ)
          + ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I)
            * p1) ∧
    (a ≠ 0 → Tr (b / a ^ 2) ≠ 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ)
          - ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I)
            * p1) := by
  simp only [C1C, Dplus] at hspike
  rw [← sum_Ncast_eq_S hSdef]
  exact hspike

/-- `k ≡ 2`: classes 6--8 `hS`. -/
theorem ident_hS_k2
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2))
    (hspike :
      (a ≠ 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k) ∧
      (a = 0 → b = 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k + ((q : ℂ) - 1) * Dminus e d p1) ∧
      (a = 0 → b ≠ 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k - Dminus e d p1)) :
    (a ≠ 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ)) ∧
    (a = 0 → b = 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ) + ((q : ℂ) - 1)
          * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I)
            * p1)) ∧
    (a = 0 → b ≠ 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ)
          - ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I)
            * p1) := by
  simp only [C1C, Dminus] at hspike
  rw [← sum_Ncast_eq_S hSdef]
  exact hspike

/-- `k ≡ 3`: classes 9--10 `hS` (raw `P := p1`). -/
theorem ident_hS_k3
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2))
    (hspike :
      (b = 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k + ((q : ℂ) - 1) * p1) ∧
      (b ≠ 0 → (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = C1C q k - p1)) :
    (b = 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ)
          + ((q : ℂ) - 1) * p1) ∧
    (b ≠ 0 → (q : ℂ) * (S : ℂ)
        = ((Nat.choose q (k + 1) : ℕ) : ℂ) - p1) := by
  simp only [C1C] at hspike
  rw [← sum_Ncast_eq_S hSdef]
  exact hspike

/-- `k ≡ 1`: classes 4--5 `hS`.  Spike `S_eval_k1` splits by
`Tr 1 = 0 / 1`; `Assembly.lean` (and `Meas.lean`) write the sign
as `(-1 : ℂ) ^ r` (degenerate, `b = a ^ 2`) resp.
`(-1 : ℂ) ^ (r + 1)` (nondegenerate).  Conversion is
`tr_one_parity` (Muse 3 `hTr_one` shape only):
`b = a²`, `r` even: `2qS = 2C1 + (q-1)Δ1`, `(-1)^r = 1`;
`r` odd: `2C1 - (q-1)Δ1`, `(-1)^r = -1`;
`b ≠ a²`, `r` even: `2C1 - Δ1`, `(-1)^(r+1) = -1`;
`r` odd: `2C1 + Δ1`, `(-1)^(r+1) = 1`. -/
theorem ident_hS_k1
    (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2))
    (hTr_one : Tr 1 = ((r % 2 : ℕ) : F))
    (hspike :
      (b = a ^ 2 → Tr 1 = 0 → 2 * (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = 2 * C1C q k + ((q : ℂ) - 1) * Dkappa κ p1) ∧
      (b = a ^ 2 → Tr 1 = 1 → 2 * (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = 2 * C1C q k - ((q : ℂ) - 1) * Dkappa κ p1) ∧
      (b ≠ a ^ 2 → Tr 1 = 0 → 2 * (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = 2 * C1C q k - Dkappa κ p1) ∧
      (b ≠ a ^ 2 → Tr 1 = 1 → 2 * (q : ℂ)
          * (∑ t : F, Ncast Nm (a + t) (b + a * t + t ^ 2))
          = 2 * C1C q k + Dkappa κ p1)) :
    (b = a ^ 2 → 2 * (q : ℂ) * (S : ℂ)
        = 2 * ((Nat.choose q (k + 1) : ℕ) : ℂ)
          + (-1 : ℂ) ^ r * ((q : ℂ) - 1) * ((2 : ℂ) * κ * p1)) ∧
    (b ≠ a ^ 2 → 2 * (q : ℂ) * (S : ℂ)
        = 2 * ((Nat.choose q (k + 1) : ℕ) : ℂ)
          + (-1 : ℂ) ^ (r + 1) * ((2 : ℂ) * κ * p1)) := by
  simp only [C1C, Dkappa] at hspike
  rw [← sum_Ncast_eq_S hSdef]
  obtain ⟨h1, h2, h3, h4⟩ := hspike
  rcases tr_one_parity hTr_one with ⟨hTr1, hr, hr1⟩ | ⟨hTr1, hr, hr1⟩
  · refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hr]; simpa using h1 hb hTr1
    · rw [hr1]; simpa using h3 hb hTr1
  · refine ⟨fun hb => ?_, fun hb => ?_⟩
    · rw [hr]; simpa using h2 hb hTr1
    · rw [hr1]; simpa using h4 hb hTr1

/-! ## Assembly `hL` shapes from INTERFACE §3b divided values

Inputs: Muse 1's §3b values at `m = k + 2`, `(α, β) = (a, b)`
(top locator `L = Nc (k+2) a b` already applied by Muse 1),
divided form, `C2 := C2C q k`, `H2 := H2C q k`, `Δ2` per residue,
raw `p2` at `k ≡ 2`.  Outputs: `Assembly.lean` `hL` hypotheses
verbatim, multiplied through by `q ^ 2` (classes 2/3:
`q ^ 2 * ((C2 + H2) / q ^ 2 ± Δ2 / (2 * q))`
`= C2 + H2 ± q * Δ2 / 2`), using `hqC : (q : ℂ) ≠ 0` only.
Unconditional in `k` incl. `k + 2 > q` because the inputs are. -/

/-- `k ≡ 0` (`m ≡ 2`, `Δ2 = Dkappa κ p2`): classes 1--3 `hL`.
Minus branch antecedent is `Tr (b / a ^ 2) = 1`; root `tr ≠ 0`
reaches it via `tr_root_ne_zero_to_eq_one` (Muse 3 T3 shape). -/
theorem ident_hL_k0 (hqC : (q : ℂ) ≠ 0)
    (hdiv :
      (a = 0 → (L : ℂ)
          = (C2C q k - ((q : ℂ) - 1) * H2C q k) / (q : ℂ) ^ 2) ∧
      (a ≠ 0 → Tr (b / a ^ 2) = 0 → (L : ℂ)
          = (C2C q k + H2C q k) / (q : ℂ) ^ 2
            + Dkappa κ p2 / (2 * (q : ℂ))) ∧
      (a ≠ 0 → Tr (b / a ^ 2) = 1 → (L : ℂ)
          = (C2C q k + H2C q k) / (q : ℂ) ^ 2
            - Dkappa κ p2 / (2 * (q : ℂ)))) :
    (a = 0 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ) - ((q : ℂ) - 1)
          * ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 0 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ)
          + ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)
          + (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) ∧
    (a ≠ 0 → Tr (b / a ^ 2) = 1 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ)
          + ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)
          - (q : ℂ) * ((2 : ℂ) * κ * p2) / 2) := by
  simp only [C2C, H2C, Dkappa] at hdiv
  obtain ⟨h1, h2, h3⟩ := hdiv
  refine ⟨fun ha => ?_, fun ha htr => ?_, fun ha htr => ?_⟩
  · rw [h1 ha]; field_simp; ring
  · rw [h2 ha htr]; field_simp; ring
  · rw [h3 ha htr]; field_simp; ring

/-- `k ≡ 1` (`m ≡ 3`, `Δ2 = Dminus e d p2`): classes 4--5 `hL`. -/
theorem ident_hL_k1 (hqC : (q : ℂ) ≠ 0)
    (hdiv :
      (b = a ^ 2 → (L : ℂ)
          = (C2C q k + ((q : ℂ) - 1) * Dminus e d p2)
            / (q : ℂ) ^ 2) ∧
      (b ≠ a ^ 2 → (L : ℂ)
          = (C2C q k - Dminus e d p2) / (q : ℂ) ^ 2)) :
    (b = a ^ 2 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ) + ((q : ℂ) - 1)
          * (((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I)
            * p2)) ∧
    (b ≠ a ^ 2 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ)
          - ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I)
            * p2) := by
  simp only [C2C, Dminus] at hdiv
  obtain ⟨h1, h2⟩ := hdiv
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [h1 hb]; field_simp; ring
  · rw [h2 hb]; field_simp; ring

/-- `k ≡ 2` (`m ≡ 0`, raw `p2`): classes 6--8 `hL`.  Class 7
output keeps field subtraction `(q : ℂ) ^ 2 - (q : ℂ)`; the
`Meas.lean` ℕ cast `((q ^ 2 - q : ℕ) : ℂ)` in the goal is
absorbed by `Assembly.lean` via `hcast_q2mq_of` above. -/
theorem ident_hL_k2 (hqC : (q : ℂ) ≠ 0)
    (hdiv :
      (a ≠ 0 → (L : ℂ) = (C2C q k - H2C q k) / (q : ℂ) ^ 2) ∧
      (a = 0 → b = 0 → (L : ℂ)
          = (C2C q k + ((q : ℂ) - 1) * H2C q k
              + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) / (q : ℂ) ^ 2) ∧
      (a = 0 → b ≠ 0 → (L : ℂ)
          = (C2C q k + ((q : ℂ) - 1) * H2C q k
              - (q : ℂ) * p2) / (q : ℂ) ^ 2)) :
    (a ≠ 0 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ)
          - ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)) ∧
    (a = 0 → b = 0 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ) + ((q : ℂ) - 1)
            * ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)
          + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) ∧
    (a = 0 → b ≠ 0 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ) + ((q : ℂ) - 1)
            * ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)
          - (q : ℂ) * p2) := by
  simp only [C2C, H2C] at hdiv
  obtain ⟨h1, h2, h3⟩ := hdiv
  refine ⟨fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
  · rw [h1 ha]; field_simp; ring
  · rw [h2 ha hb]; field_simp; ring
  · rw [h3 ha hb]; field_simp; ring

/-- `k ≡ 3` (`m ≡ 1`, `Δ2 = Dplus e d p2`): classes 9--10 `hL`. -/
theorem ident_hL_k3 (hqC : (q : ℂ) ≠ 0)
    (hdiv :
      (b = 0 → (L : ℂ)
          = (C2C q k + ((q : ℂ) - 1) * Dplus e d p2)
            / (q : ℂ) ^ 2) ∧
      (b ≠ 0 → (L : ℂ)
          = (C2C q k - Dplus e d p2) / (q : ℂ) ^ 2)) :
    (b = 0 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ) + ((q : ℂ) - 1)
          * (((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I)
            * p2)) ∧
    (b ≠ 0 → (q : ℂ) ^ 2 * (L : ℂ)
        = ((Nat.choose q (k + 2) : ℕ) : ℂ)
          - ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I)
            * p2) := by
  simp only [C2C, Dplus] at hdiv
  obtain ⟨h1, h2⟩ := hdiv
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [h1 hb]; field_simp; ring
  · rw [h2 hb]; field_simp; ring

end Ident

end GapTwoIdentScratch
