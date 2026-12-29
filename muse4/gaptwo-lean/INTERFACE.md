# Σ_t locator interface — Muse 1 part ⇄ Muse 4 assembly (gap-two, char 2)

2026-12-29, Muse 4. Local drafting only; nothing compiled, no fetched code
touched. Sources: `../Meas.lean`, `../spike/FINDINGS.md` + `../spike/Spike.lean`
(own), `../inventory/FINDINGS.md`, `../statement/FINDINGS.md`, `../PROGRESS.md`.

**Split (current).** Muse 1: Σ_t locator identity, top locator, pruned #4448
copy + `N_m` class-value packaging, `q = 2` clause. Muse 3: trace package
T1–T5 + residue t-counts (external inputs here; only the hypothesis shapes
Muse 4's S-algebra consumes are pinned in §5). Muse 4: S evaluation (10 cases,
ℂ port of spike), `N` integration, root assembly. Muse 3 may help the spike
via Muse 1; that does not change any signature below.

**Plug-in rule.** Muse 4's assembly applies Muse 1's deliverables as black
boxes. Anything Muse 4 would have to unfold (copied internals, raw
difference/sum pairs, a differently-shaped `Nc`, `basePoly` vs `Pr`) is
*not* delivered until Muse 1 wraps it into exactly the shapes below.
All statements below are internal proof-side statements: literal numerals
`1 2 4`, no abstract `one two four` (those live only in the root statement;
Muse 4 rewrites by the pins `one = 1` etc. during assembly).

## 0. Shared conventions (all parties)

```lean
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
-- instance order exactly as Spike.lean; root has F : Type, which specialises.
-- Hypotheses, named uniformly:
--   hk : 1 ≤ k        hr : 2 ≤ r        hq : Fintype.card F = 2 ^ r
--   h2 : (2 : F) = 0  (never a CharTwo instance / CharP hypothesis)
--   hh : h.degree = ((k + 2 : ℕ) : WithBot ℕ)   -- Meas.lean form, see §7
```

Local notation inside proofs (not in any delivered signature's meaning):
`q : ℕ := Fintype.card F`, casts always explicit `((q : ℕ) : ℂ)`.
Centre ratios, exactly Meas.lean's lets with pins substituted:

```lean
a := h.coeff (k + 1) / h.coeff (k + 2)
b := h.coeff k       / h.coeff (k + 2)
```

`α β : F` are `Nc` arguments; `a b` are only the centre ratios; `t : F` is
the Σ_t shift; subsets are `T U : Finset F` in new code (`S` is reserved for
the Σ_t sum — Meas.lean's inner filter variable `S` must not be copied into
new code where `S` also denotes the sum).

Definitions Muse 1's statements must match *syntactically up to the stated
bridges* (Meas.lean lets, pins substituted):

```lean
agree : (Fin k → F) → ℕ := fun f =>
  (Finset.univ.filter (fun x : F =>
    (∑ i : Fin k, f i * x ^ (i : ℕ)) = h.eval x)).card
L  : ℕ := (Finset.univ.filter (fun f : Fin k → F => agree f = k + 2)).card
L2 : ℕ := (Finset.univ.filter (fun f : Fin k → F => agree f = k + 1)).card
Nm : F → F → ℕ := fun α β =>   -- this is N_{k+1} only; coeff index k-1
  ((Finset.univ.powersetCard (k + 1)).filter (fun T : Finset F =>
    ∑ x ∈ T, x = α ∧
    (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (k - 1) = β)).card
Ssum : ℕ := ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)
```

(`Ssum` here to avoid the subset/sum clash; in the bundle it may be a local
`let S` in assembly only.) Note `t ^ 2`, not Meas.lean's `t ^ two`, after pin
substitution; `b + a * t + t ^ 2` association exactly as in Spike.lean.

## 1. Σ_t identity (Muse 1 proves; conjunct (0) of the root)

Required deliverable, in ℕ, for **all** `q` (incl. `r = 1`, incl. `k ≥ q`):

```lean
theorem sigma_t_identity {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (h : Polynomial F) (hh : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    L2 + (k + 2) * L = Ssum
-- with agree/L/L2/Nm/Ssum/a/b as in §0, spelled out or via §0-local lets
-- that Muse 4 can `show`-convert to Meas.lean's lets after pin rewriting.
```

No `hq`, no `hr`, no `k + 2 ≤ q` hypothesis may be added: the root states
(0) unconditionally given `1 ≤ k`, `card F = 2 ^ r`, `(2 : F) = 0`, `deg h =
k + 2`. If the proof internally needs `k + 1 ≤ q` / `k + 2 ≤ q`, Muse 1
supplies the complementary vanishing case (`L = L2 = Ssum = 0` when the
agreement/subset size exceeds `q`) inside the wrapper, not as a hypothesis.

### 1a. The `Nm = Nc` bridge (Muse 1 proves; needed by §§1–3)

Copied #4448 machinery counts `Nc m α β` with `e₂` as a pair-sum
(inventory §2: `#{T ⊆ F : |T| = m, ∑ T = α, e₂(T) = β}`,
`e₂(T) = ∑ U ∈ T.powersetCard 2, ∏ x ∈ U, x`). Meas.lean's `Nm` reads `e₂`
off as a polynomial coefficient. Required bridge, general `m` preferred
(covers `m = k + 1` for §1 and any `m = k + 2` cross-check):

```lean
theorem Nm_eq_Nc {m : ℕ} (hm : 2 ≤ m) (α β : F) :
    ((Finset.univ.powersetCard m).filter (fun T : Finset F =>
      ∑ x ∈ T, x = α ∧
      (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (m - 2) = β)).card
    = Nc m α β
```

At `m = k + 1` the coeff index is `(k + 1) - 2 = k - 1` (needs `hk`; Muse 4
does this rewrite, or Muse 1 states the `k`-form directly as a corollary —
preferred, one line). Acceptance is the *equation to the copied `Nc`*,
whatever its exact internal syntax (set-`ncard` vs filter-card, pair-sum
spelling): if the copied `Nc` differs from the pair-sum shape above, Muse 1
proves the extra definitional-equivalence step. Sign check: coeff of
`X^(m-2)` in both `∏ (X + x)` and copied `∏ (X - x)`
(`loc_coeff_card_sub_two`, inventory §3) is `+e₂` (`(-1)^2 = 1`), and in
char 2 `X - x = X + x` anyway — but the bridge must be proved against the
copied lemma's actual statement, not assumed. Edge `k = 1`: coeff index
`0`, `∏_{x∈T} (X + x)` constant term `= xy = e₂(T)` for `|T| = 2`. ✔ shape.

## 2. Top locator (Muse 1 wraps copied `L_Nc`)

```lean
theorem L_eq_Nc {k : ℕ} (hk : 1 ≤ k) (h2 : (2 : F) = 0)
    (h : Polynomial F) (hh : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    L = Nc (k + 2) a b
-- L, a, b as in §0. All q, incl. r = 1 and k + 2 > q (both sides 0).
```

Inventory §3: copied `L_Nc` is `L k h = Nc (k+2) (h_{k+1}/h_{k+2})
(h_k/h_{k+2})` with `L k h` counting `p : F[X]`, `p.natDegree < k`, agreeing
in exactly `k + 2` points, and `list_eq_fibre2` uses `h.leadingCoeff`
denominators. The wrapper therefore owes Muse 4 three conversions, proved
by Muse 1 (they are part of the #4448-dependency work, not assembly):
(i) `Fin k → F` codewords (Meas.lean) = `natDegree < k` polynomials
(`f ↦ ∑ i, f i * X^(i:ℕ)`, eval `= ∑ i, f i * x^(i:ℕ)`, injective by coeff;
zero polynomial has `natDegree 0 < k` since `hk`);
(ii) `hh` (degree, `WithBot ℕ`) → `h.natDegree = k + 2 ∧ h.coeff (k+2) ≠ 0`;
(iii) `h.leadingCoeff = h.coeff (k + 2)` under (ii), so denominators match
`a, b`. If copied `L_Nc` carries any extra hypothesis (e.g. `k + 2 ≤ q`),
Muse 1 discharges/extends it in the wrapper as in §1 — Muse 4 must not
inherit a side condition the root does not have.

## 3. `N_m` class values (Muse 1 packages from copied lemmas; ℂ, solved form)

Muse 1 delivers **solved values in ℂ**, not raw difference/sum pairs
(inventory §2: copied `exact0–3`/`sum_mod0`/`const_nat`/`zero_nat` give
pairs to be solved; that solving + class reduction is Muse 1's packaging).
Two instantiations are consumed: `m = k + 1` by Muse 4's S-evaluation
(§3a, exact spike hypothesis shapes) and `m = k + 2` at `(α, β) = (a, b)`
by root assembly via §2 ( §3b). A single general-`m` theorem
(`2 ≤ m`, cases on `m % 4`) implying both is acceptable and preferred;
the shapes below are the acceptance test either way.

Common context for §3: `hk hr hq h2` as in §0 (`2 ≤ r` essential:
difference equations exclude `q = 2`). Complex parameters, Meas.lean lets
with pins substituted, `q := Fintype.card F`:

```lean
Q  : ℕ := 2 ^ (r - 2)          e : ℕ := 2 ^ ((r - 2) / 2)
d  : ℕ := (r % 2) * e          κ : ℂ := Complex.I ^ (r % 2)
Pr : Polynomial ℂ :=
  (1 + Polynomial.X) ^ (Q + e) *
  (1 - Polynomial.C Complex.I * Polynomial.X) ^ (Q + d) *
  (1 - Polynomial.X) ^ (Q - e) *
  (1 + Polynomial.C Complex.I * Polynomial.X) ^ (Q - d)
p1 : ℂ := Pr.coeff (k + 1)     p2 : ℂ := Pr.coeff (k + 2)
C1 : ℂ := ((Nat.choose q (k + 1) : ℕ) : ℂ)
C2 : ℂ := ((Nat.choose q (k + 2) : ℕ) : ℂ)
H1 : ℂ := ((Nat.choose (q / 2) ((k + 1) / 2) : ℕ) : ℂ)  -- used k odd
H2 : ℂ := ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)  -- used k even
Δ1 : ℂ := Δ_{k+1}              Δ2 : ℂ := Δ_{k+2}
-- where for general m, p_m := Pr.coeff m and
--   m % 4 = 0 → Δ_m = p_m              m % 4 = 1 → Δ_m = (2e + 2di) * p_m
--   m % 4 = 2 → Δ_m = 2 * κ * p_m      m % 4 = 3 → Δ_m = (2e - 2di) * p_m
-- with (2e ± 2di) read in ℂ: (2 : ℂ) * (e : ℂ) ± (2 : ℂ) * (d : ℂ) * Complex.I
```

Copied `basePoly r` must be identified with this `Pr`: Muse 1 delivers
`basePoly r = Pr` (or states values directly with `Pr.coeff`). Watch:
inventory's `d = 0 if r even else e` vs Meas.lean `d = (r % 2) * e` (equal,
but a rewrite), factor order/signs in `basePoly`, and `(one : Polynomial ℂ)`
vs `1` after pin substitution (Muse 4's rewrite). `p_m` for `m > q` must
come out `0` (`deg Pr = 4Q = q` for `r ≥ 2`); see vanishing clause below.

The ℂ-valued count Muse 4 consumes is
`Nℂ α β := ((Nc (k + 1) α β : ℕ) : ℂ)`, and Muse 4 (not Muse 1) rewrites
`((Ssum : ℕ) : ℂ) = ∑ t : F, Nℂ (a + t) (b + a * t + t ^ 2)` via §1a +
cast-of-sum. Muse 1 must not deliver values over ℚ: `Δ_m` is genuinely
complex in general, and spike's ℚ is being ported to ℂ by Muse 4 (§5).

### 3a. At `m = k + 1` — exact `S_eval_*` hypothesis shapes (ℂ port)

Verbatim spike §5 hypotheses with `ℚ → ℂ`, `N := Nℂ`, `Fintype.card F`
written `q`. Per residue of `k` (equivalently `m = k + 1`):

```lean
-- k % 4 = 0  (m ≡ 1):  S_eval_k0 consumes
hN1 : ∀ α : F, Nℂ α 0 = (C1 + ((q : ℂ) - 1) * Δ1) / (q : ℂ) ^ 2
hN0 : ∀ α β : F, β ≠ 0 → Nℂ α β = (C1 - Δ1) / (q : ℂ) ^ 2
--   Δ1 = (2e + 2di) * p1

-- k % 4 = 2  (m ≡ 3):  S_eval_k2 consumes
hN1 : ∀ α : F, Nℂ α (α ^ 2) = (C1 + ((q : ℂ) - 1) * Δ1) / (q : ℂ) ^ 2
hN0 : ∀ α β : F, β ≠ α ^ 2 → Nℂ α β = (C1 - Δ1) / (q : ℂ) ^ 2
--   Δ1 = (2e - 2di) * p1

-- k % 4 = 3  (m ≡ 0):  S_eval_k3 consumes  (P := p1, raw)
hNW  : ∀ α β : F, α ≠ 0 → Nℂ α β = (C1 - H1) / (q : ℂ) ^ 2
hN00 : Nℂ 0 0 = (C1 + ((q : ℂ) - 1) * H1 + ((q : ℂ) ^ 2 - (q : ℂ)) * p1)
                / (q : ℂ) ^ 2
hN0β : ∀ β : F, β ≠ 0 → Nℂ 0 β
         = (C1 + ((q : ℂ) - 1) * H1 - (q : ℂ) * p1) / (q : ℂ) ^ 2

-- k % 4 = 1  (m ≡ 2):  S_eval_k1 consumes  (Δ1 = 2 * κ * p1)
hNα0   : ∀ β : F, Nℂ 0 β = (C1 - ((q : ℂ) - 1) * H1) / (q : ℂ) ^ 2
hNplus : ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 0 →
           Nℂ α β = (C1 + H1) / (q : ℂ) ^ 2 + Δ1 / (2 * (q : ℂ))
hNminus: ∀ α β : F, α ≠ 0 → Tr (β / α ^ 2) = 1 →
           Nℂ α β = (C1 + H1) / (q : ℂ) ^ 2 - Δ1 / (2 * (q : ℂ))
--   Tr as in §5 (Muse 3's definition; class split is by Tr = 0 vs = 1,
--   NOT by AS-image membership — Muse 1 converts via T5 if copied
--   fibre2_mod2 is stated with AS classes, cf. inventory §2.)
```

**`m = 2` extra case (`k = 1`, in `k % 4 = 1` above).** The shapes above
must hold at `k = 1` too, where `Δ1 = Δ_2 = (q : ℂ)` (verified
`r = 2..8`, statement/FINDINGS §2) and `H1 = ((q / 2 : ℕ) : ℂ)`,
`C1 = ((Nat.choose q 2 : ℕ) : ℂ)`. Spike/FINDINGS flags that the copied
package may need paper §1's extra `Δ₂ = q` case here. Muse 1 must either
certify copied `exact0` + class reductions already cover `m = 2`, or add
the `m = 2` proof (direct pair count / `Δ₂ = q` computation) so that
`hNα0/hNplus/hNminus` hold unconditionally for `k % 4 = 1`, `hk`, `hr`.
Muse 4 will not special-case `k = 1` in S-evaluation.

**`m > q` vanishing (both §3a and §3b).** Shapes must hold for all `k ≥ 1`,
including `k + 1 > q` / `k + 2 > q`, where `Nc = 0`, `C1 = C2 = 0`
(`Nat.choose` above range), `p1 = p2 = 0` (`m > q = deg Pr`), `H1/H2 = 0`
in the parities where used. If any copied lemma secretly needs `m ≤ q`,
Muse 1 adds the vanishing supplement in the packaging. Likewise the
`fibre2_pattern`/`exact2`/`exact3` dummy-`k` instantiation (`k := m - 2`,
needs `m ≥ 2`, inventory §2) is Muse 1's internal step; delivered shapes
quantify over the real `k` only.

### 3b. At `m = k + 2`, `(α, β) = (a, b)` — `L` values assembly consumes

Via §2, assembly needs `((L : ℕ) : ℂ)` in solved form. Muse 1 delivers
(equivalently: general-`m` values instantiated at `m = k + 2`, then §2):

```lean
-- k % 4 = 0  (m ≡ 2, Δ2 = 2 * κ * p2):
(a = 0 → ((L : ℕ) : ℂ) = (C2 - ((q : ℂ) - 1) * H2) / (q : ℂ) ^ 2) ∧
(a ≠ 0 → Tr (b / a ^ 2) = 0 →
  ((L : ℕ) : ℂ) = (C2 + H2) / (q : ℂ) ^ 2 + Δ2 / (2 * (q : ℂ))) ∧
(a ≠ 0 → Tr (b / a ^ 2) = 1 →
  ((L : ℕ) : ℂ) = (C2 + H2) / (q : ℂ) ^ 2 - Δ2 / (2 * (q : ℂ)))
-- k % 4 = 1  (m ≡ 3, Δ2 = (2e - 2di) * p2):
(b = a ^ 2 → ((L : ℕ) : ℂ) = (C2 + ((q : ℂ) - 1) * Δ2) / (q : ℂ) ^ 2) ∧
(b ≠ a ^ 2 → ((L : ℕ) : ℂ) = (C2 - Δ2) / (q : ℂ) ^ 2)
-- k % 4 = 2  (m ≡ 0, p2 raw):
(a ≠ 0 → ((L : ℕ) : ℂ) = (C2 - H2) / (q : ℂ) ^ 2) ∧
(a = 0 → b = 0 → ((L : ℕ) : ℂ)
  = (C2 + ((q : ℂ) - 1) * H2 + ((q : ℂ) ^ 2 - (q : ℂ)) * p2) / (q : ℂ) ^ 2) ∧
(a = 0 → b ≠ 0 → ((L : ℕ) : ℂ)
  = (C2 + ((q : ℂ) - 1) * H2 - (q : ℂ) * p2) / (q : ℂ) ^ 2)
-- k % 4 = 3  (m ≡ 1, Δ2 = (2e + 2di) * p2):
(b = 0 → ((L : ℕ) : ℂ) = (C2 + ((q : ℂ) - 1) * Δ2) / (q : ℂ) ^ 2) ∧
(b ≠ 0 → ((L : ℕ) : ℂ) = (C2 - Δ2) / (q : ℂ) ^ 2)
```

Context: `hk hr hq h2 hh`, `a b L` as §0, `Tr` as §5. Note the `k % 4 = 0`,
`a ≠ 0` split is `Tr (b / a^2) = 0` vs `= 1`; root's `tr ≠ 0` branch is
converted by Muse 4 using T3 (§5), since Meas.lean's `tr` is
`∑ i ∈ Finset.range r, (b / a ^ 2) ^ (2 ^ i)` after pin substitution —
definitionally `Tr (b / a ^ 2)` if Muse 3 uses §5's definition.
Cross-check (done on paper): §3a via spike `S_eval_*` + §1
(`L2 = Ssum - (k+2) * L` in ℂ) + §3b reproduces all 10 Meas.lean
equations `2 * q^2 * L2 = 2 * B + correction` exactly, incl. signs.

## 4. `q = 2` clause (Muse 1 proves; root conjunct (11))

```lean
theorem q_eq_two_clause {k r : ℕ} (hk : 1 ≤ k) (hr : r = 1)
    (hq : Fintype.card F = 2 ^ r) (h2 : (2 : F) = 0)
    (h : Polynomial F) (hh : h.degree = ((k + 2 : ℕ) : WithBot ℕ)) :
    (k = 1 → (b = a ^ 2 ∧ L2 = 0) ∨ (b ≠ a ^ 2 ∧ L2 = 1)) ∧
    (2 ≤ k → L2 = 0)
-- a b L2 as §0, in ℕ. (Root states r = one; Muse 4 rewrites the pin.)
```

Direct proof expected (agreement bound for `k ≥ 2`: `k + 1 ≥ 3 > 2 = q`
points; `k = 1` by enumeration of constant codewords / centres over `F₂`).
Do **not** route through §3 values — they require `r ≥ 2`. §1 identity
still holds at `r = 1` and is delivered separately. `r = 0` needs no
clause (impossible: `card F ≥ 2`); Muse 4's assembly derives that.

## 5. External inputs from Muse 3 — shapes Muse 4's S-algebra consumes

Muse 3 owns the trace package T1–T5 and the residue t-counts; their
statements/proofs are **not** drafted here. Muse 4's ℂ-ported
`S_eval_k0/k1/k2/k3` (spike §5, `ℚ → ℂ`, `N := Nℂ`, conclusions
`q * ∑ t, Nℂ …` resp. `2 * q * ∑ t, Nℂ …` in ℂ) consume exactly:

```lean
-- Definition agreement (single definition, used by Muse 1 §3, Muse 3, Muse 4):
Tr : F → F := fun z => ∑ i ∈ Finset.range r, z ^ (2 ^ i)
-- i.e. Meas.lean's tr-sum with literal 2. No Mathlib trace API
-- (Algebra.trace / FiniteField.trace) unless Muse 3 proves it equals this.

hAS      : ∀ c : F, (∃ x : F, x ^ 2 + x = c) ↔ Tr c = 0          -- T5, S_eval_k0
hTr_add  : ∀ x y : F, Tr (x + y) = Tr x + Tr y                    -- T1, S_eval_k1
hTr_sq   : ∀ z : F, Tr (z ^ 2) = Tr z                             -- T2, S_eval_k1
hTr_mem  : ∀ z : F, Tr z = 0 ∨ Tr z = 1                           -- T3, S_eval_k1
hcard0   : (Finset.univ.filter (fun s : F => Tr s = 0)).card
             = Fintype.card F / 2                                 -- T4, S_eval_k1
hcard1   : (Finset.univ.filter (fun s : F => Tr s = 1)).card
             = Fintype.card F / 2                                 -- T4, S_eval_k1
hTr_one  : Tr 1 = ((r % 2 : ℕ) : F)
           -- assembly only: Tr 1 = 0 ↔ r even, = 1 ↔ r odd, to reach
           -- Meas.lean's (-1)^r / (-1)^(r+1) in k % 4 = 1. Equivalent
           -- two-implication form acceptable.
```

Plus Muse 3's t-count theorems plugging into `S_eval_*` proofs with
Spike.lean's existing names/signatures (`count_k0/k1/k2/k3`,
`trace_beta_div_alpha_sq`, `count_trace_shift`) unchanged, so the ℂ port
touches only §5 of the spike. Remaining S-evaluation inputs are Muse 4's
own: `hsqrt : ∀ b : F, ∃ c : F, c ^ 2 = b` (spike `exists_sq_eq`, from
`hq`, `1 ≤ r`), `hqℂ : ((q : ℕ) : ℂ) ≠ 0`, and for `S_eval_k1`
`1 ≤ q`, `((q / 2 : ℕ) : ℂ) = (q : ℂ) / 2`, `1 ≤ q / 2` (elementary from
`hq hr`; note spike states these over ℚ — ℂ versions are Muse 4's port).

## 6. Naming, namespace, credit; who proves what

| Piece | Owner | Namespace / names |
|---|---|---|
| Pruned #4448 copy (112 decls) | Muse 1 | keep `GapTwoParity.*` names unchanged; copied block delimited by comments |
| §1 identity, §1a bridge, §2 wrapper | Muse 1 | `GapTwoSecondLevel.Locator.*` (proposed) |
| §3 packaging (general-`m` or §3a+§3b) | Muse 1 | `GapTwoSecondLevel.NcValues.*` (proposed) |
| §4 `q = 2` | Muse 1 | `GapTwoSecondLevel.Locator.q_eq_two_clause` |
| Trace T1–T5, t-counts | Muse 3 | `GapTwoSecondLevel.Trace.*` / spike names kept |
| S-evaluation ℂ port, root assembly | Muse 4 | `GapTwoSecondLevel.SEval.*`, root theorem |

Root declaration name/format is **not yet pinned** (Meas.lean's
`GapTwoSecondLevelMeas.root_statement` is measurement scaffolding, axiom →
theorem with identical type). Proposed `GapTwoSecondLevel.result`; confirm
against submission format before assembly — renaming the root later is
cheap, renaming copied decls is not (avoid: it breaks credit/diffing; if
renaming is forced, Muse 1 supplies a name map). New code: no `open`
beyond `Polynomial Finset` in the copied block; qualify `Finset.univ`
etc. or open locally per-section; never shadow `L S Nc Tr` at top level.

Credit header (bundle top, counted in SIZE.md): SPDX
`CC0-1.0 OR MIT OR Apache-2.0` (copied material's licence, inventory);
credit #4448 for the copied locator/`Nc` machinery and, per its header,
#2832/#2552 material it copied (locator reduction, affine transport,
char-2 casts, AS lemmas, `fibre2_pattern`); mark modifications (pruning to
112 decls, wrappers §1a/§2, ℂ solved-form packaging §3); new parts
attributed by section (Muse 1 locator/`Nc`/`q=2`, Muse 3 trace/counts,
Muse 4 S-evaluation/assembly) in whatever author form the submission
requires — **open question**, see §8.

## 7. Mismatch risks (flagged, with the agreed resolution)

1. **ℚ vs ℂ.** Spike is over ℚ with abstract `C1 Δ H1 P : ℚ`; root and §3
   are over ℂ. Resolution: Muse 4 ports spike §4–§5 to ℂ (algebra is
   field-generic; `sum_two/three_class` restated over ℂ); Muse 1 delivers
   §3 directly in ℂ. Nobody casts `Δ` from ℚ (impossible in general).
   `(2 : ℂ) ≠ 0` is used freely; `(2 : F) = 0` never leaks into ℂ algebra.
2. **`Nc` vs `Nm`.** Pair-sum `e₂` (copied) vs coeff-of-product `e₂`
   (Meas.lean, `m = k + 1` only, index `k - 1`). Resolution: §1a bridge,
   Muse 1. Also copied filters may be set-`ncard`; bridge absorbs it.
3. **`degree` vs `natDegree`.** Root: `h.degree = ((k+2 : ℕ) : WithBot ℕ)`;
   copied: `natDegree`/`leadingCoeff`. Resolution: §2 wrapper (Muse 1);
   all §1/§2/§4 signatures take the root form `hh`.
4. **`Fin k → F` vs `deg < k` polys.** Root counts coefficient functions;
   copied counts polynomials. Resolution: §2(i) bijection, Muse 1; §1
   stated directly in `Fin k → F` form so assembly never converts.
5. **Abstract numerals.** Root `one two four` (pinned) vs internal
   literals. Resolution: internal = literals everywhere; Muse 4 rewrites
   pins once in assembly. Corollary: `t ^ two → t ^ 2`, `k + two → k + 2`,
   `(one : Polynomial ℂ) → 1`, `tr` sum `^ (two ^ i) → ^ (2 ^ i)`.
   Residual: root's literal `0` convention (statement/FINDINGS §4) — if
   the checker wants `0` abstracted, root statement changes and §3/§4
   antecedents (`a = 0` etc.) need a pin rewrite too; flag, don't preempt.
6. **Trace class split.** Copied `fibre2_mod2`/`exact0` split by AS-image
   membership of `β/α²`; spike/root split by `Tr = 0/1` (root: `tr = 0`
   vs `tr ≠ 0`). Resolution: Muse 1 converts via T5+T3 in §3 packaging;
   delivered shapes use `Tr … = 0` / `= 1` only.
7. **`basePoly` vs `Pr`, `d`/`κ` conventions.** See §3. Muse 1 delivers
   the identification; assembly uses Meas.lean's `Pr/p1/p2/κ` verbatim.
8. **Hidden side conditions in copied lemmas** (`m ≤ q`, `k + 2 ≤ q`,
   `m ≥ 2` dummy-`k`, `r ≥ 2`): §§1–4 wrappers must absorb all of them;
   delivered signatures above are the complete hypothesis list.
9. **Universe/instances.** Root `F : Type`, internal `Type*` — fine.
   `[DecidableEq F]` quantified in root; internal proofs must not assume
   a specific instance (cards are instance-independent, but `filter`
   terms must match up to proof irrelevance/`Subsingleton` — assembly
   risk if Muse 1's `Nc` uses a different `DecidableEq` instance than
   the root's; keep instance implicit and identical in §0 order).
10. **Truncated subtraction** in delivered shapes: `k - 1` (needs `hk`),
    `r - 2`, `Q - e`, `Q - d`, `q / 2`, `(k ± …) / 2` — all as Meas.lean;
    Muse 1's packaging must not "simplify" them to different terms
    (e.g. `H1` at `k` even is defined-but-unused; don't restate it).

## 8. Acceptance checklist + blockers

Muse 1's part is accepted when, at first compile (no toolchain yet —
**blocker for everyone**, PROGRESS.md):

- [ ] §1, §1a, §2, §4 theorems exist with exactly the signatures above
      (hypotheses complete, no extras), `sorry`/`axiom`-free.
- [ ] §3a shapes hold for all four residues incl. `k = 1` (`m = 2`,
      `Δ₂ = q`) and `k + 1 > q`; §3b shapes hold incl. `k + 2 > q`.
- [ ] `basePoly r = Pr` identification proved; values stated with
      `Pr.coeff (k+1)/(k+2)`, Meas.lean `C1/C2/H1/H2/κ/e/d` terms.
- [ ] Copied block = pruned 112-decl closure, names unchanged, credit +
      SPDX header present, size within SIZE.md allowance.
- [ ] Muse 3's §5 shapes delivered with the §5 `Tr` definition
      (checked by Muse 3/Muse 1, consumed by Muse 4).
- [ ] Assembly dry-run on paper: §1 + §3a (`S_eval_*`) + §3b ⇒ 10 root
      equations; §4 ⇒ conjunct (11); §1 ⇒ conjunct (0). (Done above for
      the algebra; recheck after any signature change.)
- [ ] `#print axioms` on root: only `propext / Classical.choice /
      Quot.sound` (as #4448 claims for its part; re-verify in bundle).

Open/blockers: (a) no Lean toolchain — all signatures uncompiled, Mathlib
lemma names in spike unverified (spike/FINDINGS); (b) exact copied `Nc` /
`L_Nc` / `basePoly` syntax not read here (inventory summaries only) — §1a/§2
wrappers are specified against inventory, Muse 1 confirms at copy time;
(c) whether copied `exact0` covers `m = 2` unknown — §3a requires it
either way; (d) root declaration name, author/credit form, and canonical
statement-size measure unconfirmed; (e) `0`-literal convention (§7.5).
