import ArkLib.Data.CodingTheory.ProximityGap.Errors
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-!
# Odd fields: the exact small-field threshold of affine-space CA error at proximity loss one

Setting of credited record #3790 (`AffineLossLong.result`, declared dependency): a linear code
`C ⊆ F^n` over a finite field with `q` elements, ArkLib's affine-space generator `x ↦ (1, x)` with
`ℓ ≥ 1` free seeds, radii `e = ⌊δ_fld n⌋₊ < t = ⌊δ_int n⌋₊` with `(ℓ + 2) e < d` and
`2t + 2 ≤ d`, and `ε = caError (AffineSpaceGenerator F ℓ) C δ_fld δ_int`. #3790 (1) shows that `ε`
is the largest fraction of points of `F^ℓ` on at least `r = t + 1 - e` of `m = t + 1` affine
hyperplanes; its (4) gives #3158's value `K/q`, `K = min(⌊m/r⌋, q)`, when `ℓ = 1`, `m ≤ q` or
`r ∣ m`; its (5) proves `ε > K/q` at `m = qr - 1`. Its limitations: "For odd q the smallest failing
radius is not determined" and "No closed form for ε is given when t+1 > q, ℓ ≥ 2 and t+1−e does not
divide t+1".

`OddLoss.result`:
* **Theorem A** (odd `q`, loss one: `e = t - 1`, so `r = 2`): `ε = K/q` for every `t + 1 ≤ 2q - 2`,
  and `ε = (q² - q + 1)/q²` exactly at `t + 1 = 2q - 1`. With #3790 (5) the smallest failing
  `t + 1` at loss one is exactly `2q - 1` for odd `q` (for even `q` it is `q + 1`, #3790 (6)).
* **Theorem B** (any `q`): `ε = 1/q` whenever `t + 1 > 3e`, for `ℓ ≤ 2` at every length and for
  `ℓ ≥ 3` when `t + 1 < q²`.

## Proof map
* `fibre_bound`, `exists_uv`: two vectors `u`, `v` with `(a_i ⬝ u, a_i ⬝ v) ≠ 0` for every normal
  exist when `m < q²` (or `ℓ = 2`); summing over the `q^ℓ` translates of their span counts every
  point `q²` times (`slice2`), and each translate meets the hyperplanes in lines of a plane. So every
  plane bound `N ≤ X` lifts to `N q² ≤ X q^ℓ`. No change of basis is needed.
* Plane notation: a line is a fibre `pr d p = c` of a class `d : Option F` (`none`: `x`, `some s`:
  `y - s x`); `mu` the multiplicity of a point, `am d` the number of family lines in class `d`,
  `ml d c` the multiplicity of a line, `w k = [k = 1] + (k - 2)⁺` the excess, `E = Σ w(mu)`, and
  `Σ mu = mq = 2 N₂ + E` (`sum_mu_split`).
* `plane_A` (new argument, odd `q`, odd `m`, `q < m ≤ 2q - 1`): `E ≥ q`, or `m = 2q - 1` and
  `E ≥ q - 2`. Parity: `w k ≡ k (mod 2)`, so an odd multiplicity sum over a line forces excess on it.
  Some class has `am d` even (`q + 1` classes, `m` odd); slicing the plane along it gives `E ≥ q`
  unless `am d = m - q`. Otherwise one class `d₀` carries `A = m - q` lines and every other class
  exactly one. A point on exactly one line gives `E ≥ q` through its pencil. Otherwise a family line
  of class `d₀` is simple, a non-family line of class `d₀` has a point of odd multiplicity `k ≥ 3`,
  and its pencil gives `E ≥ E_line + k (A + 1 - k) + q - k`: this is `≥ q - 2` at `m = 2q - 1`; for
  `m ≤ 2q - 3` it forces `k = A + 1` and `E ≥ (q - A)(A - 1) ≥ q` for `A ≥ 4`, while for `A = 2` an
  incidence count of the points of multiplicity 3 gives `q = 3 (q - 2)`, impossible.
* `plane_B`: if `3r > 2m`, three non-collinear points cannot all lie on `r` lines, so the rich
  points lie on one line.
* `pencil2`: #3790's pencil at `r = 2` (the lines `z₁ = s z₀` and `z₀ = c ≠ 0`) counted exactly:
  `(q² - q + 1) q^(ℓ-2)` points.
* `result`: #3790's conjunct 1 rewrites `ε` as the supremum; its conjuncts 2 and 4 give the lower
  bound and the known cases. `nat_div_le`, `card_hyperplane` and `cnt_reindex` of #3790 are used.

The case `r ≥ 3`, `q < t + 1 ≤ 2q - 2`, `r ∤ t + 1`, `3r ≤ 2(t + 1)` (repeated lines) stays open.
-/

open Finset CoreDefinitions ProximityGap

set_option linter.unusedSectionVars false

namespace OddLoss

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The value of a point in the parallel class `d` of the plane `F × F`: `x` for the vertical
class `none`, `y - s x` for the class `some s` of slope `s`. The lines of class `d` are its fibres. -/
def pr (d : Option F) (p : F × F) : F := d.elim p.1 (fun s => p.2 - s * p.1)

omit [Fintype F] [DecidableEq F] in
@[simp] theorem pr_none (p : F × F) : pr none p = p.1 := rfl

omit [Fintype F] [DecidableEq F] in
@[simp] theorem pr_some (s : F) (p : F × F) : pr (some s) p = p.2 - s * p.1 := rfl

omit [Fintype F] [DecidableEq F] in
theorem pr_sub (d : Option F) (p p0 : F × F) : pr d p - pr d p0 = pr d (p - p0) := by
  cases d with
  | none => simp
  | some s => simp only [pr_some, Prod.fst_sub, Prod.snd_sub]; ring

/-- The parallel class of the line through `0` and `v`. -/
def dirOf (v : F × F) : Option F := if v.1 = 0 then none else some (v.2 / v.1)

omit [Fintype F] in
/-- Through two distinct points there is exactly one line: the class `d` with `pr d v = 0`. -/
theorem pr_eq_zero_iff {v : F × F} (hv : v ≠ 0) (d : Option F) : pr d v = 0 ↔ d = dirOf v := by
  unfold dirOf
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h2 => hv (Prod.ext h1 h2)
    rw [ite_eq_left h1]
    cases d with
    | none => simp [h1]
    | some s => simp [h1, h2]
  · rw [ite_eq_right h1]
    cases d with
    | none => simp [h1]
    | some s =>
      simp only [pr_some, Option.some.injEq]
      rw [sub_eq_zero, eq_div_iff h1, eq_comm]

/-- A line of the plane. -/
def fib (d : Option F) (c : F) : Finset (F × F) := univ.filter fun p => pr d p = c

theorem mem_fib {d : Option F} {c : F} {p : F × F} : p ∈ fib d c ↔ pr d p = c := by
  rw [fib, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- Every line has `q` points. -/
theorem card_fib (d : Option F) (c : F) : #(fib d c) = Fintype.card F := by
  cases d with
  | none =>
    have h : fib none c = univ.image (fun y : F => (c, y)) := by
      refine Finset.ext fun p => ?_
      simp only [mem_fib, Finset.mem_univ, true_and, Finset.mem_image, pr_none]
      constructor
      · intro h
        exact ⟨p.2, Prod.ext h.symm rfl⟩
      · rintro ⟨y, rfl⟩
        rfl
    rw [h, card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).2), card_univ]
  | some s =>
    have h : fib (some s) c = univ.image (fun x : F => (x, c + s * x)) := by
      refine Finset.ext fun p => ?_
      simp only [mem_fib, Finset.mem_univ, true_and, Finset.mem_image, pr_some]
      constructor
      · intro h
        exact ⟨p.1, Prod.ext rfl (by rw [← h]; ring)⟩
      · rintro ⟨x, rfl⟩
        ring
    rw [h, card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1), card_univ]

/-- A vertical line meets a line of slope `s` exactly once. -/
theorem card_meet_none (s c c' : F) :
    #(univ.filter fun p : F × F => pr none p = c ∧ pr (some s) p = c') = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(c, c' + s * c), ?_⟩
  refine Finset.ext fun p => ?_
  rw [Finset.mem_filter, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, pr_none, pr_some]
  constructor
  · rintro ⟨h1, h2⟩
    exact Prod.ext h1 (by rw [← h2, h1]; ring)
  · rintro rfl
    exact ⟨rfl, by ring⟩

/-- Two lines of different classes meet exactly once. -/
theorem card_meet {d d' : Option F} (h : d ≠ d') (c c' : F) :
    #(univ.filter fun p : F × F => pr d p = c ∧ pr d' p = c') = 1 := by
  cases d with
  | none =>
    cases d' with
    | none => exact absurd rfl h
    | some s => exact card_meet_none s c c'
  | some s =>
    cases d' with
    | none =>
      have e : (univ.filter fun p : F × F => pr (some s) p = c ∧ pr none p = c') =
          univ.filter fun p : F × F => pr none p = c' ∧ pr (some s) p = c := by
        refine Finset.ext fun p => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
      rw [e]
      exact card_meet_none s c' c
    | some s' =>
      have hs : s' - s ≠ 0 := fun h0 => h (by rw [sub_eq_zero.1 h0])
      rw [Finset.card_eq_one]
      refine ⟨((c - c') / (s' - s), c + s * ((c - c') / (s' - s))), ?_⟩
      have hx : (c - c') / (s' - s) * (s' - s) = c - c' := div_mul_cancel₀ _ hs
      refine Finset.ext fun p => ?_
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, pr_some]
      constructor
      · rintro ⟨h1, h2⟩
        have hp1 : p.1 = (c - c') / (s' - s) := by
          rw [eq_div_iff hs]
          linear_combination h1 - h2
        exact Prod.ext hp1 (by rw [← hp1, ← h1]; ring)
      · rintro rfl
        exact ⟨by ring, by linear_combination -hx⟩

/-- Double counting of incidences. -/
theorem dc {α β : Type} [Fintype β] (s : Finset α) (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, #(univ.filter fun b => P a b) = ∑ b, #(s.filter fun a => P a b) := by
  simp only [card_filter]
  exact Finset.sum_comm

/-! ### Families of lines and their multiplicities -/

section Family

variable {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)

/-- The number of lines of the family through the point `p`. -/
def mu (p : F × F) : ℕ := #(univ.filter fun i => pr (D i) p = Cv i)

/-- The number of lines of the family in the class `d`. -/
def am (d : Option F) : ℕ := #(univ.filter fun i => D i = d)

/-- The multiplicity of the line `pr d = c` in the family. -/
def ml (d : Option F) (c : F) : ℕ := #(univ.filter fun i => D i = d ∧ Cv i = c)

/-- **Line sums.** Summing the multiplicities over a line of class `d` gives `q` per copy of the
line and one per family line of another class. -/
theorem line_sum (d : Option F) (c : F) :
    ∑ p ∈ fib d c, mu D Cv p =
      Fintype.card F * ml D Cv d c + #(univ.filter fun i => D i ≠ d) := by
  unfold mu
  rw [dc]
  have key : ∀ i, #((fib d c).filter fun p => pr (D i) p = Cv i) =
      (if D i = d ∧ Cv i = c then Fintype.card F else 0) + (if D i ≠ d then 1 else 0) := by
    intro i
    rw [fib, Finset.filter_filter]
    by_cases hD : D i = d
    · rw [hD, ite_eq_right (not_not.2 rfl), add_zero]
      by_cases hc : Cv i = c
      · rw [ite_eq_left ⟨rfl, hc⟩, hc]
        simp only [and_self]
        exact card_fib d c
      · rw [ite_eq_right (fun h => hc h.2)]
        refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p _ h => hc ?_)
        exact h.2.symm.trans h.1
    · rw [ite_eq_right (fun h => hD h.1), ite_eq_left hD, zero_add]
      exact card_meet (Ne.symm hD) c (Cv i)
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one,
    mul_comm, ml]

theorem ml_le_mu {d : Option F} {c : F} {p : F × F} (hp : p ∈ fib d c) :
    ml D Cv d c ≤ mu D Cv p := by
  refine card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [mem_fib] at hp
  rw [hi.1, hi.2, hp]

omit [Field F] [Fintype F] in
theorem ml_le_am (d : Option F) (c : F) : ml D Cv d c ≤ am D d :=
  card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1

omit [Field F] in
theorem sum_am : ∑ d, am D d = Fintype.card I := by
  unfold am
  rw [← card_univ, card_eq_sum_card_fiberwise (f := D) (t := univ) (fun _ _ => Finset.mem_univ _)]

omit [Field F] in
theorem sum_ml (d : Option F) : ∑ c, ml D Cv d c = am D d := by
  unfold ml am
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun i => D i = d) (f := Cv) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]

/-- The multiplicity of a point is the sum of the multiplicities of the lines through it. -/
theorem mu_eq_sum (p : F × F) : mu D Cv p = ∑ d, ml D Cv d (pr d p) := by
  unfold mu ml
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun i => pr (D i) p = Cv i) (f := D)
    (t := univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.filter_filter]
  congr 1
  refine Finset.ext fun i => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by rw [← h2, h1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, h2], h1⟩

/-- The multiplicities sum to `m q`. -/
theorem sum_mu : ∑ p, mu D Cv p = Fintype.card I * Fintype.card F := by
  unfold mu
  rw [dc]
  calc ∑ i, #(univ.filter fun p : F × F => pr (D i) p = Cv i) = ∑ _i : I, Fintype.card F :=
        Finset.sum_congr rfl fun i _ => card_fib (D i) (Cv i)
    _ = _ := by rw [Finset.sum_const, card_univ, smul_eq_mul]

end Family


/-! ### Excess weights and slicing -/

/-- The excess of a point of multiplicity `k` over the value `2`: `1` for `k = 1`, `k - 2` for
`k ≥ 2`, `0` for `k = 0`. -/
def w (k : ℕ) : ℕ := if k = 1 then 1 else k - 2

theorem w_mod (k : ℕ) : w k % 2 = k % 2 := by unfold w; split_ifs <;> omega

theorem w_split (k : ℕ) : k = 2 * (if 2 ≤ k then 1 else 0) + w k := by unfold w; split_ifs <;> omega

theorem w_eq_zero {k : ℕ} (h : w k = 0) : k = 0 ∨ k = 2 := by unfold w at h; split_ifs at h; omega

theorem w_add_two {k : ℕ} (h : 2 ≤ k) : w k + 2 = k := by unfold w; split_ifs <;> omega

theorem sum_w_mod {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, w (f a)) % 2 = (∑ a ∈ s, f a) % 2 := by
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun a _ => w_mod (f a), ← Finset.sum_nat_mod]

/-- **Parity.** An odd multiplicity sum over a set of points forces positive excess there. -/
theorem one_le_sum_w {α : Type} (s : Finset α) (f : α → ℕ) (h : (∑ a ∈ s, f a) % 2 = 1) :
    1 ≤ ∑ a ∈ s, w (f a) := by
  have := sum_w_mod s f
  omega

theorem sum_w_add {α : Type} (s : Finset α) (f : α → ℕ) (h : ∀ a ∈ s, 2 ≤ f a) :
    ∑ a ∈ s, w (f a) + 2 * #s = ∑ a ∈ s, f a := by
  rw [Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a ha => by rw [mul_one]; exact w_add_two (h a ha)

theorem sum_mod_two {α : Type} (s : Finset α) (f : α → ℕ) :
    (∑ a ∈ s, f a) % 2 = #(s.filter fun a => f a % 2 = 1) % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_filter]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h <;> omega

omit [DecidableEq F] in
theorem sum_class (d : Option F) (f : F × F → ℕ) [DecidableEq F] :
    ∑ p, f p = ∑ c, ∑ p ∈ fib d c, f p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := pr d)
    (fun _ _ => Finset.mem_univ _) f]
  rfl

/-- **Pencil slicing.** The lines through `p0` partition the other points. -/
theorem sum_pencil (p0 : F × F) (f : F × F → ℕ) :
    ∑ p ∈ univ.erase p0, f p = ∑ d, ∑ p ∈ (fib d (pr d p0)).erase p0, f p := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.erase p0) (t := univ)
    (g := fun p => dirOf (p - p0)) (fun _ _ => Finset.mem_univ _) f]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
  rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_erase, mem_fib]
  constructor
  · rintro ⟨⟨hp, -⟩, hd⟩
    refine ⟨hp, ?_⟩
    rw [← sub_eq_zero, pr_sub, pr_eq_zero_iff (sub_ne_zero.2 hp)]
    exact hd.symm
  · rintro ⟨hp, hd⟩
    refine ⟨⟨hp, Finset.mem_univ _⟩, ?_⟩
    rw [← sub_eq_zero, pr_sub, pr_eq_zero_iff (sub_ne_zero.2 hp)] at hd
    exact hd.symm

section Family2

variable {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)

/-- `Σ μ = 2 N₂ + E`. -/
theorem sum_mu_split : ∑ p, mu D Cv p =
    2 * #(univ.filter fun p => 2 ≤ mu D Cv p) + ∑ p, w (mu D Cv p) := by
  rw [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => w_split _

theorem compl_am (d : Option F) :
    #(univ.filter fun i => D i ≠ d) + am D d = Fintype.card I := by
  unfold am
  rw [add_comm]
  exact (Finset.card_filter_add_card_filter_not _).trans card_univ

end Family2

section PlaneA

variable {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)

/-- **Theorem A in the plane (odd `q`).** For an odd number `m` of lines with `q < m ≤ 2q - 1`,
if the excess `E` is below `q`, then `m = 2q - 1` and `E ≥ q - 2`. -/
theorem plane_A (hq : Odd (Fintype.card F)) (hm : Odd (Fintype.card I))
    (hqm : Fintype.card F < Fintype.card I) (hm2 : Fintype.card I + 1 ≤ 2 * Fintype.card F)
    (hE : ∑ p, w (mu D Cv p) < Fintype.card F) :
    Fintype.card I + 1 = 2 * Fintype.card F ∧ Fintype.card F ≤ ∑ p, w (mu D Cv p) + 2 := by
  obtain ⟨q, hqd⟩ : ∃ q, Fintype.card F = q := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, Fintype.card I = m := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, ∑ p, w (mu D Cv p) = E := ⟨_, rfl⟩
  rw [hqd] at hq hqm hm2 hE ⊢
  rw [hmd] at hm hqm hm2 ⊢
  rw [hEd] at hE ⊢
  have hq2 : q % 2 = 1 := Nat.odd_iff.1 hq
  have hm2' : m % 2 = 1 := Nat.odd_iff.1 hm
  have hfib : ∀ d c, #(fib d c) = q := fun d c => (card_fib d c).trans hqd
  have hEL : ∀ d, E = ∑ c, ∑ p ∈ fib d c, w (mu D Cv p) := fun d => hEd ▸ sum_class d _
  have hELle : ∀ d c, ∑ p ∈ fib d c, w (mu D Cv p) ≤ E := fun d c => by
    rw [hEL d]
    exact Finset.single_le_sum (f := fun c => ∑ p ∈ fib d c, w (mu D Cv p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  have hS : ∀ d c, ∑ p ∈ fib d c, mu D Cv p + am D d =
      q * ml D Cv d c + m := by
    intro d c
    rw [line_sum, ← hmd, ← compl_am D d, hqd]
    ring
  -- a line with zero excess carries only multiplicities 0 and 2
  have hzero : ∀ d c, ∑ p ∈ fib d c, w (mu D Cv p) = 0 →
      (∑ p ∈ fib d c, mu D Cv p) % 2 = 0 ∧
        (1 ≤ ml D Cv d c → ∑ p ∈ fib d c, mu D Cv p = 2 * q) := by
    intro d c h0
    have hall : ∀ p ∈ fib d c, mu D Cv p = 0 ∨ mu D Cv p = 2 :=
      fun p hp => w_eq_zero ((Finset.sum_eq_zero_iff.1 h0) p hp)
    constructor
    · have h1 : ∀ p ∈ fib d c, mu D Cv p % 2 = 0 := fun p hp => by
        rcases hall p hp with h | h <;> rw [h]
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero h1]
      exact Nat.zero_mod 2
    · intro h1
      have h2 : ∀ p ∈ fib d c, mu D Cv p = 2 := fun p hp => by
        have := ml_le_mu D Cv hp
        rcases hall p hp with h | h <;> omega
      rw [Finset.sum_congr rfl h2, Finset.sum_const, hfib, smul_eq_mul, mul_comm]
  -- slicing along a class with an even number of lines
  have hslice : ∀ d, am D d % 2 = 0 → am D d + q ≠ m → q ≤ E := by
    intro d hev hne
    have hall1 : ∀ c, 1 ≤ ∑ p ∈ fib d c, w (mu D Cv p) := by
      intro c
      by_contra hlt
      have h0 : ∑ p ∈ fib d c, w (mu D Cv p) = 0 := by omega
      obtain ⟨hpar, h2q⟩ := hzero d c h0
      have hSd := hS d c
      have hqml : (q * ml D Cv d c) % 2 = 1 := by omega
      have hml : ml D Cv d c % 2 = 1 :=
        Nat.odd_iff.1 (Nat.odd_mul.1 (Nat.odd_iff.2 hqml)).2
      have h2 := h2q (by omega)
      rcases (show ml D Cv d c = 1 ∨ 3 ≤ ml D Cv d c by omega) with h | h
      · rw [h] at hSd
        omega
      · have : q * 3 ≤ q * ml D Cv d c := Nat.mul_le_mul_left _ h
        have : am D d ≤ m := hmd ▸ Finset.card_filter_le _ _
        omega
    rw [hEL d]
    calc q = ∑ _c : F, 1 := by rw [Finset.sum_const, card_univ, hqd, smul_eq_mul, mul_one]
      _ ≤ ∑ c, ∑ p ∈ fib d c, w (mu D Cv p) := Finset.sum_le_sum fun c _ => hall1 c
  -- Step 1: some class carries an even number of lines
  have hstep1 : ∃ d0, am D d0 % 2 = 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : (∑ d, am D d) % 2 = (∑ _d : Option F, 1) % 2 := by
      rw [Finset.sum_nat_mod]
      congr 1
      exact Finset.sum_congr rfl fun d _ => by have := hcon d; omega
    rw [sum_am, Finset.sum_const, card_univ, Fintype.card_option, smul_eq_mul, mul_one, hmd,
      hqd] at h1
    omega
  obtain ⟨d0, hd0⟩ := hstep1
  have hA : am D d0 + q = m := by
    by_contra h
    exact absurd (hslice d0 hd0 h) (by omega)
  obtain ⟨A, hAd⟩ : ∃ A, am D d0 = A := ⟨_, rfl⟩
  rw [hAd] at hA hd0
  have hA2 : 2 ≤ A := by omega
  have hpos : ∀ d, d ≠ d0 → 1 ≤ am D d := by
    intro d hd
    by_contra h
    have h0 : am D d = 0 := by omega
    exact absurd (hslice d (by rw [h0]) (by omega)) (by omega)
  have hcard_erase : #((univ : Finset (Option F)).erase d0) = q := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), card_univ, Fintype.card_option, hqd]
    rfl
  have hsum_others : ∑ d ∈ univ.erase d0, am D d = q := by
    have := Finset.add_sum_erase univ (am D) (Finset.mem_univ d0)
    rw [sum_am, hmd, hAd] at this
    omega
  have hone : ∀ d, d ≠ d0 → am D d = 1 := by
    have h := (Finset.sum_eq_sum_iff_of_le (s := univ.erase d0) (f := fun _ => 1) (g := am D)
      (fun d hd => hpos d (Finset.ne_of_mem_erase hd))).1
      (by rw [hsum_others, Finset.sum_const, hcard_erase, smul_eq_mul, mul_one])
    intro d hd
    exact (h d (Finset.mem_erase.2 ⟨hd, Finset.mem_univ _⟩)).symm
  -- pencil decomposition
  have hpen : ∀ p0, E = w (mu D Cv p0) +
      ∑ d, ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) := by
    intro p0
    rw [← sum_pencil, Finset.add_sum_erase univ (fun p => w (mu D Cv p)) (Finset.mem_univ p0), hEd]
  have hS' : ∀ p0 d, ∑ p ∈ (fib d (pr d p0)).erase p0, mu D Cv p + mu D Cv p0 + am D d =
      q * ml D Cv d (pr d p0) + m := by
    intro p0 d
    rw [add_comm (∑ p ∈ (fib d (pr d p0)).erase p0, mu D Cv p),
      Finset.add_sum_erase (fib d (pr d p0)) (fun p => mu D Cv p) (mem_fib.2 rfl), hS]
  have hmusum : ∀ p0, ∑ d, ml D Cv d (pr d p0) = mu D Cv p0 := fun p0 => (mu_eq_sum D Cv p0).symm
  -- Step 4: no point lies on exactly one line
  have hno1 : ∀ p0, mu D Cv p0 ≠ 1 := by
    intro p0 h1
    have hZ : ∀ d ∈ (univ.erase d0).filter (fun d => ml D Cv d (pr d p0) = 0),
        1 ≤ ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) := by
      intro d hd
      rw [Finset.mem_filter, Finset.mem_erase] at hd
      apply one_le_sum_w
      have := hS' p0 d
      rw [hd.2, hone d hd.1.1, h1, mul_zero, zero_add] at this
      omega
    have hbad : #((univ.erase d0).filter fun d => ¬ml D Cv d (pr d p0) = 0) ≤ 1 := by
      calc #((univ.erase d0).filter fun d => ¬ml D Cv d (pr d p0) = 0)
          ≤ #(univ.filter fun d => ¬ml D Cv d (pr d p0) = 0) :=
            card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        _ = ∑ d ∈ univ.filter (fun d => ¬ml D Cv d (pr d p0) = 0), 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ d ∈ univ.filter (fun d => ¬ml D Cv d (pr d p0) = 0), ml D Cv d (pr d p0) :=
            Finset.sum_le_sum fun d hd => by rw [Finset.mem_filter] at hd; omega
        _ ≤ ∑ d, ml D Cv d (pr d p0) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = 1 := by rw [hmusum, h1]
    have hZc := Finset.card_filter_add_card_filter_not (s := univ.erase d0)
      (fun d => ml D Cv d (pr d p0) = 0)
    rw [hcard_erase] at hZc
    have hsumZ : #((univ.erase d0).filter fun d => ml D Cv d (pr d p0) = 0) ≤
        ∑ d, ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) := by
      calc #((univ.erase d0).filter fun d => ml D Cv d (pr d p0) = 0)
          = ∑ d ∈ (univ.erase d0).filter (fun d => ml D Cv d (pr d p0) = 0), 1 :=
            Finset.card_eq_sum_ones _
        _ ≤ ∑ d ∈ (univ.erase d0).filter (fun d => ml D Cv d (pr d p0) = 0),
            ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) := Finset.sum_le_sum hZ
        _ ≤ _ := Finset.sum_le_sum_of_subset (fun d _ => Finset.mem_univ d)
    have h2 := hpen p0
    rw [h1] at h2
    have hw1 : w 1 = 1 := rfl
    omega
  -- Step 5: the lines of class d0 in the family are simple
  have hfam_le1 : ∀ c, ml D Cv d0 c ≤ 1 := by
    intro c
    by_contra h
    have hge : ∀ p ∈ fib d0 c, 2 ≤ mu D Cv p := fun p hp => le_trans (by omega) (ml_le_mu D Cv hp)
    have hsum := sum_w_add (fib d0 c) (mu D Cv) hge
    have h3 := hS d0 c
    rw [hfib, hAd] at *
    have : q * 2 ≤ q * ml D Cv d0 c := Nat.mul_le_mul_left _ (by omega)
    have := hELle d0 c
    omega
  have hodd_ex : ∀ c, ml D Cv d0 c = 0 → ∃ p0 ∈ fib d0 c, mu D Cv p0 % 2 = 1 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    have h1 : (∑ p ∈ fib d0 c, mu D Cv p) % 2 = 0 := by
      rw [Finset.sum_nat_mod, Finset.sum_eq_zero fun p hp => by have := hcon p hp; omega]
      exact Nat.zero_mod 2
    have h3 := hS d0 c
    rw [hc, hAd] at h3
    omega
  -- the pencil through an odd point of a class-d0 line outside the family
  have hpb : ∀ c, ml D Cv d0 c = 0 → ∀ p0 ∈ fib d0 c, mu D Cv p0 % 2 = 1 →
      mu D Cv p0 ≤ A + 1 ∧
        ∑ p ∈ fib d0 c, w (mu D Cv p) + mu D Cv p0 * (A + 1 - mu D Cv p0) +
          (q - mu D Cv p0) ≤ E := by
    intro c hc p0 hp0 hodd
    have hpc : pr d0 p0 = c := mem_fib.1 hp0
    obtain ⟨k, hk⟩ : ∃ k, mu D Cv p0 = k := ⟨_, rfl⟩
    rw [hk] at hodd ⊢
    have hE1 : E = ∑ p ∈ fib d0 c, w (mu D Cv p) +
        ∑ d ∈ univ.erase d0, ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) := by
      rw [hpen p0, ← Finset.add_sum_erase univ
        (fun d => ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p)) (Finset.mem_univ d0)]
      rw [hpc, ← add_assoc, Finset.add_sum_erase (fib d0 c) (fun p => w (mu D Cv p)) hp0]
    have hml01 : ∀ d ∈ univ.erase d0, ml D Cv d (pr d p0) ≤ 1 := fun d hd =>
      (ml_le_am D Cv d _).trans (hone d (Finset.ne_of_mem_erase hd)).le
    have hmlsum : ∑ d ∈ univ.erase d0, ml D Cv d (pr d p0) = k := by
      have := Finset.add_sum_erase univ (fun d => ml D Cv d (pr d p0)) (Finset.mem_univ d0)
      rw [hmusum, hpc, hc, zero_add, hk] at this
      exact this
    have hP1 : #((univ.erase d0).filter fun d => ml D Cv d (pr d p0) = 1) = k := by
      rw [← hmlsum, Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun d hd => by have := hml01 d hd; split_ifs with h <;> omega
    have hcardq1 : ∀ d, #((fib d (pr d p0)).erase p0) = q - 1 := fun d => by
      rw [Finset.card_erase_of_mem (mem_fib.2 rfl), hfib]
    have hon1 : ∀ d ∈ univ.erase d0, ml D Cv d (pr d p0) = 1 →
        ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) + k = A + 1 := by
      intro d hd h1
      have hge : ∀ p ∈ (fib d (pr d p0)).erase p0, 2 ≤ mu D Cv p := by
        intro p hp
        have := ml_le_mu D Cv (Finset.mem_of_mem_erase hp)
        have := hno1 p
        omega
      have hsum := sum_w_add _ (mu D Cv) hge
      rw [hcardq1] at hsum
      have h3 := hS' p0 d
      rw [h1, hone d (Finset.ne_of_mem_erase hd), hk] at h3
      have : 1 ≤ q := by omega
      omega
    have hon0 : ∀ d ∈ univ.erase d0, ml D Cv d (pr d p0) ≠ 1 →
        1 ≤ ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) := by
      intro d hd h0
      have h0' : ml D Cv d (pr d p0) = 0 := by have := hml01 d hd; omega
      apply one_le_sum_w
      have h3 := hS' p0 d
      rw [h0', hone d (Finset.ne_of_mem_erase hd), hk, mul_zero, zero_add] at h3
      omega
    have hsplit := Finset.sum_filter_add_sum_filter_not (univ.erase d0)
      (fun d => ml D Cv d (pr d p0) = 1)
      (fun d => ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p))
    have hP1sum : ∑ d ∈ (univ.erase d0).filter (fun d => ml D Cv d (pr d p0) = 1),
        ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) = k * (A + 1 - k) := by
      rw [Finset.sum_congr rfl fun d hd => (show ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p)
        = A + 1 - k by
          rw [Finset.mem_filter] at hd
          have := hon1 d hd.1 hd.2
          omega), Finset.sum_const, hP1, smul_eq_mul]
    have hP0sum : #((univ.erase d0).filter fun d => ¬ml D Cv d (pr d p0) = 1) ≤
        ∑ d ∈ (univ.erase d0).filter (fun d => ¬ml D Cv d (pr d p0) = 1),
          ∑ p ∈ (fib d (pr d p0)).erase p0, w (mu D Cv p) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun d hd => by
        rw [Finset.mem_filter] at hd
        exact hon0 d hd.1 hd.2
    have hcnt := Finset.card_filter_add_card_filter_not (s := univ.erase d0)
      (fun d => ml D Cv d (pr d p0) = 1)
    rw [hcard_erase, hP1] at hcnt
    have hkA : k ≤ A + 1 := by
      have hk1 : 1 ≤ k := by omega
      obtain ⟨d, hd⟩ : ((univ.erase d0).filter fun d => ml D Cv d (pr d p0) = 1).Nonempty := by
        rw [← Finset.card_pos, hP1]
        exact hk1
      rw [Finset.mem_filter] at hd
      have := hon1 d hd.1 hd.2
      omega
    refine ⟨hkA, ?_⟩
    omega
  have hcls : ∀ (P : F × F → Prop) [DecidablePred P],
      #(univ.filter P) = ∑ c, #((fib d0 c).filter P) := by
    intro P _
    simp only [Finset.card_filter]
    exact sum_class d0 _
  by_cases hm1 : m + 1 = 2 * q
  · refine ⟨hm1, ?_⟩
    have hex : ∃ c0, ml D Cv d0 c0 = 0 := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ _c : F, 1 ≤ ∑ c, ml D Cv d0 c :=
        Finset.sum_le_sum fun c _ => by have := hcon c; omega
      rw [sum_ml, Finset.sum_const, card_univ, hqd, smul_eq_mul, mul_one, hAd] at h1
      omega
    obtain ⟨c0, hc0⟩ := hex
    obtain ⟨p0, hp0, hk⟩ := hodd_ex c0 hc0
    obtain ⟨-, hb⟩ := hpb c0 hc0 p0 hp0 hk
    have hk3 : 3 ≤ mu D Cv p0 := by have := hno1 p0; omega
    have hw : w (mu D Cv p0) ≤ ∑ p ∈ fib d0 c0, w (mu D Cv p) :=
      Finset.single_le_sum (f := fun p => w (mu D Cv p)) (fun _ _ => Nat.zero_le _) hp0
    have := w_add_two (show 2 ≤ mu D Cv p0 by omega)
    omega
  · exfalso
    have hAq : A + 3 ≤ q := by omega
    have hi : ∀ c, ml D Cv d0 c = 0 → ∀ p0 ∈ fib d0 c, mu D Cv p0 % 2 = 1 →
        mu D Cv p0 = A + 1 := by
      intro c hc p0 hp0 hk
      obtain ⟨hle, hb⟩ := hpb c hc p0 hp0 hk
      by_contra hne
      have hk3 : 3 ≤ mu D Cv p0 := by have := hno1 p0; omega
      have hw : w (mu D Cv p0) ≤ ∑ p ∈ fib d0 c, w (mu D Cv p) :=
        Finset.single_le_sum (f := fun p => w (mu D Cv p)) (fun _ _ => Nat.zero_le _) hp0
      have := w_add_two (show 2 ≤ mu D Cv p0 by omega)
      have : mu D Cv p0 ≤ mu D Cv p0 * (A + 1 - mu D Cv p0) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hii : ∀ c, ml D Cv d0 c = 0 → A - 1 ≤ ∑ p ∈ fib d0 c, w (mu D Cv p) ∧
        ∑ p ∈ fib d0 c, w (mu D Cv p) + (q - (A + 1)) ≤ E := by
      intro c hc
      obtain ⟨p0, hp0, hk⟩ := hodd_ex c hc
      have hkA := hi c hc p0 hp0 hk
      obtain ⟨-, hb⟩ := hpb c hc p0 hp0 hk
      rw [hkA, Nat.sub_self, mul_zero, add_zero] at hb
      have hw : w (mu D Cv p0) ≤ ∑ p ∈ fib d0 c, w (mu D Cv p) :=
        Finset.single_le_sum (f := fun p => w (mu D Cv p)) (fun _ _ => Nat.zero_le _) hp0
      have := w_add_two (show 2 ≤ mu D Cv p0 by omega)
      exact ⟨by omega, hb⟩
    have hnz : #(univ.filter fun c => ¬ml D Cv d0 c = 0) ≤ A := by
      calc #(univ.filter fun c => ¬ml D Cv d0 c = 0)
          = ∑ c ∈ univ.filter (fun c => ¬ml D Cv d0 c = 0), 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ c ∈ univ.filter (fun c => ¬ml D Cv d0 c = 0), ml D Cv d0 c :=
            Finset.sum_le_sum fun c hc => by rw [Finset.mem_filter] at hc; omega
        _ ≤ ∑ c, ml D Cv d0 c := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = A := by rw [sum_ml, hAd]
    have hc2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset F))
      (fun c => ml D Cv d0 c = 0)
    rw [card_univ, hqd] at hc2
    have hEge : #(univ.filter fun c => ml D Cv d0 c = 0) * (A - 1) ≤ E := by
      rw [hEL d0]
      calc #(univ.filter fun c => ml D Cv d0 c = 0) * (A - 1)
          = ∑ c ∈ univ.filter (fun c => ml D Cv d0 c = 0), (A - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ c ∈ univ.filter (fun c => ml D Cv d0 c = 0), ∑ p ∈ fib d0 c, w (mu D Cv p) :=
            Finset.sum_le_sum fun c hc => (hii c (Finset.mem_filter.1 hc).2).1
        _ ≤ ∑ c, ∑ p ∈ fib d0 c, w (mu D Cv p) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hEge2 : (q - A) * (A - 1) ≤ E :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hEge
    by_cases hA4 : 4 ≤ A
    · have : q ≤ (q - A) * (A - 1) := by
        obtain ⟨u, hu⟩ : ∃ u, q - A = 3 + u := ⟨q - A - 3, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, A - 1 = 3 + v := ⟨A - 4, by omega⟩
        rw [hu, hv]
        have : q = A + 3 + u := by omega
        have : A = 4 + v := by omega
        subst this
        nlinarith
      omega
    · have hA2' : A = 2 := by omega
      subst hA2'
      -- a non-family line of class d0 has exactly one point of multiplicity 3, the others 0 or 2
      have hiv : ∀ c, ml D Cv d0 c = 0 → (∀ p ∈ fib d0 c, mu D Cv p ≤ 3) ∧
          #((fib d0 c).filter fun p => mu D Cv p = 3) = 1 := by
        intro c hc
        obtain ⟨hlo, hle⟩ := hii c hc
        have hEL2 : ∑ p ∈ fib d0 c, w (mu D Cv p) ≤ 2 := by omega
        obtain ⟨p1, hp1, hk1⟩ := hodd_ex c hc
        have hm1' : mu D Cv p1 = 3 := hi c hc p1 hp1 hk1
        have hle3 : ∀ p ∈ fib d0 c, mu D Cv p ≤ 3 := by
          intro p hp
          by_contra h4
          have hne : p1 ≠ p := fun h => by rw [h] at hm1'; omega
          have hsub : ({p1, p} : Finset (F × F)) ⊆ fib d0 c := by
            intro x hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hp1
            · exact hp
          have h2 := Finset.sum_le_sum_of_subset (f := fun p => w (mu D Cv p)) hsub
          rw [Finset.sum_pair hne] at h2
          have := w_add_two (show 2 ≤ mu D Cv p by omega)
          have : w (mu D Cv p1) = 1 := by rw [hm1']; rfl
          omega
        refine ⟨hle3, ?_⟩
        have hfilt : (fib d0 c).filter (fun p => mu D Cv p % 2 = 1) =
            (fib d0 c).filter (fun p => mu D Cv p = 3) := by
          refine Finset.filter_congr fun p hp => ⟨fun h => hi c hc p hp h, fun h => by rw [h]⟩
        have hpar := sum_mod_two (fib d0 c) (mu D Cv)
        rw [hfilt] at hpar
        have h3 := hS d0 c
        rw [hc, hAd] at h3
        have hcnt : #((fib d0 c).filter fun p => mu D Cv p = 3) ≤
            ∑ p ∈ fib d0 c, w (mu D Cv p) := by
          calc #((fib d0 c).filter fun p => mu D Cv p = 3)
              = ∑ p ∈ (fib d0 c).filter (fun p => mu D Cv p = 3), w (mu D Cv p) := by
                rw [Finset.card_eq_sum_ones]
                exact Finset.sum_congr rfl fun p hp => by
                  rw [(Finset.mem_filter.1 hp).2]
                  rfl
            _ ≤ ∑ p ∈ fib d0 c, w (mu D Cv p) :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        omega
      -- the family lines of class d0 carry only multiplicity 2
      have hv : ∀ c, ml D Cv d0 c = 1 → ∀ p ∈ fib d0 c, mu D Cv p = 2 := by
        intro c hc
        have hge : ∀ p ∈ fib d0 c, 2 ≤ mu D Cv p := fun p hp => by
          have := ml_le_mu D Cv hp
          have := hno1 p
          omega
        have hsum := sum_w_add (fib d0 c) (mu D Cv) hge
        have h3 := hS d0 c
        rw [hc, hAd, hfib] at *
        have h0 : ∑ p ∈ fib d0 c, w (mu D Cv p) = 0 := by omega
        intro p hp
        have := w_eq_zero ((Finset.sum_eq_zero_iff.1 h0) p hp)
        have := hge p hp
        omega
      have hle3 : ∀ p, mu D Cv p ≤ 3 := by
        intro p
        have hp : p ∈ fib d0 (pr d0 p) := mem_fib.2 rfl
        rcases (show ml D Cv d0 (pr d0 p) = 0 ∨ ml D Cv d0 (pr d0 p) = 1 by
          have := hfam_le1 (pr d0 p); omega) with h | h
        · exact (hiv _ h).1 p hp
        · rw [hv _ h p hp]
          omega
      -- the points of multiplicity 3: one on each of the q - 2 non-family lines of class d0
      have hT : #(univ.filter fun p => mu D Cv p = 3) + 2 = q := by
        rw [hcls]
        have h1 : ∀ c, #((fib d0 c).filter fun p => mu D Cv p = 3) =
            if ml D Cv d0 c = 0 then 1 else 0 := by
          intro c
          split_ifs with h
          · exact (hiv c h).2
          · have h' : ml D Cv d0 c = 1 := by have := hfam_le1 c; omega
            refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p hp h3 => ?_)
            rw [hv c h' p hp] at h3
            omega
        rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.card_filter]
        have h2 : #(univ.filter fun c => ¬ml D Cv d0 c = 0) = 2 := by
          have hs : ∑ c, ml D Cv d0 c = 2 := by rw [sum_ml, hAd]
          rw [Finset.card_filter]
          rw [← hs]
          exact Finset.sum_congr rfl fun c _ => by
            have := hfam_le1 c
            split_ifs with h <;> omega
        omega
      -- every line of another class carries exactly one point of multiplicity 3
      have hviii : ∀ i, #((univ.filter fun p => mu D Cv p = 3).filter
          fun p => pr (D i) p = Cv i) = if D i = d0 then 0 else 1 := by
        intro i
        have he : (univ.filter fun p => mu D Cv p = 3).filter (fun p => pr (D i) p = Cv i) =
            (fib (D i) (Cv i)).filter fun p => mu D Cv p = 3 := by
          refine Finset.ext fun p => ?_
          simp only [Finset.mem_filter, mem_fib, Finset.mem_univ, true_and]
          exact and_comm
        rw [he]
        have hmi : 1 ≤ ml D Cv (D i) (Cv i) :=
          Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, rfl⟩⟩
        split_ifs with hD
        · have h1 : ml D Cv d0 (Cv i) = 1 := by
            have := hfam_le1 (Cv i)
            rw [hD] at hmi
            omega
          refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun p hp h3 => ?_)
          rw [hD] at hp
          rw [hv _ h1 p hp] at h3
          omega
        · have h1 : ml D Cv (D i) (Cv i) = 1 := by
            have := (ml_le_am D Cv (D i) (Cv i)).trans (hone (D i) hD).le
            omega
          have h3 := hS (D i) (Cv i)
          rw [h1, hone (D i) hD] at h3
          have hval : ∀ p ∈ fib (D i) (Cv i), mu D Cv p = 2 + if mu D Cv p = 3 then 1 else 0 := by
            intro p hp
            have := ml_le_mu D Cv hp
            have := hno1 p
            have := hle3 p
            split_ifs <;> omega
          rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const, hfib,
            ← Finset.card_filter, smul_eq_mul] at h3
          omega
      have hix := dc (univ.filter fun p => mu D Cv p = 3) (fun p i => pr (D i) p = Cv i)
      have hlhs : ∑ p ∈ univ.filter (fun p => mu D Cv p = 3),
          #(univ.filter fun i => pr (D i) p = Cv i) =
            3 * #(univ.filter fun p => mu D Cv p = 3) := by
        calc ∑ p ∈ univ.filter (fun p => mu D Cv p = 3), #(univ.filter fun i => pr (D i) p = Cv i)
            = ∑ _p ∈ univ.filter (fun p => mu D Cv p = 3), 3 :=
              Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2
          _ = 3 * #(univ.filter fun p => mu D Cv p = 3) := by
              rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hite : ∑ i, (if D i = d0 then 0 else 1) = #(univ.filter fun i => D i ≠ d0) := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun i _ => by by_cases h : D i = d0 <;> simp [h]
      rw [hlhs, Finset.sum_congr rfl fun i _ => hviii i, hite] at hix
      have h4 := compl_am D d0
      rw [hAd, hmd] at h4
      omega

end PlaneA

section PlaneCount

variable {I : Type} [Fintype I] (D : I → Option F) (Cv : I → F)

/-- **Theorem A, plane count.** `2 N₂ + q ≤ m q + 2` for `q < m ≤ 2q - 1`, both odd, and
`2 N₂ + q ≤ m q` when moreover `m ≤ 2q - 3`. -/
theorem plane_count (hq : Odd (Fintype.card F)) (hm : Odd (Fintype.card I))
    (hqm : Fintype.card F < Fintype.card I) (hm2 : Fintype.card I + 1 ≤ 2 * Fintype.card F) :
    2 * #(univ.filter fun p => 2 ≤ mu D Cv p) + Fintype.card F ≤
        Fintype.card I * Fintype.card F + 2 ∧
      (Fintype.card I + 3 ≤ 2 * Fintype.card F →
        2 * #(univ.filter fun p => 2 ≤ mu D Cv p) + Fintype.card F ≤
          Fintype.card I * Fintype.card F) := by
  have h1 := sum_mu_split D Cv
  rw [sum_mu] at h1
  by_cases hE : ∑ p, w (mu D Cv p) < Fintype.card F
  · obtain ⟨h2, h3⟩ := plane_A D Cv hq hm hqm hm2 hE
    exact ⟨by omega, fun h => by omega⟩
  · exact ⟨by omega, fun _ => by omega⟩

/-- **Theorem B, plane.** If `3r > 2m`, the points on at least `r` of `m` lines are collinear,
so there are at most `q` of them. -/
theorem plane_B (r : ℕ) (h : 2 * Fintype.card I < 3 * r) :
    #(univ.filter fun p => r ≤ mu D Cv p) ≤ Fintype.card F := by
  by_cases hex : ∃ p1 p2, p1 ≠ p2 ∧ r ≤ mu D Cv p1 ∧ r ≤ mu D Cv p2
  · obtain ⟨p1, p2, hne, h1, h2⟩ := hex
    have hsub : univ.filter (fun p => r ≤ mu D Cv p) ⊆ fib (dirOf (p2 - p1)) (pr (dirOf (p2 - p1)) p1) := by
      intro p3 hp3
      rw [Finset.mem_filter] at hp3
      rw [mem_fib]
      by_contra hn
      have hv : p2 - p1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      have key : ∀ i, (if pr (D i) p1 = Cv i then 1 else 0) + (if pr (D i) p2 = Cv i then 1 else 0) +
          (if pr (D i) p3 = Cv i then 1 else 0) ≤ 2 := by
        intro i
        by_cases a1 : pr (D i) p1 = Cv i
        · by_cases a2 : pr (D i) p2 = Cv i
          · have hd : D i = dirOf (p2 - p1) := by
              rw [← pr_eq_zero_iff hv, ← pr_sub, a1, a2, sub_self]
            have a3 : ¬pr (D i) p3 = Cv i := by
              rw [hd, ← a1, hd]
              exact hn
            simp [a1, a2, a3]
          · by_cases a3 : pr (D i) p3 = Cv i <;> simp [a1, a2, a3]
        · by_cases a2 : pr (D i) p2 = Cv i <;> by_cases a3 : pr (D i) p3 = Cv i <;> simp [a1, a2, a3]
      have hsum : mu D Cv p1 + mu D Cv p2 + mu D Cv p3 ≤ 2 * Fintype.card I := by
        simp only [mu, Finset.card_filter]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        calc _ ≤ ∑ _i : I, 2 := Finset.sum_le_sum fun i _ => key i
          _ = 2 * Fintype.card I := by rw [Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
      omega
    exact (card_le_card hsub).trans (card_fib _ _).le
  · push Not at hex
    refine (Finset.card_le_one.2 fun p1 hp1 p2 hp2 => ?_).trans Fintype.card_pos
    by_contra hne
    exact absurd (Finset.mem_filter.1 hp2).2 (not_le.2 (hex p1 p2 hne (Finset.mem_filter.1 hp1).2))

end PlaneCount

/-! ### From hyperplanes of `F^ℓ` to lines of planes -/

/-- Every line `α x + β y = γ` with `(α, β) ≠ 0` is a fibre `pr d = c`. -/
theorem canon (α β γ : F) (h : α ≠ 0 ∨ β ≠ 0) :
    ∃ d c, ∀ p : F × F, (α * p.1 + β * p.2 = γ ↔ pr d p = c) := by
  by_cases hβ : β = 0
  · have hα : α ≠ 0 := h.resolve_right (not_not.2 hβ)
    refine ⟨none, γ / α, fun p => ?_⟩
    rw [pr_none, eq_div_iff hα, hβ, zero_mul, add_zero, mul_comm]
  · refine ⟨some (-α / β), γ / β, fun p => ?_⟩
    have key : (p.2 - -α / β * p.1) * β = α * p.1 + β * p.2 := by
      field_simp
      ring
    rw [pr_some, eq_div_iff hβ, key]

omit [DecidableEq F] in
/-- Summing over all translates of a plane spanned by `u`, `v` counts every point `q²` times. -/
theorem slice2 {ℓ : ℕ} (P : (Fin ℓ → F) → Prop) [DecidablePred P] (u v : Fin ℓ → F) :
    ∑ z : Fin ℓ → F, #(univ.filter fun xy : F × F => P (z + xy.1 • u + xy.2 • v)) =
      Fintype.card F ^ 2 * #(univ.filter P) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have h : ∀ xy : F × F, (∑ z : Fin ℓ → F, if P (z + xy.1 • u + xy.2 • v) then 1 else 0) =
      ∑ z : Fin ℓ → F, if P z then 1 else 0 := fun xy =>
    Fintype.sum_equiv (Equiv.addRight (xy.1 • u + xy.2 • v)) _ _ (fun z => by simp [add_assoc])
  rw [Finset.sum_congr rfl fun xy _ => h xy, Finset.sum_const, card_univ, Fintype.card_prod,
    smul_eq_mul, sq]

/-- **Fibre reduction.** If `u`, `v` see every normal, the count in `F^ℓ` is at most `q^(ℓ-2)` times
the largest count of a family of lines of the plane. -/
theorem fibre_bound {I : Type} [Fintype I] {ℓ r X : ℕ} (a : I → Fin ℓ → F) (b : I → F)
    (u v : Fin ℓ → F) (huv : ∀ i, a i ⬝ᵥ u ≠ 0 ∨ a i ⬝ᵥ v ≠ 0)
    (hX : ∀ (D : I → Option F) (Cv : I → F), #(univ.filter fun p => r ≤ mu D Cv p) ≤ X) :
    #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) *
      Fintype.card F ^ 2 ≤ X * Fintype.card F ^ ℓ := by
  rw [mul_comm, ← slice2]
  calc ∑ z : Fin ℓ → F, #(univ.filter fun xy : F × F =>
        r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + xy.1 • u + xy.2 • v) = b i))
      ≤ ∑ _z : Fin ℓ → F, X := Finset.sum_le_sum fun z _ => ?_
    _ = X * Fintype.card F ^ ℓ := by
        rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hc : ∀ i, ∃ d c, ∀ p : F × F, ((a i ⬝ᵥ u) * p.1 + (a i ⬝ᵥ v) * p.2 = b i - a i ⬝ᵥ z ↔
      pr d p = c) := fun i => canon _ _ _ (huv i)
  choose D Cv hDC using hc
  refine le_trans (le_of_eq ?_) (hX D Cv)
  congr 1
  refine Finset.filter_congr fun p _ => ?_
  have : ∀ i, (a i ⬝ᵥ (z + p.1 • u + p.2 • v) = b i ↔ pr (D i) p = Cv i) := by
    intro i
    rw [← hDC i, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    constructor <;> intro h <;> linear_combination h
  simp only [mu, this]

/-- Two directions seeing every nonzero normal exist when there are fewer than `q²` normals. -/
theorem exists_uv {I : Type} [Fintype I] {ℓ : ℕ} (a : I → Fin ℓ → F) (ha : ∀ i, a i ≠ 0)
    (hI : Fintype.card I < Fintype.card F ^ 2) :
    ∃ u v : Fin ℓ → F, ∀ i, a i ⬝ᵥ u ≠ 0 ∨ a i ⬝ᵥ v ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hH : ∀ i, Fintype.card F * #(univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = 0) =
      Fintype.card F ^ ℓ := fun i => B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.card_hyperplane ℓ (a i) 0 (ha i)
  have hcov : (univ : Finset ((Fin ℓ → F) × (Fin ℓ → F))) ⊆
      univ.biUnion fun i => (univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = 0) ×ˢ
        (univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = 0) := by
    intro uv _
    obtain ⟨i, hi⟩ := hcon uv.1 uv.2
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.2⟩⟩⟩
  have h1 := (card_le_card hcov).trans card_biUnion_le
  simp only [Finset.card_product, card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin] at h1
  have h2 : (Fintype.card F ^ ℓ * Fintype.card F ^ ℓ) * Fintype.card F ^ 2 ≤
      Fintype.card I * (Fintype.card F ^ ℓ * Fintype.card F ^ ℓ) := by
    calc (Fintype.card F ^ ℓ * Fintype.card F ^ ℓ) * Fintype.card F ^ 2
        ≤ (∑ i, #(univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = 0) *
            #(univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = 0)) * Fintype.card F ^ 2 :=
          Nat.mul_le_mul_right _ h1
      _ = ∑ _i : I, Fintype.card F ^ ℓ * Fintype.card F ^ ℓ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hH i]
          ring
      _ = Fintype.card I * (Fintype.card F ^ ℓ * Fintype.card F ^ ℓ) := by
          rw [Finset.sum_const, card_univ, smul_eq_mul]
  have hpos : 0 < Fintype.card F ^ ℓ * Fintype.card F ^ ℓ :=
    Nat.mul_pos (pow_pos Fintype.card_pos ℓ) (pow_pos Fintype.card_pos ℓ)
  rw [mul_comm (Fintype.card I)] at h2
  have := Nat.le_of_mul_le_mul_left h2 hpos
  omega

omit [DecidableEq F] in
/-- In the plane the two coordinate directions see every nonzero normal. -/
theorem exists_uv_two (a : I → Fin 2 → F) (ha : ∀ i, a i ≠ 0) :
    ∃ u v : Fin 2 → F, ∀ i, a i ⬝ᵥ u ≠ 0 ∨ a i ⬝ᵥ v ≠ 0 := by
  refine ⟨Pi.single 0 1, Pi.single 1 1, fun i => ?_⟩
  by_contra h
  push Not at h
  rw [dotProduct_single, dotProduct_single, mul_one, mul_one] at h
  exact ha i (funext fun k => by fin_cases k <;> simp [h.1, h.2])

/-- In a plane, all but `q - 1` of the `q²` points avoid the punctured line `x = c, y ≠ c'`. -/
theorem card_not_punct (c c' : F) :
    #(univ.filter fun xy : F × F => xy.1 ≠ c ∨ (xy.1 = c ∧ xy.2 = c')) =
      Fintype.card F ^ 2 - Fintype.card F + 1 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (F × F)))
    (fun xy : F × F => xy.1 ≠ c ∨ (xy.1 = c ∧ xy.2 = c'))
  have h2 := Finset.card_filter_add_card_filter_not (s := fib none c)
    (fun xy : F × F => xy.2 = c')
  have h3 : (fib none c).filter (fun xy : F × F => xy.2 = c') =
      univ.filter fun p : F × F => pr none p = c ∧ pr (some 0) p = c' := by
    refine Finset.ext fun p => ?_
    simp only [Finset.mem_filter, mem_fib, Finset.mem_univ, true_and, pr_none, pr_some, zero_mul,
      sub_zero]
  have h4 : (univ.filter fun xy : F × F => ¬(xy.1 ≠ c ∨ (xy.1 = c ∧ xy.2 = c'))) =
      (fib none c).filter (fun xy : F × F => ¬xy.2 = c') := by
    refine Finset.ext fun p => ?_
    simp only [Finset.mem_filter, mem_fib, Finset.mem_univ, true_and, pr_none]
    constructor
    · intro h
      push Not at h
      exact ⟨h.1, h.2 h.1⟩
    · rintro ⟨h1, h2⟩ (h | h)
      · exact h h1
      · exact h2 h.2
  rw [h3, card_meet_none, card_fib] at h2
  rw [h4, card_univ, Fintype.card_prod] at h1
  have : Fintype.card F * Fintype.card F = Fintype.card F ^ 2 := (sq _).symm
  have : Fintype.card F ≤ Fintype.card F ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  omega

/-- **The extremal family at `m = 2q - 1`** (#3790's pencil at `r = 2`, counted exactly): the `q`
hyperplanes `z₁ = s z₀` and the `q - 1` hyperplanes `z₀ = c ≠ 0` put `(q² - q + 1) q^(ℓ-2)`
points on at least two of them. -/
theorem pencil2 (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (m : ℕ) (hm : m + 1 = 2 * Fintype.card F) :
    ∃ (a : Fin m → Fin ℓ → F) (b : Fin m → F), (∀ i, a i ≠ 0) ∧
      (Fintype.card F ^ 2 - Fintype.card F + 1) * Fintype.card F ^ ℓ ≤
        #(univ.filter fun z : Fin ℓ → F => 2 ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) *
          Fintype.card F ^ 2 := by
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  let k0 : Fin ℓ := ⟨0, by omega⟩
  let k1 : Fin ℓ := ⟨1, by omega⟩
  have hk : k1 ≠ k0 := fun h => by simpa [k0, k1] using congrArg Fin.val h
  let e0 : Fin ℓ → F := Pi.single k0 1
  let e1 : Fin ℓ → F := Pi.single k1 1
  let aJ : F ⊕ Fˣ → Fin ℓ → F := Sum.elim (fun s => e1 - s • e0) (fun _ => e0)
  let bJ : F ⊕ Fˣ → F := Sum.elim (fun _ => 0) (fun c => (c : F))
  have hdl : ∀ (s : F) (z : Fin ℓ → F), aJ (Sum.inl s) ⬝ᵥ z = z k1 - s * z k0 := by
    intro s z
    simp only [aJ, e0, e1, Sum.elim_inl, sub_dotProduct, smul_dotProduct, single_dotProduct,
      one_mul, smul_eq_mul]
  have hdr : ∀ (c : Fˣ) (z : Fin ℓ → F), aJ (Sum.inr c) ⬝ᵥ z = z k0 := by
    intro c z
    simp only [aJ, e0, Sum.elim_inr, single_dotProduct, one_mul]
  have hcardJ : Fintype.card (F ⊕ Fˣ) = m := by
    rw [Fintype.card_sum, Fintype.card_units]
    omega
  let σ : Fin m ≃ F ⊕ Fˣ := (Fintype.equivFinOfCardEq hcardJ).symm
  refine ⟨fun i => aJ (σ i), fun i => bJ (σ i), fun i h => ?_, ?_⟩
  · simp only at h
    rcases hσ : σ i with s | c
    · rw [hσ] at h
      have h1 := congrFun h k1
      simp [aJ, e0, e1, hk] at h1
    · rw [hσ] at h
      have h1 := congrFun h k0
      simp [aJ, e0] at h1
  · have hre := B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.cnt_reindex σ ℓ 2 aJ bJ
    show _ ≤ B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.cnt ℓ 2 (fun i => aJ (σ i)) (fun i => bJ (σ i)) * _
    rw [hre]
    let Q : (Fin ℓ → F) → Prop := fun z => z k0 ≠ 0 ∨ (z k0 = 0 ∧ z k1 = 0)
    have hsub : univ.filter Q ⊆
        univ.filter fun z : Fin ℓ → F => 2 ≤ #(univ.filter fun j => aJ j ⬝ᵥ z = bJ j) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, Finset.one_lt_card.2 ?_⟩
      rcases hz.2 with h0 | ⟨h0, h1⟩
      · refine ⟨Sum.inl (z k1 / z k0), ?_, Sum.inr (Units.mk0 (z k0) h0), ?_, Sum.inl_ne_inr⟩
        · rw [Finset.mem_filter, hdl]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [bJ, Sum.elim_inl]
          field_simp
          ring
        · rw [Finset.mem_filter, hdr]
          exact ⟨Finset.mem_univ _, rfl⟩
      · refine ⟨Sum.inl 0, ?_, Sum.inl 1, ?_, fun h => zero_ne_one (Sum.inl_injective h)⟩
        · rw [Finset.mem_filter, hdl, h0, h1]
          simp [bJ]
        · rw [Finset.mem_filter, hdl, h0, h1]
          simp [bJ]
    have hv0 : ∀ (z : Fin ℓ → F) (xy : F × F), (z + xy.1 • e0 + xy.2 • e1) k0 = xy.1 + z k0 := by
      intro z xy
      simp [e0, e1, hk.symm, add_comm]
    have hv1 : ∀ (z : Fin ℓ → F) (xy : F × F), (z + xy.1 • e0 + xy.2 • e1) k1 = xy.2 + z k1 := by
      intro z xy
      simp [e0, e1, hk, add_comm]
    have hinner : ∀ z : Fin ℓ → F, #(univ.filter fun xy : F × F => Q (z + xy.1 • e0 + xy.2 • e1)) =
        Fintype.card F ^ 2 - Fintype.card F + 1 := by
      intro z
      rw [← card_not_punct (-z k0) (-z k1)]
      congr 1
      refine Finset.filter_congr fun xy _ => ?_
      simp only [Q, hv0, hv1]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl fun h' => h (by rw [h']; ring)
        · exact Or.inr ⟨by linear_combination h1, by linear_combination h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl fun h' => h (by linear_combination h')
        · exact Or.inr ⟨by rw [h1]; ring, by rw [h2]; ring⟩
    have hQ := slice2 Q e0 e1
    rw [Finset.sum_congr rfl fun z _ => hinner z, Finset.sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul] at hQ
    calc (Fintype.card F ^ 2 - Fintype.card F + 1) * Fintype.card F ^ ℓ
        = #(univ.filter Q) * Fintype.card F ^ 2 := by rw [mul_comm, hQ, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card hsub)

/-- Directions for the fibre reduction: in the plane, or with fewer than `q²` hyperplanes. -/
theorem exists_uv' {I : Type} [Fintype I] {ℓ : ℕ} (a : I → Fin ℓ → F) (ha : ∀ i, a i ≠ 0)
    (h : ℓ = 2 ∨ Fintype.card I < Fintype.card F ^ 2) :
    ∃ u v : Fin ℓ → F, ∀ i, a i ⬝ᵥ u ≠ 0 ∨ a i ⬝ᵥ v ≠ 0 := by
  rcases h with rfl | h
  · exact exists_uv_two a ha
  · exact exists_uv a ha h

/-! ### Main theorem -/

open B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong in
/-- **Odd fields: the exact threshold of affine-space correlated agreement at proximity loss one.**
Setting of #3790 (`AffineLossLong.result`), `ε = caError (AffineSpaceGenerator F ℓ) C δ_fld δ_int`,
`q = |F|`, `K/q` the value of #3158 with `K = min(⌊(t+1)/(t+1-e)⌋, q)`.
1. Odd `q`, `e = t - 1`, `t + 1 ≤ 2q - 2`: `ε = K/q`.
2. Odd `q`, `e = t - 1`, `t + 1 = 2q - 1`, `ℓ ≥ 2`: `ε = (q² - q + 1)/q²` (and `K/q = (q-1)/q`).
3. `t + 1 > 3e`, and `ℓ ≤ 2` or `t + 1 < q²`: `ε = 1/q`. -/
theorem result {ι : Type} [Fintype ι] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (δf δi : NNReal) (ℓ : ℕ) (C : LinearCode ι F) (e t q : ℕ) (ε : ENNReal)
    (he : e = ⌊(δf : ℝ) * Fintype.card ι⌋₊) (ht : t = ⌊(δi : ℝ) * Fintype.card ι⌋₊)
    (hq : q = Fintype.card F)
    (hε : ε = caError (AffineSpaceGenerator F ℓ) (C : Set (ι → F)) δf δi)
    (hℓ : 1 ≤ ℓ) (hlt : e < t)
    (hd : (ℓ + 2) * e < Code.dist (C : Set (ι → F)))
    (hd2 : 2 * t + 2 ≤ Code.dist (C : Set (ι → F))) :
    (Odd q → e + 1 = t → t + 3 ≤ 2 * q →
      ε = ((min ((t + 1) / (t + 1 - e)) q : ℕ) : ENNReal) / q) ∧
    (Odd q → e + 1 = t → t + 2 = 2 * q → 2 ≤ ℓ →
      ε = ((q ^ 2 - q + 1 : ℕ) : ENNReal) / ((q ^ 2 : ℕ) : ENNReal)) ∧
    (3 * e < t + 1 → (ℓ ≤ 2 ∨ t + 1 < q ^ 2) → ε = 1 / (q : ENNReal)) := by
  have R := B_11375dfbd13609e07352a7decb8cd29112f8e0274d375aefad33797f3567ad89.AffineLossLong.result δf δi ℓ C e t q ε he ht hq hε hℓ hlt hd hd2
  refine And.right (And.intro R ?_)
  obtain ⟨h1, h2, -, h4, -, -⟩ := R
  have hqF : Fintype.card F = q := hq.symm
  have hqpos : 0 < q := hqF ▸ Fintype.card_pos
  have hq2 : 2 ≤ q := hqF ▸ Fintype.one_lt_card
  refine ⟨?_, ?_, ?_⟩
  · -- Theorem A, part 1: #3158's value up to t + 1 = 2q - 2
    intro hqo he1 htq
    have hr : t + 1 - e = 2 := by omega
    by_cases hcase : ℓ = 1 ∨ t + 1 ≤ q ∨ (t + 1 - e) ∣ (t + 1)
    · exact h4 hcase
    push Not at hcase
    obtain ⟨hl1, hqt, hndiv⟩ := hcase
    rw [hr] at hndiv h1 h2 ⊢
    have hK : min ((t + 1) / 2) q = (t + 1) / 2 := min_eq_left (by omega)
    rw [hK] at h2 ⊢
    refine le_antisymm ?_ h2
    rw [h1]
    refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => ?_
    rw [← Nat.cast_pow]
    refine nat_div_le _ _ _ _ (pow_pos hqpos ℓ) hqpos ?_
    have hq3 : 3 ≤ q := by
      have := Nat.odd_iff.1 hqo
      omega
    obtain ⟨k, hk⟩ : ∃ k, t + 1 = 2 * k + 1 := ⟨(t + 1) / 2, by omega⟩
    have hk2 : (t + 1) / 2 = k := by omega
    rw [hk2]
    obtain ⟨u, v, huv⟩ := exists_uv' a ha (Or.inr (by rw [Fintype.card_fin, hqF]; nlinarith))
    have hfb := fibre_bound (r := 2) (X := k * q) a b u v huv (fun D Cv => by
      have hc := (plane_count D Cv (hqF ▸ hqo) (by rw [Fintype.card_fin]; exact Nat.odd_iff.2 (by omega))
        (by rw [Fintype.card_fin, hqF]; omega) (by rw [Fintype.card_fin, hqF]; omega)).2
        (by rw [Fintype.card_fin, hqF]; omega)
      rw [Fintype.card_fin, hqF] at hc
      have : (t + 1) * q = 2 * (k * q) + q := by rw [hk]; ring
      omega)
    rw [hqF] at hfb
    refine Nat.le_of_mul_le_mul_right (a := _ * q) ?_ hqpos
    calc _ = _ * q ^ 2 := by ring
      _ ≤ k * q * q ^ ℓ := hfb
      _ = _ := by ring
  · -- Theorem A, part 2: the exact value at t + 1 = 2q - 1
    intro hqo he1 htq hl2
    have hr : t + 1 - e = 2 := by omega
    rw [hr] at h1
    refine le_antisymm ?_ ?_
    · rw [h1]
      refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => ?_
      rw [← Nat.cast_pow]
      refine nat_div_le _ _ _ _ (pow_pos hqpos ℓ) (pow_pos hqpos 2) ?_
      obtain ⟨u, v, huv⟩ := exists_uv' a ha (Or.inr (by rw [Fintype.card_fin, hqF]; nlinarith))
      have hfb := fibre_bound (r := 2) (X := q ^ 2 - q + 1) a b u v huv (fun D Cv => by
        have hc := (plane_count D Cv (hqF ▸ hqo)
          (by rw [Fintype.card_fin]; exact Nat.odd_iff.2 (by omega))
          (by rw [Fintype.card_fin, hqF]; omega) (by rw [Fintype.card_fin, hqF]; omega)).1
        rw [Fintype.card_fin, hqF] at hc
        have : (t + 1) * q + q = 2 * q ^ 2 := by
          rw [← add_one_mul, show t + 1 + 1 = 2 * q by omega, sq, mul_assoc]
        have : q ≤ q ^ 2 := by nlinarith
        omega)
      rw [hqF] at hfb
      exact hfb
    · obtain ⟨a, b, ha, hcnt⟩ := pencil2 (F := F) ℓ hl2 (t + 1) (by rw [hqF]; omega)
      rw [hqF] at hcnt
      rw [h1]
      refine le_trans ?_ (le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ha le_rfl)))
      rw [← Nat.cast_pow]
      exact nat_div_le _ _ _ _ (pow_pos hqpos 2) (pow_pos hqpos ℓ) hcnt
  · -- Theorem B: t + 1 > 3e
    intro h3e hcase
    have hK : min ((t + 1) / (t + 1 - e)) q = 1 := by
      have : (t + 1) / (t + 1 - e) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]
      exact min_eq_left (by omega)
    have hgoal : ε = ((min ((t + 1) / (t + 1 - e)) q : ℕ) : ENNReal) / q := by
      by_cases hl : ℓ = 1
      · exact h4 (Or.inl hl)
      refine le_antisymm ?_ h2
      rw [h1, hK]
      refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => ?_
      rw [← Nat.cast_pow]
      refine nat_div_le _ _ _ _ (pow_pos hqpos ℓ) hqpos ?_
      obtain ⟨u, v, huv⟩ := exists_uv' a ha (by
        rcases hcase with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by rw [Fintype.card_fin, hqF]; exact h))
      have hfb := fibre_bound (r := t + 1 - e) (X := q) a b u v huv (fun D Cv => by
        have := plane_B D Cv (t + 1 - e) (by rw [Fintype.card_fin]; omega)
        rwa [hqF] at this)
      rw [hqF] at hfb
      refine Nat.le_of_mul_le_mul_right (a := _ * q) ?_ hqpos
      calc _ = _ * q ^ 2 := by ring
        _ ≤ q * q ^ ℓ := hfb
        _ = _ := by ring
    rw [hgoal, hK, Nat.cast_one]

end OddLoss
