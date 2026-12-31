import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.EqualDegree
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Strip dichotomy (gates 84/86/88/89) -- proof complete, size over cap

Root: `Contribution.result`, the exact equal-degree MCA error in the cell
`t = 1`, `1 <= d < A <= n < d + s` left undetermined by credited #3361:
`1/q` if `2A <= n + d`, else `(q^2 - q + 1)/q^3`.  Both regimes exact,
including the gap `2e < m <= 3e` (`m = n - d`, `e = n - A`); no `m > 3e`
restriction.

Prior art (comments only, no dependency declared): #3361 (open cell +
`1/q` bound), #3284, bridge #3950 + columns, #3893, #3970, #4576;
Hankel/Prony technique prior art #228/#295.  No Hankel dependency.

Split (gate 89): Muse 4 owns the abstract locator/counting lemmas
(namespace `StripLocator`), the Hankel-minor locator construction
(namespace `StripConstruction`, `exists_locator`) and the locator
trichotomy (namespace `StripTrichotomy`, discharging
`LocatorConstruction` via the construction).  Muse 1 owns: root
statement, marked-line setup, reduction/counting
(`reduction_count`), induction/puncture assembly, attainment
witnesses (`witness_sets`), glue and final assembly.

All three former blockers are closed: compiles exit 0, 0 sorry,
`Contribution.result` axioms [propext, Classical.choice, Quot.sound].
SIZE BLOCKER: integrated source is ~114KB, far over the gate84
<=40KB cap; comment-trimmed it is still ~97KB.  Needs Claude
decision: declared-dependency split vs cap exception.
-/


/-!
Gate 89 (Muse 4 share): abstract locator / endpoint / counting lemmas for the
strip dichotomy upper bound, ArkLib@08dd9464.

This file is deliberately construction-free.  Muse 1's marked-line assembly
supplies a family `p x : F[X]` (for `x` in the domain `D`, `p x` is
`T ↦ L(T, x)`) satisfying the abstract locator properties

* (L1) `natDegree (p x) ≤ e` for every `x`;
* (L2) at a good finite point `T` (error support `E T` of size `e`),
  `x ∈ E T → (p x).eval T = 0`;
* (L3) at a bad finite point `T` (error support `< e`),
  `(p x).eval T = 0` for every `x`;
* (L4) endpoint cap: `x ∈ E g → natDegree (p x) ≤ e - 1`, where `E g` is the
  error support of the endpoint `g` at infinity, `|E g| = e`;
* (L5) `e < q` (in the strip regime `q ≥ n ≥ 2e + 2`).

The lemmas below derive, from (L1)–(L5) alone: the per-`x` inequality
`deg_good x + b ≤ cap x`, the double count, the `Z`-empty counting
contradiction, the endpoint coefficient facts behind (L4) (including
`Z ⊆ E g`), the exactly-one-support-`e`-point contradiction, and the
challenge-count arithmetic.  No census/verification content; compile-0 is
to be checked Muse 1-side (Muse 4 does not install/run fetched code).
-/

open Finset Polynomial

namespace StripLocator

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Root counting for one locator polynomial -/

/-- A finite set of roots of a nonzero polynomial has card at most its
`natDegree`. -/
lemma card_le_natDegree_of_forall_eval_eq_zero {p : F[X]} (hp : p ≠ 0)
    {S : Finset F} (hS : ∀ T ∈ S, p.eval T = 0) :
    S.card ≤ p.natDegree := by
  have hsub : S ⊆ p.roots.toFinset := by
    intro T hT
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hS T hT
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p))

/-- (L5) in action: a nonzero polynomial of `natDegree ≤ e < q` cannot vanish
at every finite point.  This is the exactly-one case: if every finite `T` is
bad, (L3) makes `p x` vanish everywhere, contradicting the nonzero leading
coefficient supplied by (L4) at some `x ∉ E g`. -/
lemma not_forall_eval_eq_zero {p : F[X]} (hp : p ≠ 0) {e : ℕ}
    (hdeg : p.natDegree ≤ e) (heq : e < Fintype.card F) :
    ¬ ∀ T : F, p.eval T = 0 := by
  intro hall
  have h := card_le_natDegree_of_forall_eval_eq_zero hp
    (S := Finset.univ) (fun T _ => hall T)
  rw [Finset.card_univ] at h
  omega

/-! ## The per-`x` inequality and the double count -/

/-- Clean per-`x` form (no set difference): the good points whose error
support contains `x`, together with all bad points, are distinct roots of
`p x`, so `deg_good x + b ≤ cap x`.  Here `cap x` is `e - 1` for `x ∈ E g`
and `e` otherwise; the hypothesis `hcap` packages (L1) and (L4). -/
lemma deg_good_add_b_le_cap {D Eg G B : Finset F} {E : F → Finset F}
    {p : F → F[X]} {e : ℕ} (hGB : Disjoint G B)
    (hgood : ∀ T ∈ G, ∀ x ∈ D, x ∈ E T → (p x).eval T = 0)
    (hbad : ∀ T ∈ B, ∀ x ∈ D, (p x).eval T = 0)
    {x : F} (hx : x ∈ D) (hp : p x ≠ 0)
    (hcap : (p x).natDegree ≤ if x ∈ Eg then e - 1 else e) :
    (G.filter (fun T => x ∈ E T)).card + B.card
      ≤ if x ∈ Eg then e - 1 else e := by
  have hdisj : Disjoint (G.filter (fun T => x ∈ E T)) B :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hGB
  have hcard : ((G.filter (fun T => x ∈ E T)) ∪ B).card
      = (G.filter (fun T => x ∈ E T)).card + B.card :=
    Finset.card_union_of_disjoint hdisj
  have hroots : ∀ T ∈ (G.filter (fun T => x ∈ E T)) ∪ B, (p x).eval T = 0 := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT | hT
    · exact hgood T (Finset.mem_filter.mp hT).1 x hx (Finset.mem_filter.mp hT).2
    · exact hbad T hT x hx
  have h := card_le_natDegree_of_forall_eval_eq_zero hp hroots
  rw [hcard] at h
  exact h.trans hcap

/-- Double counting of incidences `x ∈ E T` over `x ∈ D`, `T ∈ G`. -/
lemma double_count (D G : Finset F) (E : F → Finset F) :
    ∑ x ∈ D, (G.filter (fun T => x ∈ E T)).card
      = ∑ T ∈ G, (D.filter (fun x => x ∈ E T)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- If every good support `E T` lies in `D` and has size `e`, the incidence
sum is `|G| * e`.  Note `g` at infinity is excluded: this is the finite sum,
and the `-e` margin below comes from the `E g` cap, not from any finite
endpoint. -/
lemma sum_deg_good {D G : Finset F} {E : F → Finset F} {e : ℕ}
    (hE : ∀ T ∈ G, E T ⊆ D ∧ (E T).card = e) :
    ∑ x ∈ D, (G.filter (fun T => x ∈ E T)).card = G.card * e := by
  rw [double_count]
  calc ∑ T ∈ G, (D.filter (fun x => x ∈ E T)).card
      = ∑ _T ∈ G, e := by
        apply Finset.sum_congr rfl
        intro T hT
        have hsub : D.filter (fun x => x ∈ E T) = E T := by
          rw [Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hE T hT).1]
        rw [hsub, (hE T hT).2]
    _ = G.card * e := by rw [Finset.sum_const, smul_eq_mul]

/-- Sum of the caps: `∑ x ∈ D, cap x = n * e - e` when `E g ⊆ D`,
`|E g| = e`, `|D| = n`, `1 ≤ e`.  Stated additively to avoid nat
subtraction. -/
lemma sum_cap_add {D Eg : Finset F} {e n : ℕ} (he : 1 ≤ e)
    (hEgD : Eg ⊆ D) (hEg : Eg.card = e) (hD : D.card = n) :
    (∑ x ∈ D, (if x ∈ Eg then e - 1 else e)) + e = n * e := by
  have hpoint : ∀ x ∈ D,
      (if x ∈ Eg then e - 1 else e) + (if x ∈ Eg then 1 else 0) = e := by
    intro x _
    by_cases hx : x ∈ Eg <;> simp [hx] <;> omega
  have hsum := Finset.sum_congr rfl hpoint
  rw [Finset.sum_add_distrib, Finset.sum_const, hD, smul_eq_mul] at hsum
  have hind : ∑ x ∈ D, (if x ∈ Eg then (1 : ℕ) else 0) = e := by
    rw [← Finset.card_filter]
    have : D.filter (fun x => x ∈ Eg) = Eg := by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hEgD]
    rw [this, hEg]
  rw [hind] at hsum
  omega

/-- The `Z`-empty counting contradiction.  Assume every finite point is
close (good `G` or bad `B`, `|G| + |B| = q`), every good support has size
`e`, `Z` is empty (`p x ≠ 0` for `x ∈ D`), and the caps (L1)/(L4) hold.
Then summing `deg_good x + b ≤ cap x` gives
`(q - b) * e + n * b ≤ n * e - e`, i.e. `(q - n) * e + e + b * (n - e) ≤ 0`,
impossible when `1 ≤ e ≤ n ≤ q`.  Hence a full marked line forces
`Z ≠ ∅`, and the puncture induction applies. -/
theorem z_empty_contradiction {D Eg G B : Finset F} {E : F → Finset F}
    {p : F → F[X]} {e n q : ℕ}
    (he : 1 ≤ e) (hen : e ≤ n) (hnq : n ≤ q)
    (hD : D.card = n) (hEgD : Eg ⊆ D) (hEg : Eg.card = e)
    (hGB : Disjoint G B) (hGBcard : G.card + B.card = q)
    (hE : ∀ T ∈ G, E T ⊆ D ∧ (E T).card = e)
    (hp : ∀ x ∈ D, p x ≠ 0)
    (hcap : ∀ x ∈ D, (p x).natDegree ≤ if x ∈ Eg then e - 1 else e)
    (hgood : ∀ T ∈ G, ∀ x ∈ D, x ∈ E T → (p x).eval T = 0)
    (hbad : ∀ T ∈ B, ∀ x ∈ D, (p x).eval T = 0) :
    False := by
  have hper : ∀ x ∈ D, (G.filter (fun T => x ∈ E T)).card + B.card
      ≤ if x ∈ Eg then e - 1 else e :=
    fun x hx => deg_good_add_b_le_cap hGB hgood hbad hx (hp x hx) (hcap x hx)
  have hsumle := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib, Finset.sum_const, hD, smul_eq_mul,
    sum_deg_good hE] at hsumle
  have hcapSum := sum_cap_add he hEgD hEg hD
  -- Cast to ℤ and close with the exact margin identity.
  have h1nat : G.card * e + n * B.card + e ≤ n * e := by omega
  have h1 : (G.card : ℤ) * e + n * B.card + e ≤ n * e := by
    exact_mod_cast h1nat
  have hG : (G.card : ℤ) = q - B.card := by omega
  have hmargin : ((q : ℤ) - n) * e + e + B.card * (n - e) ≤ 0 := by
    rw [hG] at h1
    have : ((q : ℤ) - B.card) * e + n * B.card + e
        = n * e + (((q : ℤ) - n) * e + e + B.card * (n - e)) := by ring
    omega
  have hnq' : (n : ℤ) ≤ q := by exact_mod_cast hnq
  have hen' : (e : ℤ) ≤ n := by exact_mod_cast hen
  have ht1 : (0 : ℤ) ≤ ((q : ℤ) - n) * e :=
    mul_nonneg (sub_nonneg.mpr hnq') (by positivity)
  have ht2 : (0 : ℤ) ≤ (B.card : ℤ) * (n - e) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hen')
  have he' : (1 : ℤ) ≤ e := by exact_mod_cast he
  omega

/-! (Muse 4 pOf/endpoint section omitted here; it belongs to blocker (2).) -/

/-! ## Challenge-count arithmetic

The exceptional-challenge count is `q * I + (q - 1) * N1`, where `I ∈ {0,1}`
records whether `g` is marked-close and `N1 ≤ q` counts the marked-close
finite points `f + λg`.  The `q - 1` is the `(α, θ)` fibre size over each
`λ`.  Exceeding `q ^ 2 - q + 1` happens only for the full marked line
`I = 1`, `N1 = q`, giving exactly `q ^ 2`. -/

lemma challenge_count_le {q I N1 : ℕ} (hI : I ≤ 1)
    (hN1 : N1 ≤ q) (hnot : ¬ (I = 1 ∧ N1 = q)) :
    q * I + (q - 1) * N1 ≤ q ^ 2 - q + 1 := by
  cases q with
  | zero => omega
  | succ k =>
    have hid : (k + 1) ^ 2 = k * k + 2 * k + 1 := by ring
    interval_cases I
    · simp only [mul_zero, zero_add, Nat.add_sub_cancel]
      have h : k * N1 ≤ k * (k + 1) := Nat.mul_le_mul_left k hN1
      have h2 : k * (k + 1) = k * k + k := by ring
      omega
    · have hN1' : N1 ≤ k := by
        by_contra h
        push_neg at h
        exact hnot ⟨rfl, by omega⟩
      simp only [mul_one, Nat.add_sub_cancel]
      have h : k * N1 ≤ k * k := Nat.mul_le_mul_left k hN1'
      omega

lemma challenge_count_full {q : ℕ} :
    q * 1 + (q - 1) * q = q ^ 2 := by
  cases q with
  | zero => simp
  | succ k => simp only [Nat.add_sub_cancel, pow_two]; ring

end StripLocator

open Finset Polynomial Matrix

namespace StripConstruction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Syndrome weights and moments -/

/-- `omega = ∏_{y ∈ D} (X - C y)`. -/
noncomputable def omega (D : Finset F) : F[X] :=
  ∏ y ∈ D, (X - C y)

/-- Syndrome weight `c_x = 1 / omega'(x)`. -/
noncomputable def weight (D : Finset F) (x : F) : F :=
  ((derivative (omega D)).eval x)⁻¹

/-- Syndrome moment `s_j(w) = ∑_{x ∈ D} c_x * w x * x ^ j`. -/
noncomputable def moment (D : Finset F) (w : F → F) (j : ℕ) : F :=
  ∑ x ∈ D, weight D x * w x * x ^ j

lemma eval_derivative_omega {D : Finset F} {x : F} (hx : x ∈ D) :
    (derivative (omega D)).eval x = ∏ y ∈ D.erase x, (x - y) := by
  rw [omega, derivative_prod_finset, eval_finsetSum]
  rw [Finset.sum_eq_single x]
  · rw [eval_mul, derivative_X_sub_C, eval_one, mul_one, eval_prod]
    apply Finset.prod_congr rfl
    intro y _
    simp
  · intro y hy hyx
    rw [eval_mul, eval_prod]
    refine mul_eq_zero_of_left ?_ _
    refine Finset.prod_eq_zero (i := x) ?_ ?_
    · exact Finset.mem_erase.mpr ⟨Ne.symm hyx, hx⟩
    · simp
  · intro h
    exact absurd hx h

lemma weight_eq_inv_prod {D : Finset F} {x : F} (hx : x ∈ D) :
    weight D x = (∏ y ∈ D.erase x, (x - y))⁻¹ := by
  rw [weight, eval_derivative_omega hx]

lemma weight_ne_zero {D : Finset F} {x : F} (hx : x ∈ D) :
    weight D x ≠ 0 := by
  rw [weight_eq_inv_prod hx]
  refine inv_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
  intro y hy
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  exact sub_ne_zero.mpr (Ne.symm hyx)

/-! ## Lagrange basis and the fundamental sum -/

/-- Lagrange basis polynomial at `z ∈ D`:
`B_z = c_z * ∏_{y ∈ D.erase z} (X - C y)`, so `B_z(z) = 1`,
`B_z(x) = 0` for `x ∈ D`, `x ≠ z`, and the coefficient of
`X ^ (n - 1)` is `c_z`. -/
noncomputable def basis (D : Finset F) (z : F) : F[X] :=
  C (weight D z) * ∏ y ∈ D.erase z, (X - C y)

lemma eval_basis_self {D : Finset F} {z : F} (hz : z ∈ D) :
    (basis D z).eval z = 1 := by
  rw [basis, eval_mul, eval_C, eval_prod, weight_eq_inv_prod hz]
  simp only [eval_sub, eval_X, eval_C]
  rw [inv_mul_cancel₀]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro y hy
  have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
  exact sub_ne_zero.mpr (Ne.symm hyz)

lemma eval_basis_of_ne {D : Finset F} {z x : F} (hx : x ∈ D)
    (hxz : x ≠ z) : (basis D z).eval x = 0 := by
  rw [basis, eval_mul, eval_prod]
  refine mul_eq_zero_of_right _ ?_
  refine Finset.prod_eq_zero (i := x) ?_ ?_
  · exact Finset.mem_erase.mpr ⟨hxz, hx⟩
  · simp

lemma natDegree_basis_le {D : Finset F} {z : F} (hz : z ∈ D) :
    (basis D z).natDegree ≤ D.card - 1 := by
  refine (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  have hsum : ∑ y ∈ D.erase z, (X - C y : F[X]).natDegree
      = (D.erase z).card := by
    rw [Finset.sum_eq_card_nsmul (fun y _ => natDegree_X_sub_C y)]
    simp
  rw [hsum, Finset.card_erase_of_mem hz]

lemma coeff_basis_top {D : Finset F} {z : F} (hz : z ∈ D) :
    (basis D z).coeff (D.card - 1) = weight D z := by
  have hmonic : (∏ y ∈ D.erase z, (X - C y : F[X])).Monic :=
    monic_prod_of_monic _ _ (fun y _ => monic_X_sub_C y)
  have hdeg : (∏ y ∈ D.erase z, (X - C y : F[X])).natDegree
      = D.card - 1 := by
    rw [natDegree_prod _ _ (fun y _ => (monic_X_sub_C y).ne_zero)]
    simp [natDegree_X_sub_C, Finset.card_erase_of_mem hz]
  rw [basis, coeff_C_mul, ← hdeg, hmonic.coeff_natDegree, mul_one]

/-- A polynomial with more roots in a finset than its `natDegree`
is zero. -/
lemma eq_zero_of_forall_eval_eq_zero {p : F[X]} {S : Finset F}
    (hS : ∀ x ∈ S, p.eval x = 0) (hdeg : p.natDegree < S.card) :
    p = 0 := by
  by_contra hp
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hS x hx
  have hcard := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))
  omega

/-- Fundamental sum: for `Q` of `natDegree < n`,
`∑_{x ∈ D} c_x * Q(x) = [X ^ (n - 1)] Q`.  In particular the sum is
`0` for `natDegree Q ≤ n - 2` and `1` for `Q = X ^ (n - 1)`. -/
lemma sum_weight_mul_eval {D : Finset F} (hD : 0 < D.card)
    {Q : F[X]} (hQ : Q.natDegree < D.card) :
    ∑ x ∈ D, weight D x * Q.eval x = Q.coeff (D.card - 1) := by
  have hdecomp : Q = ∑ z ∈ D, C (Q.eval z) * basis D z := by
    have hroots : ∀ x ∈ D,
        (Q - ∑ z ∈ D, C (Q.eval z) * basis D z).eval x = 0 := by
      intro x hx
      rw [eval_sub, eval_finsetSum, Finset.sum_eq_single x]
      · rw [eval_mul, eval_C, eval_basis_self hx, mul_one, sub_self]
      · intro z hz hzx
        rw [eval_mul, eval_basis_of_ne hx (Ne.symm hzx), mul_zero]
      · intro h
        exact absurd hx h
    have hdeg : (Q - ∑ z ∈ D, C (Q.eval z) * basis D z).natDegree
        < D.card := by
      refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
      refine max_lt hQ ?_
      refine lt_of_le_of_lt
        (natDegree_sum_le_of_forall_le _ _ (fun z hz =>
          (natDegree_C_mul_le _ _).trans (natDegree_basis_le hz))) ?_
      omega
    have hzero := eq_zero_of_forall_eval_eq_zero hroots hdeg
    exact eq_of_sub_eq_zero hzero
  conv_rhs => rw [hdecomp]
  rw [finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro z hz
  rw [coeff_C_mul, coeff_basis_top hz, mul_comm]

/-- Syndrome of a degree-`≤ d` codeword vanishes in the moment range
`d + j + 1 < n` (i.e. `j ≤ m - 2` for `m = n - d`). -/
lemma moment_eval_eq_zero {D : Finset F} {d j : ℕ} {P : F[X]}
    (hP : P.natDegree ≤ d) (hj : d + j + 1 < D.card) :
    moment D (fun x => P.eval x) j = 0 := by
  have hcard : 0 < D.card := by omega
  have hQdeg : (P * X ^ j).natDegree < D.card := by
    refine lt_of_le_of_lt
      (natDegree_mul_le.trans (add_le_add hP (natDegree_X_pow_le j))) ?_
    omega
  have hcoeff : (P * X ^ j).coeff (D.card - 1) = 0 := by
    refine coeff_eq_zero_of_natDegree_lt ?_
    refine lt_of_le_of_lt
      (natDegree_mul_le.trans (add_le_add hP (natDegree_X_pow_le j))) ?_
    omega
  have hsum : moment D (fun x => P.eval x) j
      = ∑ x ∈ D, weight D x * (P * X ^ j).eval x := by
    rw [moment]
    apply Finset.sum_congr rfl
    intro x _
    rw [eval_mul, eval_pow, eval_X]
    ring
  rw [hsum, sum_weight_mul_eval hcard hQdeg, hcoeff]

/-- Error form of the moments: if `w` agrees with a degree-`≤ d`
polynomial `P` off the support `E ⊆ D`, then in the moment range
`s_j(w) = ∑_{x ∈ E} c_x * (w x - P(x)) * x ^ j`. -/
lemma moment_eq_sum_support {D E : Finset F} {d j : ℕ} {P : F[X]}
    {w : F → F} (hP : P.natDegree ≤ d) (hj : d + j + 1 < D.card)
    (hED : E ⊆ D)
    (hE : ∀ x ∈ D, x ∉ E → w x = P.eval x) :
    moment D w j
      = ∑ x ∈ E, weight D x * (w x - P.eval x) * x ^ j := by
  have hsplit : moment D w j
      = moment D (fun x => P.eval x) j
        + ∑ x ∈ D, weight D x * (w x - P.eval x) * x ^ j := by
    rw [moment, moment, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsplit, moment_eval_eq_zero hP hj, zero_add]
  refine (Finset.sum_subset hED ?_).symm
  intro x hxD hxE
  rw [hE x hxD hxE, sub_self, mul_zero, zero_mul]

/-! ## Hankel minors and the single-word locator -/

/-- Hankel matrix `M_w = (s_{i+j}(w))_{i < e, j ≤ e}`. -/
noncomputable def hankel (D : Finset F) (e : ℕ) (w : F → F) :
    Matrix (Fin e) (Fin (e + 1)) F :=
  Matrix.of fun i j => moment D w (i.val + j.val)

/-- Signed minor `l_j(w) = (-1)^j * det (M_w without column j)`
for `j ≤ e`, and `0` for `j > e`. -/
noncomputable def minorCoeff (D : Finset F) (e : ℕ) (w : F → F)
    (j : ℕ) : F :=
  if h : j ≤ e then
    (-1) ^ j * (Matrix.of fun i k =>
      hankel D e w i (Fin.succAbove ⟨j, Nat.lt_succ_of_le h⟩ k)).det
  else 0

/-- Single-word locator polynomial `L_w(X) = ∑_{j ≤ e} l_j(w) X^j`. -/
noncomputable def locatorPoly (D : Finset F) (e : ℕ) (w : F → F) :
    F[X] :=
  ∑ j ∈ Finset.range (e + 1), C (minorCoeff D e w j) * X ^ j

lemma coeff_locatorPoly {D : Finset F} {e : ℕ} {w : F → F}
    {j : ℕ} (hj : j ≤ e) :
    (locatorPoly D e w).coeff j = minorCoeff D e w j := by
  rw [locatorPoly, finsetSum_coeff,
    Finset.sum_eq_single j]
  · simp [coeff_C_mul_X_pow]
  · intro k _ hkj
    simp [coeff_C_mul_X_pow, Ne.symm hkj]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h

lemma natDegree_locatorPoly_le (D : Finset F) (e : ℕ) (w : F → F) :
    (locatorPoly D e w).natDegree ≤ e := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  exact (natDegree_X_pow_le j).trans
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

lemma eval_locatorPoly (D : Finset F) (e : ℕ) (w : F → F) (x : F) :
    (locatorPoly D e w).eval x
      = ∑ j ∈ Finset.range (e + 1), minorCoeff D e w j * x ^ j := by
  rw [locatorPoly, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp [eval_mul, eval_pow]

/-- Kernel identity: the signed minors annihilate every Hankel row,
`∑_{j ≤ e} s_{i+j}(w) * l_j(w) = 0` for `i < e`.  This is Laplace
expansion of a determinant with a repeated row. -/
lemma sum_moment_mul_minorCoeff (D : Finset F) (e : ℕ) (w : F → F)
    (i : Fin e) :
    ∑ j ∈ Finset.range (e + 1),
      moment D w (i.val + j) * minorCoeff D e w j = 0 := by
  classical
  set A : Matrix (Fin (e + 1)) (Fin (e + 1)) F :=
    Matrix.of (Fin.cons (fun j => moment D w (i.val + j.val))
      (fun r j => moment D w (r.val + j.val))) with hA
  have hdet0 : A.det = 0 := by
    refine Matrix.det_zero_of_row_eq
      (Ne.symm (Fin.succ_ne_zero i)) ?_
    funext j
    simp [hA]
  have hexp := Matrix.det_succ_row_zero A
  rw [hdet0] at hexp
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => moment D w (i.val + j) * minorCoeff D e w j) (e + 1)]
  symm
  rw [hexp]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val ≤ e := Nat.le_of_lt_succ j.isLt
  have hminor : (A.submatrix Fin.succ j.succAbove)
      = Matrix.of fun r k => hankel D e w r (j.succAbove k) := by
    ext r k
    simp [hA, hankel, Matrix.submatrix]
  rw [hminor]
  simp only [hA, Matrix.of_apply, Fin.cons_zero]
  rw [minorCoeff, dif_pos hj]
  ring

/-- The locator vanishes on the error support: if `w` is within
support `E`, `|E| ≤ e`, of a degree-`≤ d` polynomial and
`d + 2e < n`, then `L_w(z) = 0` for every `z ∈ E`. -/
lemma locatorPoly_eval_eq_zero_of_mem_support
    {D E : Finset F} {d e : ℕ} {P : F[X]} {w : F → F}
    (hde : d + 2 * e < D.card) (hP : P.natDegree ≤ d)
    (hED : E ⊆ D)
    (hEoff : ∀ x ∈ D, x ∉ E → w x = P.eval x)
    (hEcard : E.card ≤ e)
    {z : F} (hzE : z ∈ E) (hzerr : w z ≠ P.eval z) :
    (locatorPoly D e w).eval z = 0 := by
  classical
  -- Moment equations `∑_{x ∈ E} ν x * x ^ i = 0` for `i < e`, where
  -- `ν x = c_x * (w x - P(x)) * L_w(x)`.
  have hmoment : ∀ i : Fin e,
      ∑ x ∈ E, (weight D x * (w x - P.eval x)
        * (locatorPoly D e w).eval x) * x ^ i.val = 0 := by
    intro i
    have hker := sum_moment_mul_minorCoeff D e w i
    have hterm : ∀ j ∈ Finset.range (e + 1),
        moment D w (i.val + j) * minorCoeff D e w j
          = ∑ x ∈ E, (weight D x * (w x - P.eval x)
              * x ^ (i.val + j)) * minorCoeff D e w j := by
      intro j hj
      have hjle : j ≤ e := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [moment_eq_sum_support hP (by
        have hi : i.val < e := i.isLt
        omega) hED hEoff, Finset.sum_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm] at hker
    rw [← hker]
    apply Finset.sum_congr rfl
    intro x _
    rw [eval_locatorPoly, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_add]
    ring
  -- Lagrange extraction at `z` on the support `E`.
  have hzD : z ∈ D := hED hzE
  have hbasisdeg : (basis E z).natDegree < e := by
    have h1 : 1 ≤ E.card := Finset.card_pos.mpr ⟨z, hzE⟩
    exact lt_of_le_of_lt (natDegree_basis_le hzE) (by omega)
  have hν : weight D z * (w z - P.eval z)
      * (locatorPoly D e w).eval z = 0 := by
    have h1 : weight D z * (w z - P.eval z)
          * (locatorPoly D e w).eval z
        = ∑ x ∈ E, (weight D x * (w x - P.eval x)
            * (locatorPoly D e w).eval x) * (basis E z).eval x := by
      rw [Finset.sum_eq_single z]
      · rw [eval_basis_self hzE, mul_one]
      · intro x hxE hxz
        rw [eval_basis_of_ne hxE hxz, mul_zero]
      · intro h
        exact absurd hzE h
    rw [h1]
    have hexpand : ∀ x : F, (basis E z).eval x
        = ∑ i ∈ Finset.range e, (basis E z).coeff i * x ^ i :=
      fun x => eval_eq_sum_range' hbasisdeg x
    simp_rw [hexpand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hi' : i < e := Finset.mem_range.mp hi
    have h2 := hmoment ⟨i, hi'⟩
    have hfactor : (∑ x ∈ E, (weight D x * (w x - P.eval x)
          * (locatorPoly D e w).eval x)
          * ((basis E z).coeff i * x ^ i))
        = (basis E z).coeff i
          * ∑ x ∈ E, (weight D x * (w x - P.eval x)
              * (locatorPoly D e w).eval x) * x ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hfactor, h2, mul_zero]
  rcases mul_eq_zero.mp hν with h | h
  · rcases mul_eq_zero.mp h with h | h
    · exact absurd h (weight_ne_zero hzD)
    · exact absurd (sub_eq_zero.mp h) hzerr
  · exact h

/-- Bad point: support `< e` forces every signed minor to vanish
(the Hankel matrix factors through the `|E| < e` support columns),
so the locator polynomial is identically zero. -/
lemma locatorPoly_eq_zero_of_card_lt
    {D E : Finset F} {d e : ℕ} {P : F[X]} {w : F → F}
    (hde : d + 2 * e < D.card) (hP : P.natDegree ≤ d)
    (hED : E ⊆ D)
    (hEoff : ∀ x ∈ D, x ∉ E → w x = P.eval x)
    (hEcard : E.card < e) :
    locatorPoly D e w = 0 := by
  classical
  have hminor : ∀ j : ℕ, minorCoeff D e w j = 0 := by
    intro j
    by_cases hj : j ≤ e
    · -- Factor the minor through the support.
      set Amat : Matrix (Fin e) E F :=
        Matrix.of fun i x => x.val ^ i.val with hAmat
      set Bmat : Matrix E (Fin e) F :=
        Matrix.of fun x k => weight D x.val
          * (w x.val - P.eval x.val)
          * x.val ^ (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k).val with hBmat
      have hfact : (Matrix.of fun i k =>
            hankel D e w i (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k))
          = Amat * Bmat := by
        ext i k
        have hsucc : (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k).val ≤ e :=
          Nat.le_of_lt_succ (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k).isLt
        have hi : i.val < e := i.isLt
        simp only [Matrix.of_apply, hankel, Matrix.mul_apply, hAmat,
          hBmat]
        rw [moment_eq_sum_support hP (by omega) hED hEoff,
          ← Finset.sum_coe_sort]
        apply Finset.sum_congr rfl
        intro x _
        rw [pow_add]
        ring
      -- `Bmat` has a nonzero kernel vector: `|E| < e`.
      have hker : LinearMap.ker Bmat.mulVecLin ≠ ⊥ := by
        refine LinearMap.ker_ne_bot_of_finrank_lt ?_
        rw [Module.finrank_fintype_fun_eq_card,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
          Fintype.card_coe]
        exact hEcard
      obtain ⟨v, hv, hv0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot hker
      have hvB : Bmat *ᵥ v = 0 := by
        have h := LinearMap.mem_ker.mp hv
        simpa using h
      have hdet : (Matrix.of fun i k =>
          hankel D e w i (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k)).det = 0 := by
        refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
        rw [hfact, ← Matrix.mulVec_mulVec, hvB, Matrix.mulVec_zero]
      rw [minorCoeff, dif_pos hj, hdet, mul_zero]
    · rw [minorCoeff, dif_neg hj]
  rw [locatorPoly]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [hminor j]
  simp

/-- Square Hankel block `H_w = (s_{i+j}(w))_{i, j < e}`; its
determinant is, up to sign, the top minor `l_e(w)`. -/
noncomputable def hankelSquare (D : Finset F) (e : ℕ) (w : F → F) :
    Matrix (Fin e) (Fin e) F :=
  Matrix.of fun i j => moment D w (i.val + j.val)

lemma minorCoeff_e (D : Finset F) (e : ℕ) (w : F → F) :
    minorCoeff D e w e = (-1) ^ e * (hankelSquare D e w).det := by
  classical
  rw [minorCoeff, dif_pos le_rfl]
  congr 1
  apply congrArg Matrix.det
  ext i k
  have hval : (Fin.succAbove (⟨e, Nat.lt_succ_self e⟩ : Fin (e + 1)) k).val
      = k.val := by
    rw [Fin.succAbove_of_castSucc_lt _ _ k.isLt]
    rfl
  simp [hankel, hankelSquare, hval]

/-- Good point, nonvanishing: support exactly `e` makes the square
Hankel block nonsingular, `H = Vᵀ * diag(μ) * V` with `V` the
Vandermonde matrix on the support and every `μ_x ≠ 0`. -/
lemma det_hankelSquare_ne_zero
    {D E : Finset F} {d e : ℕ} {P : F[X]} {w : F → F}
    (hde : d + 2 * e < D.card) (hP : P.natDegree ≤ d)
    (hED : E ⊆ D)
    (hEoff : ∀ x ∈ D, x ∉ E → w x = P.eval x)
    (herr : ∀ x ∈ E, w x ≠ P.eval x)
    (hEcard : E.card = e) :
    (hankelSquare D e w).det ≠ 0 := by
  classical
  -- Enumerate the support.
  set φ : E ≃ Fin e := E.equivFin.trans (finCongr hEcard) with hφ
  set enum : Fin e → F := fun r => (φ.symm r).val with henum
  have henum_mem : ∀ r, enum r ∈ E := fun r => (φ.symm r).property
  have henum_inj : Function.Injective enum := by
    intro r s hrs
    have h : φ.symm r = φ.symm s := Subtype.ext hrs
    exact φ.symm.injective h
  set μ : F → F := fun x => weight D x * (w x - P.eval x) with hμ
  have hμne : ∀ r, μ (enum r) ≠ 0 := by
    intro r
    refine mul_ne_zero (weight_ne_zero (hED (henum_mem r))) ?_
    exact sub_ne_zero.mpr (herr _ (henum_mem r))
  set V : Matrix (Fin e) (Fin e) F :=
    Matrix.of fun r i => enum r ^ i.val with hV
  have hfact : hankelSquare D e w
      = Vᵀ * Matrix.diagonal (fun r => μ (enum r)) * V := by
    ext i j
    have hi : i.val < e := i.isLt
    have hj : j.val < e := j.isLt
    simp only [hankelSquare, Matrix.of_apply]
    rw [moment_eq_sum_support hP (by omega) hED hEoff]
    have hsum : ∑ x ∈ E, weight D x * (w x - P.eval x)
          * x ^ (i.val + j.val)
        = ∑ r : Fin e, μ (enum r) * enum r ^ (i.val + j.val) := by
      rw [← Finset.sum_coe_sort E
        (fun x => weight D x * (w x - P.eval x) * x ^ (i.val + j.val))]
      exact (Equiv.sum_comp φ.symm
        (fun x : E => weight D x.val * (w x.val - P.eval x.val)
          * x.val ^ (i.val + j.val))).symm
    rw [hsum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, hV, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.of_apply, if_true]
      rw [pow_add]
      ring
    · intro s _ hsr
      simp [Matrix.of_apply, hsr]
    · intro h
      exact absurd (Finset.mem_univ r) h
  have hVdet : V.det ≠ 0 := by
    intro hdet
    obtain ⟨a, ha0, ha⟩ :=
      Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    -- The coefficient polynomial of `a` vanishes at all `e` support
    -- points but has `natDegree < e`, so `a = 0`.
    by_cases he : e = 0
    · subst he
      exact ha0 (funext fun i => (Nat.not_lt_zero i.val i.isLt).elim)
    set Q : F[X] := ∑ i : Fin e, C (a i) * X ^ i.val with hQ
    have hQdeg : Q.natDegree < e := by
      refine lt_of_le_of_lt
        (natDegree_sum_le_of_forall_le _ _ (fun i _ =>
          (natDegree_C_mul_le _ _).trans
            ((natDegree_X_pow_le i.val).trans
              (Nat.le_pred_of_lt i.isLt)))) ?_
      exact Nat.pred_lt he
    have hQeval : ∀ r : Fin e, Q.eval (enum r) = 0 := by
      intro r
      have h := congrFun ha r
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.of_apply,
        Pi.zero_apply] at h
      rw [hQ, eval_finsetSum]
      rw [← h]
      apply Finset.sum_congr rfl
      intro i _
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      ring
    have hQ0 : Q = 0 := by
      refine eq_zero_of_forall_eval_eq_zero
        (S := Finset.univ.image enum) ?_ ?_
      · intro x hx
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
        exact hQeval r
      · rw [Finset.card_image_of_injective _ henum_inj,
          Finset.card_univ, Fintype.card_fin]
        exact hQdeg
    refine ha0 (funext fun i => ?_)
    have hcoeff : Q.coeff i.val = a i := by
      rw [hQ, finsetSum_coeff, Finset.sum_eq_single i]
      · simp [coeff_C_mul_X_pow]
      · intro k _ hki
        have : k.val ≠ i.val := fun h => hki (Fin.ext h)
        simp only [coeff_C_mul_X_pow, if_neg (Ne.symm this)]
      · intro h
        exact absurd (Finset.mem_univ i) h
    rw [hQ0] at hcoeff
    simpa using hcoeff.symm
  rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  refine mul_ne_zero (mul_ne_zero hVdet ?_) hVdet
  exact Finset.prod_ne_zero_iff.mpr (fun r _ => hμne r)

lemma card_le_natDegree_of_forall_eval_eq_zero {p : F[X]} (hp : p ≠ 0)
    {S : Finset F} (hS : ∀ x ∈ S, p.eval x = 0) :
    S.card ≤ p.natDegree := by
  have hsub : S ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hS x hx
  exact (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le p.roots).trans (card_roots' p))

/-- Good point, nonvanishing of the locator itself. -/
lemma locatorPoly_ne_zero_of_card_eq
    {D E : Finset F} {d e : ℕ} {P : F[X]} {w : F → F}
    (hde : d + 2 * e < D.card) (hP : P.natDegree ≤ d)
    (hED : E ⊆ D)
    (hEoff : ∀ x ∈ D, x ∉ E → w x = P.eval x)
    (herr : ∀ x ∈ E, w x ≠ P.eval x)
    (hEcard : E.card = e) :
    locatorPoly D e w ≠ 0 := by
  intro hzero
  have hcoeff := coeff_locatorPoly (D := D) (e := e) (w := w)
    (j := e) le_rfl
  rw [hzero] at hcoeff
  simp only [coeff_zero] at hcoeff
  rw [minorCoeff_e] at hcoeff
  have hdet := det_hankelSquare_ne_zero hde hP hED hEoff herr hEcard
  exact hdet (by
    rcases mul_eq_zero.mp hcoeff.symm with h | h
    · exact absurd h (pow_ne_zero e (by norm_num))
    · exact h)

/-- Good point: roots of the locator in `D` are exactly the support. -/
lemma eval_locatorPoly_eq_zero_iff_of_card_eq
    {D E : Finset F} {d e : ℕ} {P : F[X]} {w : F → F}
    (hde : d + 2 * e < D.card) (hP : P.natDegree ≤ d)
    (hED : E ⊆ D)
    (hEoff : ∀ x ∈ D, x ∉ E → w x = P.eval x)
    (herr : ∀ x ∈ E, w x ≠ P.eval x)
    (hEcard : E.card = e)
    {x : F} (hxD : x ∈ D) :
    (locatorPoly D e w).eval x = 0 ↔ x ∈ E := by
  constructor
  · intro hx0
    by_contra hxE
    have hroots : ∀ y ∈ insert x E, (locatorPoly D e w).eval y = 0 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyE
      · exact hx0
      · exact locatorPoly_eval_eq_zero_of_mem_support hde hP hED hEoff
          (le_of_eq hEcard) hyE (herr y hyE)
    have hcard := card_le_natDegree_of_forall_eval_eq_zero
      (locatorPoly_ne_zero_of_card_eq hde hP hED hEoff herr hEcard)
      hroots
    rw [Finset.card_insert_of_notMem hxE, hEcard] at hcard
    have hdeg := natDegree_locatorPoly_le D e w
    omega
  · intro hxE
    exact locatorPoly_eval_eq_zero_of_mem_support hde hP hED hEoff
      (le_of_eq hEcard) hxE (herr x hxE)

/-! ## The line locator `L(T, X)` -/

/-- Affine Hankel entry `s_k(f) + T * s_k(g)` as a polynomial in `T`. -/
noncomputable def entryPoly (D : Finset F) (f g : F → F) (k : ℕ) :
    F[X] :=
  C (moment D f k) + C (moment D g k) * X

lemma natDegree_entryPoly_le (D : Finset F) (f g : F → F) (k : ℕ) :
    (entryPoly D f g k).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact by simp [natDegree_C]
  · refine (natDegree_C_mul_le _ _).trans ?_
    simp

lemma coeff_one_entryPoly (D : Finset F) (f g : F → F) (k : ℕ) :
    (entryPoly D f g k).coeff 1 = moment D g k := by
  simp [entryPoly, coeff_add, coeff_C_mul, coeff_X]

lemma moment_line (D : Finset F) (f g : F → F) (T : F) (k : ℕ) :
    moment D (fun x => f x + T * g x) k
      = moment D f k + T * moment D g k := by
  rw [moment, moment, moment, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma eval_entryPoly (D : Finset F) (f g : F → F) (T : F) (k : ℕ) :
    (entryPoly D f g k).eval T
      = moment D (fun x => f x + T * g x) k := by
  rw [moment_line]
  simp only [entryPoly, eval_add, eval_mul, eval_C, eval_X]
  ring

/-- `l_j(T)`: signed Hankel minor with affine entries, a polynomial
in `T` of `natDegree ≤ e`.  This is the `l j` handed to
`StripLocatorCounting.lean`. -/
noncomputable def minorPoly (D : Finset F) (e : ℕ) (f g : F → F)
    (j : ℕ) : F[X] :=
  if h : j ≤ e then
    (-1) ^ j * (Matrix.of fun i k =>
      entryPoly D f g (i.val + (Fin.succAbove ⟨j, Nat.lt_succ_of_le h⟩ k).val)).det
  else 0

/-- `p x = T ↦ L(T, x) = ∑_{j ≤ e} x^j * l_j(T)`. -/
noncomputable def pOf (D : Finset F) (e : ℕ) (f g : F → F) (x : F) :
    F[X] :=
  ∑ j ∈ Finset.range (e + 1), C (x ^ j) * minorPoly D e f g j

lemma natDegree_det_le_of_entries_le_one {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι F[X]}
    (hA : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.natDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  refine (natDegree_mul_le).trans ?_
  refine (add_le_add ?_ ?_).trans_eq (zero_add _)
  · simp
  · refine (natDegree_prod_le _ _).trans ?_
    calc ∑ i : ι, (A (σ i) i).natDegree
        ≤ ∑ _i : ι, 1 :=
          Finset.sum_le_sum (fun i _ => hA (σ i) i)
      _ = Fintype.card ι := by simp

lemma coeff_card_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι F[X]}
    (hA : ∀ i j, (A i j).natDegree ≤ 1) :
    A.det.coeff (Fintype.card ι)
      = (Matrix.of fun i j => (A i j).coeff 1).det := by
  rw [Matrix.det_apply', Matrix.det_apply', finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  rw [coeff_intCast_mul]
  have hprod := coeff_prod_of_natDegree_le Finset.univ
    (fun i => A (σ i) i) 1 (fun i _ => hA (σ i) i)
  simp only [Finset.card_univ, mul_one] at hprod
  rw [hprod]
  simp [Matrix.of_apply]

lemma natDegree_minorPoly_le (D : Finset F) (e : ℕ) (f g : F → F)
    (j : ℕ) : (minorPoly D e f g j).natDegree ≤ e := by
  by_cases hj : j ≤ e
  · rw [minorPoly, dif_pos hj]
    refine (natDegree_mul_le).trans ?_
    refine (add_le_add ?_ ?_).trans_eq (zero_add e)
    · simp
    · have h := natDegree_det_le_of_entries_le_one
        (A := Matrix.of fun i k =>
          entryPoly D f g (i.val + (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k).val))
        (fun i k => natDegree_entryPoly_le D f g _)
      rwa [Fintype.card_fin] at h
  · rw [minorPoly, dif_neg hj]
    simp

lemma natDegree_pOf_le (D : Finset F) (e : ℕ) (f g : F → F) (x : F) :
    (pOf D e f g x).natDegree ≤ e := by
  refine natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  exact (natDegree_C_mul_le _ _).trans
    (natDegree_minorPoly_le D e f g j)

/-- Evaluation at a finite point: `l_j(T)` is the signed minor of
the word `f + T • g`. -/
lemma eval_minorPoly (D : Finset F) (e : ℕ) (f g : F → F)
    (T : F) (j : ℕ) :
    (minorPoly D e f g j).eval T
      = minorCoeff D e (fun x => f x + T * g x) j := by
  classical
  by_cases hj : j ≤ e
  · rw [minorPoly, dif_pos hj, minorCoeff, dif_pos hj, eval_mul,
      eval_pow, eval_neg, eval_one]
    congr 1
    have hmap : (evalRingHom T).mapMatrix (Matrix.of fun i k =>
          entryPoly D f g (i.val + (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k).val))
        = Matrix.of fun i k =>
          hankel D e (fun x => f x + T * g x) i
            (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k) := by
      ext i k
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
        Matrix.of_apply, hankel, coe_evalRingHom]
      rw [eval_entryPoly]
    change (evalRingHom T) _ = _
    rw [RingHom.map_det, hmap]
  · rw [minorPoly, dif_neg hj, minorCoeff, dif_neg hj]
    simp

/-- Top coefficient: `[T^e] l_j(T)` is the signed minor of `g`
alone — the endpoint at infinity. -/
lemma coeff_e_minorPoly (D : Finset F) (e : ℕ) (f g : F → F)
    (j : ℕ) :
    (minorPoly D e f g j).coeff e = minorCoeff D e g j := by
  classical
  by_cases hj : j ≤ e
  · rw [minorPoly, dif_pos hj, minorCoeff, dif_pos hj]
    have hsign : ((-1 : F[X]) ^ j) = C ((-1 : F) ^ j) := by
      simp
    rw [hsign, coeff_C_mul]
    congr 1
    have h := coeff_card_det
      (A := Matrix.of fun i k =>
        entryPoly D f g (i.val + (Fin.succAbove ⟨j, Nat.lt_succ_of_le hj⟩ k).val))
      (fun i k => natDegree_entryPoly_le D f g _)
    rw [Fintype.card_fin] at h
    rw [h]
    apply congrArg Matrix.det
    ext i k
    simp only [Matrix.of_apply, hankel]
    rw [coeff_one_entryPoly]
  · rw [minorPoly, dif_neg hj, minorCoeff, dif_neg hj]
    simp

lemma coeff_pOf (D : Finset F) (e : ℕ) (f g : F → F) (x : F)
    (m : ℕ) :
    (pOf D e f g x).coeff m
      = ∑ j ∈ Finset.range (e + 1),
          x ^ j * (minorPoly D e f g j).coeff m := by
  rw [pOf, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_C_mul]

/-- Endpoint coefficient of `p x`: `[T^e] (p x) = a(x)` where
`a = locatorPoly D e g` is the locator of `g`. -/
lemma coeff_e_pOf (D : Finset F) (e : ℕ) (f g : F → F) (x : F) :
    (pOf D e f g x).coeff e = (locatorPoly D e g).eval x := by
  rw [coeff_pOf, eval_locatorPoly]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_e_minorPoly]
  ring

lemma eval_pOf (D : Finset F) (e : ℕ) (f g : F → F) (x T : F) :
    (pOf D e f g x).eval T
      = (locatorPoly D e (fun y => f y + T * g y)).eval x := by
  rw [pOf, eval_finsetSum, eval_locatorPoly]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_mul, eval_C, eval_minorPoly]
  ring

/-! ## Main construction theorem -/

/-- Construction of the strip locator from a marked line.

Muse 1 supplies the marked-line setup: `1 ≤ d`, `d + 2e < n`
(equivalently `m = n - d > 2e`), for every finite `T` a marked
(degree exactly `d`) polynomial `P T` whose disagreement support
`E T` against `f + T • g` has size `≤ e`, and the endpoint `g`
reparametrised so its marked support `Eg` has size exactly `e`.
The conclusion is exactly the abstract (L1)-(L5) package consumed
by `StripLocatorCounting.lean`, with `l j = minorPoly D e f g j`,
`p x = pOf D e f g x`, `a = locatorPoly D e g`. -/
theorem exists_locator {D : Finset F} {d e : ℕ} {f g : F → F}
    {E : F → Finset F} {Eg : Finset F}
    (hd : 1 ≤ d) (hde : d + 2 * e < D.card)
    (hclose : ∀ T : F, ∃ P : F[X], P.natDegree = d ∧
      E T = D.filter (fun x => f x + T * g x ≠ P.eval x) ∧
      (E T).card ≤ e)
    (hendpoint : ∃ Pg : F[X], Pg.natDegree = d ∧
      Eg = D.filter (fun x => g x ≠ Pg.eval x) ∧ Eg.card = e) :
    ∃ (l : ℕ → F[X]) (p : F → F[X]) (a : F[X]),
      -- (L1) degree bounds
      (∀ j, (l j).natDegree ≤ e) ∧
      (∀ x, (p x).natDegree ≤ e) ∧
      -- (L4) endpoint coefficient, `a = [T^e] L`
      (∀ x, (p x).coeff e = a.eval x) ∧
      a ≠ 0 ∧
      (∀ x ∈ D, a.eval x = 0 ↔ x ∈ Eg) ∧
      (∀ x ∈ Eg, (p x).natDegree ≤ e - 1) ∧
      (∀ z ∈ D, p z = 0 → z ∈ Eg) ∧
      (∀ x ∈ D, x ∉ Eg → p x ≠ 0) ∧
      -- (L2) good finite points: roots exactly `E T`
      (∀ T : F, (E T).card = e → ∀ x ∈ D,
        (p x).eval T = 0 ↔ x ∈ E T) ∧
      -- support vanishing at every close finite point
      (∀ T : F, ∀ x ∈ E T, (p x).eval T = 0) ∧
      -- (L3) bad finite points: locator identically zero
      (∀ T : F, (E T).card < e → ∀ x, (p x).eval T = 0) ∧
      -- `f` is the finite endpoint `T = 0`
      (∀ x, (p x).eval 0 = (locatorPoly D e f).eval x) ∧
      -- (L5)
      e < Fintype.card F := by
  classical
  obtain ⟨Pg, hPgdeg, hEgdef, hEgcard⟩ := hendpoint
  -- Support facts from a filter definition.
  have hsupp : ∀ (w : F → F) (P : F[X]) (S : Finset F),
      S = D.filter (fun x => w x ≠ P.eval x) →
      S ⊆ D ∧ (∀ x ∈ D, x ∉ S → w x = P.eval x) ∧
        (∀ x ∈ S, w x ≠ P.eval x) := by
    intro w P S hS
    refine ⟨?_, ?_, ?_⟩
    · rw [hS]
      exact Finset.filter_subset _ _
    · intro x hxD hxS
      by_contra hne
      exact hxS (by rw [hS]; exact Finset.mem_filter.mpr ⟨hxD, hne⟩)
    · intro x hxS
      rw [hS] at hxS
      exact (Finset.mem_filter.mp hxS).2
  obtain ⟨hEgD, hEgoff, hEgerr⟩ := hsupp g Pg Eg hEgdef
  have hPg : Pg.natDegree ≤ d := le_of_eq hPgdeg
  have ha_ne : locatorPoly D e g ≠ 0 :=
    locatorPoly_ne_zero_of_card_eq hde hPg hEgD hEgoff hEgerr hEgcard
  have ha_roots : ∀ x ∈ D,
      (locatorPoly D e g).eval x = 0 ↔ x ∈ Eg :=
    fun x hxD => eval_locatorPoly_eq_zero_iff_of_card_eq hde hPg hEgD
      hEgoff hEgerr hEgcard hxD
  refine ⟨minorPoly D e f g, pOf D e f g, locatorPoly D e g,
    fun j => natDegree_minorPoly_le D e f g j,
    fun x => natDegree_pOf_le D e f g x,
    fun x => coeff_e_pOf D e f g x,
    ha_ne, ha_roots, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Endpoint cap on `Eg`.
    intro x hxEg
    have hxD : x ∈ D := hEgD hxEg
    have hcoeff : (pOf D e f g x).coeff e = 0 := by
      rw [coeff_e_pOf]
      exact (ha_roots x hxD).mpr hxEg
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rcases (by omega : m = e ∨ e < m) with rfl | hm'
    · exact hcoeff
    · exact coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_pOf_le D e f g x) hm')
  · -- `Z ⊆ Eg`.
    intro z hzD hz
    have hcoeff : (pOf D e f g z).coeff e = 0 := by
      rw [hz]
      simp
    rw [coeff_e_pOf] at hcoeff
    exact (ha_roots z hzD).mp hcoeff
  · -- `p x ≠ 0` off `Eg`.
    intro x hxD hxEg hzero
    have hcoeff : (pOf D e f g x).coeff e = 0 := by
      rw [hzero]
      simp
    rw [coeff_e_pOf] at hcoeff
    exact hxEg ((ha_roots x hxD).mp hcoeff)
  · -- Good finite points.
    intro T hcard x hxD
    obtain ⟨P, hPdeg, hEdef, _⟩ := hclose T
    obtain ⟨hED, hEoff, herr⟩ :=
      hsupp (fun y => f y + T * g y) P (E T) hEdef
    rw [eval_pOf]
    exact eval_locatorPoly_eq_zero_iff_of_card_eq hde (le_of_eq hPdeg)
      hED hEoff herr hcard hxD
  · -- Support vanishing at every close finite point.
    intro T x hxE
    obtain ⟨P, hPdeg, hEdef, hcard⟩ := hclose T
    obtain ⟨hED, hEoff, herr⟩ :=
      hsupp (fun y => f y + T * g y) P (E T) hEdef
    rw [eval_pOf]
    exact locatorPoly_eval_eq_zero_of_mem_support hde (le_of_eq hPdeg)
      hED hEoff hcard hxE (herr x hxE)
  · -- Bad finite points.
    intro T hcard x
    obtain ⟨P, hPdeg, hEdef, _⟩ := hclose T
    obtain ⟨hED, hEoff, _⟩ :=
      hsupp (fun y => f y + T * g y) P (E T) hEdef
    rw [eval_pOf,
      locatorPoly_eq_zero_of_card_lt hde (le_of_eq hPdeg) hED hEoff
        hcard]
    simp
  · -- `f` at `T = 0`.
    intro x
    rw [eval_pOf]
    have hline : (fun y => f y + (0 : F) * g y) = f := by
      funext y
      simp
    rw [hline]
  · -- (L5) `e < q`.
    have hcard : D.card ≤ Fintype.card F := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ D)
    omega

end StripConstruction

open Finset Polynomial

namespace StripTrichotomy

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- A full marked line of radius `e`: every finite point `f + T • g`
and the endpoint `g` agree with a degree-exactly-`d` polynomial off
a disagreement support of size `≤ e` inside `D`. -/
def MarkedLine (D : Finset F) (d e : ℕ) (f g : F → F) : Prop :=
  (∀ T : F, ∃ P : F[X], P.natDegree = d ∧
    (D.filter (fun x => f x + T * g x ≠ P.eval x)).card ≤ e) ∧
  ∃ P : F[X], P.natDegree = d ∧
    (D.filter (fun x => g x ≠ P.eval x)).card ≤ e

/-- The syndrome/moment locator construction: the package proved by
`StripConstruction.exists_locator` in `StripLocatorConstruction.lean`
(only its unused `f`-at-`T = 0` conjunct is dropped here).  From a
marked line of radius `e` whose endpoint support `Eg` has size
exactly `e`, produce `l`, `p`, `a` satisfying (L1)–(L5). -/
def LocatorConstruction : Prop :=
  ∀ {D : Finset F} {d e : ℕ} {f g : F → F}
    {E : F → Finset F} {Eg : Finset F},
    1 ≤ d → d + 2 * e < D.card →
    (∀ T : F, ∃ P : F[X], P.natDegree = d ∧
      E T = D.filter (fun x => f x + T * g x ≠ P.eval x) ∧
      (E T).card ≤ e) →
    (∃ Pg : F[X], Pg.natDegree = d ∧
      Eg = D.filter (fun x => g x ≠ Pg.eval x) ∧ Eg.card = e) →
    ∃ (l : ℕ → F[X]) (p : F → F[X]) (a : F[X]),
      (∀ j, (l j).natDegree ≤ e) ∧
      (∀ x, (p x).natDegree ≤ e) ∧
      (∀ x, (p x).coeff e = a.eval x) ∧
      a ≠ 0 ∧
      (∀ x ∈ D, a.eval x = 0 ↔ x ∈ Eg) ∧
      (∀ x ∈ Eg, (p x).natDegree ≤ e - 1) ∧
      (∀ z ∈ D, p z = 0 → z ∈ Eg) ∧
      (∀ x ∈ D, x ∉ Eg → p x ≠ 0) ∧
      (∀ T : F, (E T).card = e → ∀ x ∈ D,
        (p x).eval T = 0 ↔ x ∈ E T) ∧
      (∀ T : F, ∀ x ∈ E T, (p x).eval T = 0) ∧
      (∀ T : F, (E T).card < e → ∀ x, (p x).eval T = 0) ∧
      e < Fintype.card F

/-- Scaling a word by a nonzero constant preserves marked closeness
(the explaining polynomial scales too, keeping degree exactly `d`). -/
lemma exists_marked_smul {D : Finset F} {d e : ℕ} {w : F → F}
    {c : F} (hc : c ≠ 0)
    (h : ∃ P : F[X], P.natDegree = d ∧
      (D.filter (fun x => w x ≠ P.eval x)).card ≤ e) :
    ∃ P : F[X], P.natDegree = d ∧
      (D.filter (fun x => c * w x ≠ P.eval x)).card ≤ e := by
  obtain ⟨P, hPdeg, hcard⟩ := h
  refine ⟨C c * P, ?_, ?_⟩
  · apply le_antisymm
    · calc (C c * P).natDegree ≤ P.natDegree :=
          natDegree_C_mul_le c P
        _ = d := hPdeg
    · have hPeq : P = C c⁻¹ * (C c * P) := by
        rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_1, one_mul]
      calc d = P.natDegree := hPdeg.symm
        _ = (C c⁻¹ * (C c * P)).natDegree := congrArg Polynomial.natDegree hPeq
        _ ≤ (C c * P).natDegree := natDegree_C_mul_le _ _
  · have hfilter :
        D.filter (fun x => c * w x ≠ (C c * P).eval x)
          = D.filter (fun x => w x ≠ P.eval x) := by
      apply Finset.filter_congr
      intro x _
      simp only [eval_mul, eval_C]
      exact ⟨fun h hw => h (by rw [hw]),
        fun h hw => h (mul_left_cancel₀ hc hw)⟩
    rw [hfilter]
    exact hcard

lemma filter_erase (D : Finset F) (z : F) (q : F → Prop)
    [DecidablePred q] :
    (D.erase z).filter q = (D.filter q).erase z := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Core case: the endpoint `g` already has support exactly
`e + 1`.  Then one of branches (b), (c), (d) holds. -/
lemma trichotomy_of_endpoint_good
    (hconstruction : LocatorConstruction (F := F))
    {D : Finset F} {d e : ℕ} {f g : F → F}
    (hd : 1 ≤ d) (hde : d + 2 * (e + 1) < D.card)
    (hclose : ∀ T : F, ∃ P : F[X], P.natDegree = d ∧
      (D.filter (fun x => f x + T * g x ≠ P.eval x)).card ≤ e + 1)
    (hendpoint : ∃ P : F[X], P.natDegree = d ∧
      (D.filter (fun x => g x ≠ P.eval x)).card = e + 1) :
    (∃ z ∈ D, MarkedLine (D.erase z) d e f g ∧
      (D.erase z).card = D.card - 1 ∧
      2 * e < (D.erase z).card - d) ∨
    (∃ p : F[X], p ≠ 0 ∧ p.natDegree ≤ e + 1 ∧
      ∀ T : F, p.eval T = 0) ∨
    (∃ (Eg G B : Finset F) (E : F → Finset F) (p : F → F[X]),
      Eg ⊆ D ∧ Eg.card = e + 1 ∧ Disjoint G B ∧
      G.card + B.card = Fintype.card F ∧
      (∀ T ∈ G, E T ⊆ D ∧ (E T).card = e + 1) ∧
      (∀ x ∈ D, p x ≠ 0) ∧
      (∀ x ∈ D, (p x).natDegree ≤
        if x ∈ Eg then (e + 1) - 1 else e + 1) ∧
      (∀ T ∈ G, ∀ x ∈ D, x ∈ E T → (p x).eval T = 0) ∧
      (∀ T ∈ B, ∀ x ∈ D, (p x).eval T = 0)) := by
  classical
  choose P0 hP0deg hP0card using hclose
  set E : F → Finset F :=
    fun T => D.filter (fun x => f x + T * g x ≠ (P0 T).eval x) with hEdef
  obtain ⟨Pg, hPgdeg, hEgcard⟩ := hendpoint
  set Eg : Finset F := D.filter (fun x => g x ≠ Pg.eval x) with hEgdef
  obtain ⟨l, p, a, _hl, hpdeg, _hcoeff, _ha, _hroots, hcapEg, hZ,
    hpne, hgood, hvanish, hbad, _heq⟩ :=
    hconstruction hd hde
      (fun T => ⟨P0 T, hP0deg T, rfl, hP0card T⟩)
      ⟨Pg, hPgdeg, rfl, hEgcard⟩
  have hEgD : Eg ⊆ D := Finset.filter_subset _ _
  have hEcard : ∀ T : F, (E T).card ≤ e + 1 := hP0card
  have hEgcard' : Eg.card = e + 1 := hEgcard
  by_cases hZne : ∃ z ∈ D, p z = 0
  · -- (b) Puncture at a point of `Z`.
    obtain ⟨z, hzD, hpz⟩ := hZne
    refine Or.inl ⟨z, hzD, ⟨?_, ?_⟩,
      Finset.card_erase_of_mem hzD, ?_⟩
    · intro T
      refine ⟨P0 T, hP0deg T, ?_⟩
      rw [filter_erase]
      show ((E T).erase z).card ≤ e
      by_cases hcard : (E T).card ≤ e
      · exact Finset.card_erase_le.trans hcard
      · have hcardeq : (E T).card = e + 1 := by
          have hle := hEcard T
          omega
        have hzE : z ∈ E T :=
          (hgood T hcardeq z hzD).mp (by rw [hpz]; simp)
        rw [Finset.card_erase_of_mem hzE, hcardeq]
        omega
    · refine ⟨Pg, hPgdeg, ?_⟩
      rw [filter_erase]
      show (Eg.erase z).card ≤ e
      rw [Finset.card_erase_of_mem (hZ z hzD hpz), hEgcard']
      omega
    · rw [Finset.card_erase_of_mem hzD]
      omega
  · -- `Z` is empty.
    push_neg at hZne
    set G : Finset F :=
      Finset.univ.filter (fun T => (E T).card = e + 1) with hGdef
    set B : Finset F :=
      Finset.univ.filter (fun T => (E T).card < e + 1) with hBdef
    by_cases hG : G = ∅
    · -- (c) Exactly one good projective point (the endpoint):
      -- every finite point is bad, so some `p x` vanishes everywhere.
      refine Or.inr (Or.inl ?_)
      have hex : ∃ x ∈ D, x ∉ Eg := by
        by_contra h
        push_neg at h
        have hsub : D ⊆ Eg := fun x hx => h x hx
        have hle := Finset.card_le_card hsub
        rw [hEgcard'] at hle
        omega
      obtain ⟨x, hxD, hxEg⟩ := hex
      refine ⟨p x, hpne x hxD hxEg, hpdeg x, fun T => ?_⟩
      have hTnot : T ∉ G := by rw [hG]; simp
      have hcardlt : (E T).card < e + 1 := by
        by_contra hnot
        push_neg at hnot
        have hcardeq : (E T).card = e + 1 := by
          have hle := hEcard T
          omega
        exact hTnot (by simp [hGdef, hcardeq])
      exact hbad T hcardlt x
    · -- (d) Z-empty counting data.
      refine Or.inr (Or.inr
        ⟨Eg, G, B, E, p, hEgD, hEgcard, ?_, ?_, ?_, hZne, ?_, ?_, ?_⟩)
      · rw [Finset.disjoint_left]
        intro T hTG hTB
        simp only [hGdef, hBdef, Finset.mem_filter, Finset.mem_univ,
          true_and] at hTG hTB
        omega
      · have hB' : B = Finset.univ.filter
            (fun T => ¬ (E T).card = e + 1) := by
          ext T
          simp only [hBdef, Finset.mem_filter, Finset.mem_univ,
            true_and]
          constructor
          · intro hlt heq
            omega
          · intro hne
            have hle := hEcard T
            omega
        rw [hB', Finset.card_filter_add_card_filter_not,
          Finset.card_univ]
      · intro T hTG
        simp only [hGdef, Finset.mem_filter, Finset.mem_univ,
          true_and] at hTG
        exact ⟨Finset.filter_subset _ _, hTG⟩
      · intro x hxD
        by_cases hx : x ∈ Eg
        · simp only [hx, if_true]
          exact hcapEg x hx
        · simp only [hx, if_false]
          exact hpdeg x
      · intro T _hTG x _hxD hxE
        exact hvanish T x hxE
      · intro T hTB x _hxD
        simp only [hBdef, Finset.mem_filter, Finset.mem_univ,
          true_and] at hTB
        exact hbad T hTB x

/-- Blocker 2, `locator_trichotomy`: from a full marked line of
radius `e + 1` with `n - d > 2 * (e + 1)`, the exact 4-branch
disjunction (a) radius-`e` marked line on `D`, (b) radius-`e`
marked line on a punctured domain, (c) a nonzero polynomial of
`natDegree ≤ e + 1` vanishing at every finite point, or (d) Z-empty
counting data for `z_empty_contradiction`. -/
theorem locator_trichotomy
    (hconstruction : LocatorConstruction (F := F))
    {D : Finset F} {d e : ℕ} {f g : F → F}
    (hd : 1 ≤ d) (hde : d + 2 * (e + 1) < D.card)
    (hline : MarkedLine D d (e + 1) f g) :
    MarkedLine D d e f g ∨
    (∃ z ∈ D, MarkedLine (D.erase z) d e f g ∧
      (D.erase z).card = D.card - 1 ∧
      2 * e < (D.erase z).card - d) ∨
    (∃ p : F[X], p ≠ 0 ∧ p.natDegree ≤ e + 1 ∧
      ∀ T : F, p.eval T = 0) ∨
    (∃ (Eg G B : Finset F) (E : F → Finset F) (p : F → F[X]),
      Eg ⊆ D ∧ Eg.card = e + 1 ∧ Disjoint G B ∧
      G.card + B.card = Fintype.card F ∧
      (∀ T ∈ G, E T ⊆ D ∧ (E T).card = e + 1) ∧
      (∀ x ∈ D, p x ≠ 0) ∧
      (∀ x ∈ D, (p x).natDegree ≤
        if x ∈ Eg then (e + 1) - 1 else e + 1) ∧
      (∀ T ∈ G, ∀ x ∈ D, x ∈ E T → (p x).eval T = 0) ∧
      (∀ T ∈ B, ∀ x ∈ D, (p x).eval T = 0)) := by
  classical
  obtain ⟨hclose, hendpoint⟩ := hline
  by_cases hgoodproj :
      (∃ P : F[X], P.natDegree = d ∧
        (D.filter (fun x => g x ≠ P.eval x)).card = e + 1) ∨
      (∃ (T0 : F) (P : F[X]), P.natDegree = d ∧
        (D.filter (fun x => f x + T0 * g x ≠ P.eval x)).card
          = e + 1)
  · rcases hgoodproj with hgoodend | ⟨T0, P0, hP0deg, hP0card⟩
    · -- Endpoint already good.
      rcases trichotomy_of_endpoint_good hconstruction hd hde
          hclose hgoodend with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · -- Reparametrise so the good finite point `T0` becomes the
      -- endpoint: `f' = g`, `g' = f + T0 • g`.  Finite points of
      -- the new line are the old endpoint (`T' = 0`) and the old
      -- finite points `T0 + T'⁻¹` (`T' ≠ 0`), up to scaling.
      have hclose' : ∀ T' : F, ∃ P : F[X], P.natDegree = d ∧
          (D.filter (fun x =>
            g x + T' * (f x + T0 * g x) ≠ P.eval x)).card
            ≤ e + 1 := by
        intro T'
        by_cases hT' : T' = 0
        · subst hT'
          simpa using hendpoint
        · obtain ⟨P, hPdeg, hcard⟩ := hclose (T0 + T'⁻¹)
          obtain ⟨Q, hQdeg, hQcard⟩ :=
            exists_marked_smul hT' ⟨P, hPdeg, hcard⟩
          refine ⟨Q, hQdeg, ?_⟩
          have hfilter :
              D.filter (fun x =>
                  g x + T' * (f x + T0 * g x) ≠ Q.eval x)
                = D.filter (fun x =>
                  T' * (f x + (T0 + T'⁻¹) * g x) ≠ Q.eval x) := by
            apply Finset.filter_congr
            intro x _
            congr 1
            field_simp
            ring
          rw [hfilter]
          exact hQcard
      rcases trichotomy_of_endpoint_good (f := g)
          (g := fun x => f x + T0 * g x) hconstruction hd hde
          hclose' ⟨P0, hP0deg, hP0card⟩ with h | h | h
      · -- Transfer the punctured marked line back to `f, g`.
        obtain ⟨z, hzD, hline', hcard', hineq⟩ := h
        refine Or.inr (Or.inl ⟨z, hzD, ?_, hcard', hineq⟩)
        obtain ⟨hclose'', hendpoint''⟩ := hline'
        constructor
        · intro T
          by_cases hT : T = T0
          · subst hT
            exact hendpoint''
          · obtain ⟨P, hPdeg, hcard⟩ := hclose'' (T - T0)⁻¹
            obtain ⟨Q, hQdeg, hQcard⟩ :=
              exists_marked_smul (sub_ne_zero.mpr hT)
                ⟨P, hPdeg, hcard⟩
            refine ⟨Q, hQdeg, ?_⟩
            have hfilter :
                (D.erase z).filter (fun x =>
                    f x + T * g x ≠ Q.eval x)
                  = (D.erase z).filter (fun x =>
                    (T - T0) * (g x + (T - T0)⁻¹
                      * (f x + T0 * g x)) ≠ Q.eval x) := by
              apply Finset.filter_congr
              intro x _
              congr 1
              field_simp
              ring
            rw [hfilter]
            exact hQcard
        · simpa using hclose'' 0
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  · -- (a) No good projective point: every support is `≤ e`.
    push_neg at hgoodproj
    obtain ⟨hnotend, hnotfin⟩ := hgoodproj
    refine Or.inl ⟨fun T => ?_, ?_⟩
    · obtain ⟨P, hPdeg, hcard⟩ := hclose T
      refine ⟨P, hPdeg, ?_⟩
      have hne :
          (D.filter (fun x => f x + T * g x ≠ P.eval x)).card
            ≠ e + 1 :=
        fun heq => hnotfin T P hPdeg heq
      omega
    · obtain ⟨P, hPdeg, hcard⟩ := hendpoint
      refine ⟨P, hPdeg, ?_⟩
      have hne :
          (D.filter (fun x => g x ≠ P.eval x)).card ≠ e + 1 :=
        fun heq => hnotend P hPdeg heq
      omega

end StripTrichotomy


/-! ## Muse 1 assembly: marked lines, induction, witnesses, root -/

open Finset Polynomial

namespace StripDichotomy

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype ι]

/-- Marked-close: agreement on at least `A` points with a polynomial of
degree *exactly* `d`.  The exact-degree ("marked") condition is
load-bearing: it is the sole obstruction in the `e = 0` base case and
excludes the zero word when `A > d`. -/
def MarkedClose (domain : ι ↪ F) (d A : ℕ) (w : ι → F) : Prop :=
  ∃ P : F[X], P.degree = d ∧
    A ≤ (ReedSolomon.polynomialAgreementSet domain w P).card

/-- The word of a polynomial on the domain. -/
def wordOf (domain : ι ↪ F) (P : F[X]) : ι → F :=
  fun i => P.eval (domain i)

/-- Finite projective point `f + T • g` of the marked line. -/
def lineWord (f g : ι → F) (T : F) : ι → F :=
  fun i => f i + T * g i

/-- A full marked line at radius `e`: every finite point `f + T g` and
the endpoint `g` at infinity are marked-close with agreement
`≥ n - e`. -/
def FullMarkedLine (domain : ι ↪ F) (d e : ℕ) (f g : ι → F) : Prop :=
  (∀ T : F, MarkedClose domain d (Fintype.card ι - e) (lineWord f g T)) ∧
    MarkedClose domain d (Fintype.card ι - e) g

/-- Agreement everywhere when the agreement card reaches `n`. -/
lemma eval_eq_of_card_agreement_ge (domain : ι ↪ F) (w : ι → F) (P : F[X])
    (h : Fintype.card ι ≤
      (ReedSolomon.polynomialAgreementSet domain w P).card) :
    ∀ i, P.eval (domain i) = w i := by
  intro i
  have hcard : (ReedSolomon.polynomialAgreementSet domain w P).card
      = Fintype.card ι :=
    le_antisymm (by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)) h
  have : ReedSolomon.polynomialAgreementSet domain w P = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hi : i ∈ ReedSolomon.polynomialAgreementSet domain w P := by
    rw [this]; exact Finset.mem_univ i
  exact (ReedSolomon.mem_polynomialAgreementSet domain w P i).mp hi

/-- A polynomial word is marked-close at any agreement `A ≤ n`. -/
lemma markedClose_wordOf (domain : ι ↪ F) {d A : ℕ} {P : F[X]}
    (hP : P.degree = d) (hA : A ≤ Fintype.card ι) :
    MarkedClose domain d A (wordOf domain P) := by
  refine ⟨P, hP, ?_⟩
  have : ReedSolomon.polynomialAgreementSet domain (wordOf domain P) P
      = Finset.univ := by
    ext i
    simp [wordOf]
  rw [this, Finset.card_univ]
  exact hA

/-- Two polynomials of `natDegree ≤ d` agreeing on a domain of size
`> d` are equal (roots of the difference). -/
lemma eq_of_eval_eq_on_domain (domain : ι ↪ F) {d : ℕ} {P Q : F[X]}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hn : d < Fintype.card ι)
    (h : ∀ i, P.eval (domain i) = Q.eval (domain i)) : P = Q := by
  by_contra hne
  have hdiff : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub : Finset.univ.image domain ⊆ (P - Q).roots.toFinset := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff]
    simp [h i]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ domain.injective, Finset.card_univ] at hcard
  have hroots := (Multiset.toFinset_card_le (P - Q).roots).trans
    (Polynomial.card_roots' _)
  have hdeg : (P - Q).natDegree ≤ d :=
    (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
  omega

/-- The zero word is not marked-close when `A > d`: a degree-`d`
polynomial has at most `d` roots in the domain. -/
lemma not_markedClose_zero (domain : ι ↪ F) {d A : ℕ} (hA : d < A) :
    ¬ MarkedClose domain d A (0 : ι → F) := by
  rintro ⟨P, hP, hcard⟩
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0] at hP
    simp at hP
  have hnat : P.natDegree = d :=
    Polynomial.natDegree_eq_of_degree_eq_some hP
  have hsub : (ReedSolomon.polynomialAgreementSet domain (0 : ι → F) P).image domain
      ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    have := (ReedSolomon.mem_polynomialAgreementSet domain (0 : ι → F) P i).mp hi
    simpa using this
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ domain.injective] at hle
  have hroots := (Multiset.toFinset_card_le P.roots).trans
    (Polynomial.card_roots' _)
  omega

/-! ### The induction: no full marked line when `m > 2e`

`P(e)`: for every domain, `1 ≤ d`, `n - d > 2e`, there is no full marked
line at radius `e`.  Ordinary induction on `e`, generalising the domain
(the puncture step changes it).  The base case is proved here; the step
is assembled from `locator_trichotomy` (blocker (2): the Hankel-minor
locator construction and reparametrisation), using Muse 4's
`StripLocator.z_empty_contradiction` and
`StripLocator.not_forall_eval_eq_zero` for the counting branches. -/

/-- Extension of a word `ι → F` to `F → F` along the domain embedding
(arbitrary off the domain). -/
noncomputable def extWord (domain : ι ↪ F) (w : ι → F) : F → F :=
  fun x => if h : ∃ i, domain i = x then w h.choose else 0

lemma extWord_apply (domain : ι ↪ F) (w : ι → F) (i : ι) :
    extWord domain w (domain i) = w i := by
  classical
  unfold extWord
  rw [dif_pos ⟨i, rfl⟩]
  congr 1
  apply domain.injective
  exact Exists.choose_spec (p := fun j => domain j = domain i) ⟨i, rfl⟩

/-- Support over the domain image counts disagreements over `ι`. -/
lemma support_card_image (domain : ι ↪ F) {w : ι → F} {w' : F → F}
    (hw : ∀ i, w' (domain i) = w i) (P : F[X]) :
    ((Finset.univ.image domain).filter
        (fun x => w' x ≠ P.eval x)).card
      = (Finset.univ.filter
          (fun i => w i ≠ P.eval (domain i))).card := by
  classical
  have hset : (Finset.univ.image domain).filter
        (fun x => w' x ≠ P.eval x)
      = (Finset.univ.filter
          (fun i => w i ≠ P.eval (domain i))).image domain := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨i, hx⟩, h⟩
      subst hx
      exact ⟨i, by rwa [hw i] at h, rfl⟩
    · rintro ⟨i, h, hx⟩
      subst hx
      exact ⟨⟨i, rfl⟩, by rwa [hw i]⟩
  rw [hset, Finset.card_image_of_injective _ domain.injective]

lemma agree_add_support (domain : ι ↪ F) (w : ι → F) (P : F[X]) :
    (ReedSolomon.polynomialAgreementSet domain w P).card
      + (Finset.univ.filter
          (fun i => w i ≠ P.eval (domain i))).card
      = Fintype.card ι := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι))
    (p := fun i => P.eval (domain i) = w i)
  have hneg : Finset.univ.filter
        (fun i => ¬ P.eval (domain i) = w i)
      = Finset.univ.filter (fun i => w i ≠ P.eval (domain i)) := by
    apply Finset.filter_congr
    intro i _
    simp [ne_comm]
  rw [hneg, Finset.card_univ] at h
  exact h

/-- A support bound over the domain image is marked-closeness. -/
lemma markedClose_of_support (domain : ι ↪ F) {d e : ℕ}
    (hd : 1 ≤ d) (he : e ≤ Fintype.card ι) {w : ι → F} {w' : F → F}
    (hw : ∀ i, w' (domain i) = w i)
    (h : ∃ P : F[X], P.natDegree = d ∧
      ((Finset.univ.image domain).filter
        (fun x => w' x ≠ P.eval x)).card ≤ e) :
    MarkedClose domain d (Fintype.card ι - e) w := by
  obtain ⟨P, hPnat, hsupp⟩ := h
  have hP0 : P ≠ 0 := by
    intro h0
    rw [h0] at hPnat
    simp at hPnat
    omega
  refine ⟨P, ?_, ?_⟩
  · rw [degree_eq_natDegree hP0, hPnat]
  · have hsupp' : (Finset.univ.filter
          (fun i => w i ≠ P.eval (domain i))).card ≤ e := by
      rwa [support_card_image domain hw P] at hsupp
    have hsum := agree_add_support domain w P
    omega

/-- Marked-closeness gives a support bound over the domain image. -/
lemma support_of_markedClose (domain : ι ↪ F) {d e : ℕ}
    (he : e ≤ Fintype.card ι) {w : ι → F} {w' : F → F}
    (hw : ∀ i, w' (domain i) = w i)
    (h : MarkedClose domain d (Fintype.card ι - e) w) :
    ∃ P : F[X], P.natDegree = d ∧
      ((Finset.univ.image domain).filter
        (fun x => w' x ≠ P.eval x)).card ≤ e := by
  obtain ⟨P, hPdeg, hagree⟩ := h
  refine ⟨P, natDegree_eq_of_degree_eq_some hPdeg, ?_⟩
  rw [support_card_image domain hw P]
  have hsum := agree_add_support domain w P
  have hagree_le : (ReedSolomon.polynomialAgreementSet domain w P).card
      ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  omega

/-- `MarkedLine` over the domain image is a full marked line. -/
lemma fullMarkedLine_of_markedLine (domain : ι ↪ F) {d e : ℕ}
    (hd : 1 ≤ d) (he : e ≤ Fintype.card ι) {f g : ι → F}
    (h : StripTrichotomy.MarkedLine (Finset.univ.image domain) d e
      (extWord domain f) (extWord domain g)) :
    FullMarkedLine domain d e f g := by
  obtain ⟨hclose, hendpoint⟩ := h
  constructor
  · intro T
    refine markedClose_of_support domain hd he
      (w := lineWord f g T)
      (w' := fun x => extWord domain f x + T * extWord domain g x)
      (fun i => by simp [lineWord, extWord_apply]) ?_
    exact hclose T
  · exact markedClose_of_support domain hd he
      (fun i => extWord_apply domain g i) hendpoint

/-- A full marked line is `MarkedLine` over the domain image. -/
lemma markedLine_of_fullMarkedLine (domain : ι ↪ F) {d e : ℕ}
    (he : e ≤ Fintype.card ι) {f g : ι → F}
    (h : FullMarkedLine domain d e f g) :
    StripTrichotomy.MarkedLine (Finset.univ.image domain) d e
      (extWord domain f) (extWord domain g) := by
  obtain ⟨hclose, hendpoint⟩ := h
  constructor
  · intro T
    refine support_of_markedClose domain he
      (w := lineWord f g T)
      (w' := fun x => extWord domain f x + T * extWord domain g x)
      (fun i => by simp [lineWord, extWord_apply]) ?_
    exact hclose T
  · exact support_of_markedClose domain he
      (fun i => extWord_apply domain g i) hendpoint

/-- `MarkedLine` depends only on the values of the words on `D`. -/
lemma markedLine_congr {D : Finset F} {d e : ℕ} {f₁ g₁ f₂ g₂ : F → F}
    (hf : ∀ x ∈ D, f₁ x = f₂ x) (hg : ∀ x ∈ D, g₁ x = g₂ x)
    (h : StripTrichotomy.MarkedLine D d e f₁ g₁) :
    StripTrichotomy.MarkedLine D d e f₂ g₂ := by
  obtain ⟨hclose, hendpoint⟩ := h
  constructor
  · intro T
    obtain ⟨P, hP, hcard⟩ := hclose T
    refine ⟨P, hP, ?_⟩
    have hfilter : D.filter (fun x => f₂ x + T * g₂ x ≠ P.eval x)
        = D.filter (fun x => f₁ x + T * g₁ x ≠ P.eval x) := by
      apply Finset.filter_congr
      intro x hx
      rw [hf x hx, hg x hx]
    rw [hfilter]
    exact hcard
  · obtain ⟨P, hP, hcard⟩ := hendpoint
    refine ⟨P, hP, ?_⟩
    have hfilter : D.filter (fun x => g₂ x ≠ P.eval x)
        = D.filter (fun x => g₁ x ≠ P.eval x) := by
      apply Finset.filter_congr
      intro x hx
      rw [hg x hx]
    rw [hfilter]
    exact hcard

/-- Discharge `hconstruction` from Muse 4's locator construction. -/
lemma locatorConstruction_holds :
    StripTrichotomy.LocatorConstruction (F := F) := by
  intro D d e f g E Eg hd hde hclose hendpoint
  obtain ⟨l, p, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -, h12⟩ :=
    StripConstruction.exists_locator hd hde hclose hendpoint
  exact ⟨l, p, a, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩


/-- Locator trichotomy (former blocker 2, now proved) (Muse 4 construction + glue).**
Given a full marked line at radius `e + 1` with `n - d > 2(e + 1)`,
exactly one of the following descent/counting outcomes holds.  This is
the statement the Hankel-minor locator `L(T, X)` must supply, via:
unique close codewords and error supports `E T`, `E g` (distance
`m > 2e`); reparametrisation to two support-`e` endpoints (or the
unique one at infinity); abstract locator properties (L1)–(L5) for
`p x = T ↦ L(T, x)`; the zero / exactly-one / at-least-two trichotomy
on support-`e` points; and, in the at-least-two case, the `Z`-nonempty
puncture descent versus the `Z`-empty counting data.  The four branches
are respectively: zero-case descent (same domain, radius `e`),
puncture descent (domain minus one point, radius `e`), exactly-one
contradiction data, and `Z`-empty counting data in the exact form
consumed by `StripLocator.z_empty_contradiction`. -/
theorem locator_trichotomy (domain : ι ↪ F) {d e : ℕ} (hd : 1 ≤ d)
    (hm : 2 * (e + 1) < Fintype.card ι - d) {f g : ι → F}
    (hline : FullMarkedLine domain d (e + 1) f g) :
    (∃ f' g' : ι → F, FullMarkedLine domain d e f' g') ∨
    (∃ (ι' : Type*) (_ : Fintype ι') (domain' : ι' ↪ F) (f' g' : ι' → F),
      Fintype.card ι' = Fintype.card ι - 1 ∧
      2 * e < Fintype.card ι' - d ∧
      FullMarkedLine domain' d e f' g') ∨
    (∃ p : F[X], p ≠ 0 ∧ p.natDegree ≤ e + 1 ∧ ∀ T : F, p.eval T = 0) ∨
    (∃ (D Eg G B : Finset F) (E : F → Finset F) (p : F → F[X]),
      D.card = Fintype.card ι ∧ Eg ⊆ D ∧ Eg.card = e + 1 ∧
      Disjoint G B ∧ G.card + B.card = Fintype.card F ∧
      (∀ T ∈ G, E T ⊆ D ∧ (E T).card = e + 1) ∧
      (∀ x ∈ D, p x ≠ 0) ∧
      (∀ x ∈ D, (p x).natDegree ≤ if x ∈ Eg then e else e + 1) ∧
      (∀ T ∈ G, ∀ x ∈ D, x ∈ E T → (p x).eval T = 0) ∧
      (∀ T ∈ B, ∀ x ∈ D, (p x).eval T = 0)) := by
  classical
  set D : Finset F := Finset.univ.image domain with hD
  have hDcard : D.card = Fintype.card ι := by
    rw [hD, Finset.card_image_of_injective _ domain.injective,
      Finset.card_univ]
  have he1 : e + 1 ≤ Fintype.card ι := by omega
  have hline' := markedLine_of_fullMarkedLine domain he1 hline
  have hde : d + 2 * (e + 1) < D.card := by rw [hDcard]; omega
  rcases StripTrichotomy.locator_trichotomy locatorConstruction_holds
      hd hde hline' with h | h | h | h
  · -- (a) Same domain, radius `e`.
    exact Or.inl ⟨f, g, fullMarkedLine_of_markedLine domain hd (by omega) h⟩
  · -- (b) Punctured domain.  The existential index type has its own
    -- universe, so use `ULift (Fin (n - 1))` enumerating `D.erase z`.
    obtain ⟨z, hzD, hline'', hcard'', hineq⟩ := h
    rw [hD] at hzD
    obtain ⟨i0, -, hi0⟩ := Finset.mem_image.mp hzD
    subst hi0
    have herase : (D.erase (domain i0)).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (by
        rw [hD]
        exact Finset.mem_image.mpr ⟨i0, Finset.mem_univ i0, rfl⟩),
        hDcard]
    have hequiv : Fin (Fintype.card ι - 1) ≃ ↥(D.erase (domain i0)) :=
      (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe]; exact herase)).symm
    let emb : ULift (Fin (Fintype.card ι - 1)) ↪ F :=
      ⟨fun i => (hequiv i.down : F), by
        intro a b hab
        apply ULift.ext
        exact hequiv.apply_eq_iff_eq.mp (Subtype.ext hab)⟩
    have hemb : ∀ i, emb i = (hequiv i.down : F) := fun i => rfl
    refine Or.inr (Or.inl ⟨ULift (Fin (Fintype.card ι - 1)),
      inferInstance, emb,
      fun i => extWord domain f (emb i),
      fun i => extWord domain g (emb i), ?_, ?_, ?_⟩)
    · simp
    · simp only [Fintype.card_ulift, Fintype.card_fin]
      omega
    · have himage : Finset.univ.image emb = D.erase (domain i0) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hx⟩
          subst hx
          rw [hemb]
          exact (hequiv i.down).2
        · intro hx
          exact ⟨ULift.up (hequiv.symm ⟨x, hx⟩), by
            rw [hemb]; simp⟩
      refine fullMarkedLine_of_markedLine _ hd ?_ ?_
      · simp
        omega
      · rw [himage]
        refine markedLine_congr (D := D.erase (domain i0)) ?_ ?_ hline''
        · intro x hx
          obtain ⟨i, -, hx'⟩ := Finset.mem_image.mp (himage.symm ▸ hx)
          subst hx'
          exact (extWord_apply emb (fun i => extWord domain f (emb i)) i).symm
        · intro x hx
          obtain ⟨i, -, hx'⟩ := Finset.mem_image.mp (himage.symm ▸ hx)
          subst hx'
          exact (extWord_apply emb (fun i => extWord domain g (emb i)) i).symm
  · -- (c) Exactly-one contradiction data, unchanged.
    exact Or.inr (Or.inr (Or.inl h))
  · -- (d) Counting data; supply `D` and adjust the cap `e + 1 - 1 = e`.
    obtain ⟨Eg, G, B, E, p, hEgD, hEg, hGB, hGBcard, hE, hp, hcap,
      hgood, hbad⟩ := h
    refine Or.inr (Or.inr (Or.inr ⟨D, Eg, G, B, E, p, hDcard, hEgD, hEg,
      hGB, hGBcard, hE, hp, ?_, hgood, hbad⟩))
    intro x hx
    have := hcap x hx
    by_cases hxEg : x ∈ Eg <;> simp [hxEg] at this ⊢ <;> omega

/-- No full marked line at radius `e` when `m = n - d > 2e`, `1 ≤ d`.
This closes the gap `2e < m ≤ 3e` as well as `m > 3e`: the induction
descends `e → e - 1` in both the zero and puncture cases. -/
theorem no_full_marked_line : ∀ (e : ℕ) {ι : Type*} [Fintype ι]
    (domain : ι ↪ F) {d : ℕ}, 1 ≤ d → 2 * e < Fintype.card ι - d →
    ∀ f g : ι → F, ¬ FullMarkedLine domain d e f g := by
  intro e
  induction e with
  | zero =>
    intro ι _ domain d _hd hm f g hline
    obtain ⟨hfin, hg⟩ := hline
    -- Agreement threshold is `n - 0 = n`: everything agrees everywhere.
    obtain ⟨Pf, hPfdeg, hPfcard⟩ := hfin 0
    obtain ⟨Pg, hPgdeg, hPgcard⟩ := hg
    simp only [Nat.sub_zero] at hPfcard hPgcard
    have hf : ∀ i, Pf.eval (domain i) = f i := by
      have h := eval_eq_of_card_agreement_ge domain (lineWord f g 0) Pf hPfcard
      intro i
      have := h i
      simpa [lineWord] using this
    have hgev : ∀ i, Pg.eval (domain i) = g i :=
      eval_eq_of_card_agreement_ge domain g Pg hPgcard
    have hn : d < Fintype.card ι := by omega
    have hcoeffg : Pg.coeff d ≠ 0 :=
      Polynomial.coeff_ne_zero_of_eq_degree hPgdeg
    -- The finite point where the leading coefficient vanishes.
    set T₀ : F := -Pf.coeff d / Pg.coeff d with hT₀
    obtain ⟨P, hPdeg, hPcard⟩ := hfin T₀
    simp only [Nat.sub_zero] at hPcard
    have hPev : ∀ i, P.eval (domain i) = lineWord f g T₀ i :=
      eval_eq_of_card_agreement_ge domain (lineWord f g T₀) P hPcard
    have hnatP : P.natDegree = d :=
      Polynomial.natDegree_eq_of_degree_eq_some hPdeg
    have hnatPf : Pf.natDegree = d :=
      Polynomial.natDegree_eq_of_degree_eq_some hPfdeg
    have hnatPg : Pg.natDegree = d :=
      Polynomial.natDegree_eq_of_degree_eq_some hPgdeg
    have hPeq : P = Pf + Polynomial.C T₀ * Pg := by
      refine eq_of_eval_eq_on_domain domain (d := d) hnatP.le ?_ hn ?_
      · exact (Polynomial.natDegree_add_le _ _).trans
          (max_le hnatPf.le
            ((Polynomial.natDegree_C_mul_le T₀ Pg).trans hnatPg.le))
      · intro i
        rw [hPev i]
        simp [lineWord, hf i, hgev i]
    have hcoeffP : P.coeff d ≠ 0 :=
      Polynomial.coeff_ne_zero_of_eq_degree hPdeg
    apply hcoeffP
    rw [hPeq]
    simp [Polynomial.coeff_add, Polynomial.coeff_C_mul, hT₀, hcoeffg]
  | succ e ih =>
    intro ι _ domain d hd hm f g hline
    rcases locator_trichotomy domain hd hm hline with
      ⟨f', g', h'⟩ | ⟨ι', _, domain', f', g', _hcard, hm', h'⟩ |
      ⟨p, hp0, hpdeg, hpall⟩ |
      ⟨D, Eg, G, B, E, p, hD, hEgD, hEg, hGB, hGBcard, hE, hp, hcap,
        hgood, hbad⟩
    · -- Zero case: descent on the same domain.
      exact ih domain hd (by omega) f' g' h'
    · -- Z-nonempty: puncture descent.
      exact ih domain' hd hm' f' g' h'
    · -- Exactly one support-`e` point: locator vanishes at all finite
      -- points but is nonzero of degree `≤ e + 1 < q`.
      have hq : e + 1 < Fintype.card F := by
        have hle : Fintype.card ι ≤ Fintype.card F :=
          Fintype.card_le_of_injective domain domain.injective
        omega
      exact StripLocator.not_forall_eval_eq_zero hp0 hpdeg hq hpall
    · -- Z-empty: Muse 4's counting contradiction.
      have hle : Fintype.card ι ≤ Fintype.card F :=
        Fintype.card_le_of_injective domain domain.injective
      exact StripLocator.z_empty_contradiction (e := e + 1)
        (n := Fintype.card ι) (q := Fintype.card F)
        (by omega) (by omega) hle hD hEgD hEg hGB hGBcard hE hp
        (fun x hx => by
          have := hcap x hx
          by_cases hxEg : x ∈ Eg <;> simp [hxEg] at this ⊢ <;> omega)
        hgood hbad

/-! ### Reduction to the marked-line count -/

open Classical in
/-- Exceptional-challenge count for one word pair. -/
noncomputable def excCount (domain : ι ↪ F) (d A s : ℕ) (f g : ι → F) : ℕ :=
  #{c : F × F × F | ∃ P,
    ReedSolomon.IsEqualDegreeExceptional domain f g d A s c.1 c.2.1 c.2.2 P}

open Classical in
/-- `I(g)`: whether the endpoint `g` is marked-close. -/
noncomputable def Ival (domain : ι ↪ F) (d A : ℕ) (g : ι → F) : ℕ :=
  if MarkedClose domain d A g then 1 else 0

open Classical in
/-- `N1`: number of marked-close finite points `f + lam g`. -/
noncomputable def N1val (domain : ι ↪ F) (d A : ℕ) (f g : ι → F) : ℕ :=
  (Finset.univ.filter
    (fun lam : F => MarkedClose domain d A (lineWord f g lam))).card

/-- Interpolation on `S` (`|S| ≤ d - 1`) with prescribed `X^(d-1)`
coefficient: Lagrange interpolant plus a multiple of
`X^(d-1-|S|) * ∏_{i ∈ S} (X - x_i)`, monic of degree `d - 1` and
vanishing on `S`. -/
lemma interp_prescribe (domain : ι ↪ F) {d : ℕ} (hd : 1 ≤ d)
    {S : Finset ι} (hS : S.card ≤ d - 1) (v : ι → F) (c : F) :
    ∃ H : F[X], H.degree < d ∧ (∀ i ∈ S, H.eval (domain i) = v i) ∧
      H.coeff (d - 1) = c := by
  classical
  set H0 := Lagrange.interpolate S domain v with hH0
  have hinj : Set.InjOn domain S := fun i _ j _ h => domain.injective h
  have hH0deg : H0.degree < ((d - 1 : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le (Lagrange.degree_interpolate_lt v hinj)
      (by exact_mod_cast hS)
  set R : F[X] := ∏ i ∈ S, (X - C (domain i)) with hR
  have hRmonic : R.Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hRnat : R.natDegree = S.card := by
    rw [hR, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero _)]
    simp
  set Q : F[X] := X ^ (d - 1 - S.card) * R with hQ
  have hQmonic : Q.Monic := (monic_X_pow _).mul hRmonic
  have hQnat : Q.natDegree = d - 1 := by
    rw [hQ, (monic_X_pow _).natDegree_mul hRmonic, natDegree_X_pow, hRnat]
    omega
  refine ⟨H0 + C c * Q, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_lt_of_le hH0deg (by exact_mod_cast Nat.sub_le d 1)
    · rw [← smul_eq_C_mul]
      refine lt_of_le_of_lt (degree_smul_le c Q) ?_
      rw [degree_eq_natDegree hQmonic.ne_zero, hQnat]
      exact_mod_cast Nat.sub_lt hd (by omega)
  · intro i hi
    have hQeval : Q.eval (domain i) = 0 := by
      rw [hQ, eval_mul, hR, eval_prod]
      exact mul_eq_zero_of_right _
        (Finset.prod_eq_zero hi (by simp))
    rw [eval_add, eval_mul, eval_C, hQeval, mul_zero, add_zero, hH0]
    exact Lagrange.eval_interpolate_at_node v hinj hi
  · have hcoeffQ : Q.coeff (d - 1) = 1 := by
      rw [← hQnat]; exact hQmonic.coeff_natDegree
    simp [coeff_add, coeff_eq_zero_of_degree_lt hH0deg, hcoeffQ]

/-- Loss witness: if `β * c = P.coeff d` for some `c` (always when
`β ≠ 0`; when `β = 0` this says `P.coeff d = 0`), then `P` is not
exceptional.  Interpolate `H = f + θg` on `S ⊆ Agree`, `|S| = n - s`,
with `H.coeff (d-1) = c`; then `G₀ = P - (α + βX) H` has degree `< d`
(the `X^d` coefficient cancels) and `G₀ = g`, `F₀ = H - θ G₀ = f` on
`S`, so the loss is at most `n - |S| ≤ s`. -/
lemma not_exceptional_of_coeff (domain : ι ↪ F) {d A s : ℕ}
    (hd : 1 ≤ d) (hA : d < A) (hs : Fintype.card ι < d + s)
    {f g : ι → F} {θ α β : F} {P : F[X]}
    (hPdeg : P.degree ≤ d)
    (hPA : A ≤ (ReedSolomon.polynomialAgreementSet domain
      (ReedSolomon.equalDegreeWord domain f g θ α β) P).card)
    (hc : ∃ c : F, β * c = P.coeff d) :
    ¬ ReedSolomon.IsEqualDegreeExceptional domain f g d A s θ α β P := by
  classical
  rintro ⟨-, -, hloss⟩
  set Ag := ReedSolomon.polynomialAgreementSet domain
    (ReedSolomon.equalDegreeWord domain f g θ α β) P with hAg
  set k := Fintype.card ι - s with hk
  have hkA : k ≤ Ag.card := by
    have : k < d := by omega
    omega
  obtain ⟨S, hSAg, hScard⟩ := Finset.exists_subset_card_eq hkA
  obtain ⟨c, hc⟩ := hc
  obtain ⟨H, hHdeg, hHeval, hHcoeff⟩ := interp_prescribe domain hd
    (S := S) (by rw [hScard]; omega) (fun i => f i + θ * g i) c
  set G0 : F[X] := P - ReedSolomon.affineMultiplier α β * H with hG0
  set F0 : F[X] := H - C θ * G0 with hF0
  have haffcoeff : ∀ m : ℕ,
      (ReedSolomon.affineMultiplier α β * H).coeff m
        = α * H.coeff m + β * (if m = 0 then 0 else H.coeff (m - 1)) := by
    intro m
    cases m with
    | zero =>
      simp [ReedSolomon.affineMultiplier, add_mul, mul_assoc]
    | succ m =>
      simp [ReedSolomon.affineMultiplier, add_mul, mul_assoc,
        coeff_add, coeff_C_mul]
  have hG0deg : G0.degree < d := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    have hm1 : m ≠ 0 := by omega
    have hHm : H.coeff m = 0 :=
      coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hHdeg (by exact_mod_cast hm))
    rw [hG0, coeff_sub, haffcoeff m, if_neg hm1, hHm]
    by_cases hmd : m = d
    · subst hmd
      rw [hHcoeff, ← hc]; ring
    · have hPm : P.coeff m = 0 :=
        coeff_eq_zero_of_degree_lt (lt_of_le_of_lt hPdeg (by exact_mod_cast by omega))
      have hHm1 : H.coeff (m - 1) = 0 :=
        coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hHdeg (by exact_mod_cast by omega))
      rw [hPm, hHm1]; ring
  have hF0deg : F0.degree < d := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt hHdeg ?_)
    rw [← smul_eq_C_mul]
    exact lt_of_le_of_lt (degree_smul_le θ G0) hG0deg
  have hPeq : P = G0 + ReedSolomon.affineMultiplier α β * (F0 + C θ * G0) := by
    have hFH : F0 + C θ * G0 = H := by rw [hF0]; ring
    rw [hFH, hG0]; ring
  have hbad_le : ({i ∈ Ag | F0.eval (domain i) ≠ f i ∨
        G0.eval (domain i) ≠ g i}).card ≤ s := by
    have hsub : {i ∈ Ag | F0.eval (domain i) ≠ f i ∨
          G0.eval (domain i) ≠ g i} ⊆ Ag \ S := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_sdiff]
      refine ⟨hi.1, fun hiS => ?_⟩
      have hPev : P.eval (domain i)
          = g i + (α + β * domain i) * (f i + θ * g i) := by
        have h := (ReedSolomon.mem_polynomialAgreementSet domain
          (ReedSolomon.equalDegreeWord domain f g θ α β) P i).mp hi.1
        rw [h]
        rfl
      have hG0ev : G0.eval (domain i) = g i := by
        rw [hG0, eval_sub, eval_mul, ReedSolomon.eval_affineMultiplier,
          hHeval i hiS, hPev]
        ring
      have hF0ev : F0.eval (domain i) = f i := by
        rw [hF0, eval_sub, eval_mul, eval_C, hHeval i hiS, hG0ev]
        ring
      exact hi.2.elim (fun h => h hF0ev) (fun h => h hG0ev)
    calc ({i ∈ Ag | F0.eval (domain i) ≠ f i ∨
            G0.eval (domain i) ≠ g i}).card
        ≤ (Ag \ S).card := Finset.card_le_card hsub
      _ = Ag.card - k := by
          rw [Finset.card_sdiff_of_subset hSAg, hScard]
      _ ≤ s := by
          have hAgn : Ag.card ≤ Fintype.card ι := by
            rw [← Finset.card_univ]
            exact Finset.card_le_card (Finset.subset_univ _)
          omega
  have := hloss F0 G0 hF0deg hG0deg hPeq
  omega

/-- Beta-zero reduction: a challenge is exceptional iff `β = 0` and
`g + α (f + θ g)` is marked-close. -/
lemma exceptional_iff (domain : ι ↪ F) {d A s : ℕ}
    (hd : 1 ≤ d) (hA : d < A) (hs : Fintype.card ι < d + s)
    {f g : ι → F} {θ α β : F} :
    (∃ P, ReedSolomon.IsEqualDegreeExceptional domain f g d A s θ α β P)
      ↔ β = 0 ∧ MarkedClose domain d A
          (fun i => g i + α * (f i + θ * g i)) := by
  classical
  constructor
  · rintro ⟨P, hPdeg, hPA, hloss⟩
    have hβ : β = 0 := by
      by_contra hβ
      exact not_exceptional_of_coeff domain hd hA hs hPdeg hPA
        ⟨P.coeff d / β, by field_simp⟩ ⟨hPdeg, hPA, hloss⟩
    have hcoeff : P.coeff d ≠ 0 := by
      intro h0
      exact not_exceptional_of_coeff domain hd hA hs hPdeg hPA
        ⟨0, by rw [h0]; ring⟩ ⟨hPdeg, hPA, hloss⟩
    refine ⟨hβ, P, degree_eq_of_le_of_coeff_ne_zero hPdeg hcoeff, ?_⟩
    have hword : ReedSolomon.equalDegreeWord domain f g θ α β
        = fun i => g i + α * (f i + θ * g i) := by
      funext i
      simp [ReedSolomon.equalDegreeWord, hβ]
    rwa [hword] at hPA
  · rintro ⟨hβ, P, hPdeg, hPA⟩
    refine ⟨P, hPdeg.le, ?_, ?_⟩
    · have hword : ReedSolomon.equalDegreeWord domain f g θ α β
          = fun i => g i + α * (f i + θ * g i) := by
        funext i
        simp [ReedSolomon.equalDegreeWord, hβ]
      rwa [hword]
    · intro F0 G0 hF hG hPeq
      exfalso
      have hdeglt : (G0 + ReedSolomon.affineMultiplier α β
          * (F0 + C θ * G0)).degree < d := by
        have hinner : (F0 + C θ * G0).degree < d := by
          refine lt_of_le_of_lt (degree_add_le _ _) (max_lt hF ?_)
          rw [← smul_eq_C_mul]
          exact lt_of_le_of_lt (degree_smul_le θ G0) hG
        refine lt_of_le_of_lt (degree_add_le _ _) (max_lt hG ?_)
        have haff : ReedSolomon.affineMultiplier α β = C α := by
          simp [ReedSolomon.affineMultiplier, hβ]
        rw [haff, ← smul_eq_C_mul]
        exact lt_of_le_of_lt (degree_smul_le α _) hinner
      rw [← hPeq, hPdeg] at hdeglt
      exact lt_irrefl _ hdeglt

/-- Marked-closeness is invariant under nonzero scaling of the word. -/
lemma markedClose_mul_word (domain : ι ↪ F) {d A : ℕ} {α : F}
    (hα : α ≠ 0) {w : ι → F} :
    MarkedClose domain d A (fun i => α * w i)
      ↔ MarkedClose domain d A w := by
  constructor
  · rintro ⟨P, hP, hcard⟩
    refine ⟨C α⁻¹ * P, by rw [degree_C_mul (inv_ne_zero hα), hP], ?_⟩
    have hset : ReedSolomon.polynomialAgreementSet domain w (C α⁻¹ * P)
        = ReedSolomon.polynomialAgreementSet domain (fun i => α * w i) P := by
      ext i
      simp only [ReedSolomon.mem_polynomialAgreementSet, eval_mul, eval_C]
      constructor
      · intro h
        rw [← h]
        field_simp
      · intro h
        rw [h]
        field_simp
    rwa [hset]
  · rintro ⟨P, hP, hcard⟩
    refine ⟨C α * P, by rw [degree_C_mul hα, hP], ?_⟩
    have hset : ReedSolomon.polynomialAgreementSet domain
          (fun i => α * w i) (C α * P)
        = ReedSolomon.polynomialAgreementSet domain w P := by
      ext i
      simp only [ReedSolomon.mem_polynomialAgreementSet, eval_mul, eval_C]
      constructor
      · intro h
        have h' : α * (P.eval (domain i)) = α * w i := h
        exact mul_left_cancel₀ hα h'
      · intro h
        rw [h]
    rwa [hset]


/-- **Blocker (1) — beta=0 reduction.**  In the strip regime
`1 ≤ d < A ≤ n < d + s`, a challenge `(θ, α, β)` is exceptional iff
`β = 0` and `g + α • (f + θ • g)` is marked-close; counting the fibres
(`α = 0`: `q` values of `θ`, word `g`; `α ≠ 0`: `lam = θ + 1/α` runs
over `F`, word a nonzero scalar multiple of `f + lam g`) gives
`excCount = q * I(g) + (q - 1) * N1`.  The proof obligation is the
interpolation step: for `β ≠ 0` (resp. `β = 0`, degree `< d`
candidate) a loss witness exists on a set `S` of size
`max (n - s) 0 ≤ d - 1` inside the agreement set, prescribing
`H = F₀ + θ G₀` on `S` and its leading coefficient. -/
theorem reduction_count (domain : ι ↪ F) {d A s : ℕ} (hd : 1 ≤ d)
    (hA : d < A) (hAn : A ≤ Fintype.card ι)
    (hs : Fintype.card ι < d + s) (f g : ι → F) :
    excCount domain d A s f g
      = Fintype.card F * Ival domain d A g
        + (Fintype.card F - 1) * N1val domain d A f g := by
  classical
  -- Exceptional challenges are exactly `β = 0` with marked-close word.
  have hexccard : excCount domain d A s f g
      = (Finset.univ.filter (fun c : F × F × F => c.2.2 = 0 ∧
          MarkedClose domain d A
            (fun i => g i + c.2.1 * (f i + c.1 * g i)))).card := by
    unfold excCount
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact exceptional_iff domain hd hA hs
  rw [hexccard,
    Finset.card_eq_sum_card_fiberwise (f := fun c : F × F × F => c.2.1)
      (t := Finset.univ) (fun c _ => Finset.mem_univ _),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  -- Fibre over `α ≠ 0`: `(θ, α, 0)` with `f + (θ + α⁻¹) g` marked-close.
  have hfiber : ∀ α : F, α ≠ 0 →
      ({c ∈ Finset.univ.filter (fun c : F × F × F => c.2.2 = 0 ∧
            MarkedClose domain d A
              (fun i => g i + c.2.1 * (f i + c.1 * g i)))
          | c.2.1 = α}).card
        = N1val domain d A f g := by
    intro α hα
    unfold N1val
    refine Finset.card_bij' (fun c _ => c.1 + α⁻¹)
      (fun lam _ => (lam - α⁻¹, α, 0)) ?_ ?_ ?_ ?_
    · rintro ⟨θ, α', β⟩ hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨⟨hβ, hmarked⟩, hα'⟩ := hc
      subst hα'
      show θ + α'⁻¹ ∈ Finset.univ.filter
        (fun lam => MarkedClose domain d A (lineWord f g lam))
      rw [Finset.mem_filter]
      have hword : (fun i => g i + α' * (f i + θ * g i))
          = fun i => α' * lineWord f g (θ + α'⁻¹) i := by
        funext i
        simp only [lineWord]
        have hαα : α' * α'⁻¹ = 1 := mul_inv_cancel₀ hα
        linear_combination -(g i) * hαα
      rw [hword] at hmarked
      exact ⟨Finset.mem_univ _, (markedClose_mul_word domain hα).mp hmarked⟩
    · intro lam hlam
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlam
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨rfl, ?_⟩⟩, rfl⟩
      have hword : (fun i => g i + α * (f i + (lam - α⁻¹) * g i))
          = fun i => α * lineWord f g lam i := by
        funext i
        simp only [lineWord]
        have hαα : α * α⁻¹ = 1 := mul_inv_cancel₀ hα
        linear_combination -(g i) * hαα
      rw [hword]
      exact (markedClose_mul_word domain hα).mpr hlam
    · rintro ⟨θ, α', β⟩ hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨⟨hβ, -⟩, hα'⟩ := hc
      subst hα'; subst hβ
      simp
    · intro lam _
      simp
  -- Fibre over `α = 0`: `(θ, 0, 0)` with `g` marked-close.
  have hfiber0 : ({c ∈ Finset.univ.filter (fun c : F × F × F => c.2.2 = 0 ∧
            MarkedClose domain d A
              (fun i => g i + c.2.1 * (f i + c.1 * g i)))
          | c.2.1 = 0}).card
        = Fintype.card F * Ival domain d A g := by
    by_cases hg : MarkedClose domain d A g
    · have hI : Ival domain d A g = 1 := by
        unfold Ival; rw [if_pos hg]
      rw [hI, mul_one]
      refine (Finset.card_bij' (fun c _ => c.1)
        (fun θ _ => (θ, 0, 0)) ?_ ?_ ?_ ?_).trans (Finset.card_univ)
      · rintro ⟨θ, α, β⟩ _
        exact Finset.mem_univ θ
      · intro θ _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ⟨rfl, ?_⟩⟩, rfl⟩
        have hword : (fun i => g i + (0 : F) * (f i + θ * g i)) = g := by
          funext i; simp
        rwa [hword]
      · rintro ⟨θ, α, β⟩ hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        obtain ⟨⟨hβ, -⟩, hα⟩ := hc
        subst hα; subst hβ
        rfl
      · intro θ _
        rfl
    · have hI : Ival domain d A g = 0 := by
        unfold Ival; rw [if_neg hg]
      rw [hI, mul_zero]
      rw [Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      rintro ⟨θ, α, β⟩ hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨⟨-, hmarked⟩, hα⟩ := hc
      subst hα
      apply hg
      have hword : (fun i => g i + (0 : F) * (f i + θ * g i)) = g := by
        funext i; simp
      rwa [hword] at hmarked
  rw [hfiber0]
  have hsum : ∑ α ∈ Finset.univ.erase (0 : F),
        ({c ∈ Finset.univ.filter (fun c : F × F × F => c.2.2 = 0 ∧
              MarkedClose domain d A
                (fun i => g i + c.2.1 * (f i + c.1 * g i)))
            | c.2.1 = α}).card
      = (Fintype.card F - 1) * N1val domain d A f g := by
    rw [Finset.sum_congr rfl (fun α hα =>
      hfiber α (Finset.mem_erase.mp hα).1)]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),
      Finset.card_univ, smul_eq_mul]
  rw [hsum]

/-! ### Attainment witnesses -/

/-- Lower-regime witness `f = g = X^d`: `I(g) = 1`, and
`f + lam g = (1 + lam) X^d` is marked-close iff `lam ≠ -1`, so
`N1 = q - 1` and the count is `q^2 - q + 1`. -/
lemma markedClose_lineWord_X_pow (domain : ι ↪ F) {d A : ℕ}
    (hA : d < A) (hAn : A ≤ Fintype.card ι) (lam : F) :
    MarkedClose domain d A
        (lineWord (wordOf domain (Polynomial.X ^ d))
          (wordOf domain (Polynomial.X ^ d)) lam)
      ↔ lam ≠ -1 := by
  constructor
  · intro h hlam
    subst hlam
    apply not_markedClose_zero domain hA
    obtain ⟨P, hP, hcard⟩ := h
    refine ⟨P, hP, ?_⟩
    have heq : lineWord (wordOf domain (Polynomial.X ^ d))
        (wordOf domain (Polynomial.X ^ d)) (-1) = (0 : ι → F) := by
      funext i
      simp [lineWord, wordOf]
    rwa [heq] at hcard
  · intro hlam
    have h1 : (1 : F) + lam ≠ 0 := by
      intro h
      apply hlam
      linear_combination h
    have hdeg : (Polynomial.C (1 + lam) * Polynomial.X ^ d).degree
        = (d : WithBot ℕ) := by
      rw [Polynomial.degree_C_mul h1, Polynomial.degree_X_pow]
    have h := markedClose_wordOf domain hdeg hAn
    obtain ⟨P, hP, hcard⟩ := h
    refine ⟨P, hP, ?_⟩
    have heq : wordOf domain (Polynomial.C (1 + lam) * Polynomial.X ^ d)
        = lineWord (wordOf domain (Polynomial.X ^ d))
            (wordOf domain (Polynomial.X ^ d)) lam := by
      funext i
      simp [wordOf, lineWord]
      ring
    rwa [heq] at hcard

/-- **Blocker (3) — witness set combinatorics.**  When `2A ≤ n + d`
there are agreement sets `T, Tg` of size `A` whose intersection has
size `≤ d`, hence is contained in a `d`-subset `I` of the domain.
Elementary subset counting; stated separately so the marked-close
verification below is complete. -/
theorem witness_sets [DecidableEq ι] {d A : ℕ} (hA : d < A) (hAn : A ≤ Fintype.card ι)
    (hreg : 2 * A ≤ Fintype.card ι + d) :
    ∃ T Tg I : Finset ι, T.card = A ∧ Tg.card = A ∧ I.card = d ∧
      T ∩ Tg ⊆ I := by
  classical
  set n := Fintype.card ι with hn
  obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι))
    (n := d) (by rw [Finset.card_univ]; omega)
  have hU : (Finset.univ \ I).card = n - d := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI]
  obtain ⟨X, hXU, hX⟩ := Finset.exists_subset_card_eq (s := Finset.univ \ I)
    (n := A - d) (by rw [hU]; omega)
  have hUX : ((Finset.univ \ I) \ X).card = n - A := by
    rw [Finset.card_sdiff_of_subset hXU, hU, hX]; omega
  obtain ⟨Y, hYUX, hY⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ \ I) \ X) (n := A - d) (by rw [hUX]; omega)
  have hYU : Y ⊆ Finset.univ \ I := hYUX.trans (Finset.sdiff_subset)
  have hdisjIX : Disjoint I X := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hiI := (Finset.mem_inter.mp hi).1
    have hiX := (Finset.mem_inter.mp hi).2
    exact (Finset.mem_sdiff.mp (hXU hiX)).2 hiI
  have hdisjIY : Disjoint I Y := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hiI := (Finset.mem_inter.mp hi).1
    have hiY := (Finset.mem_inter.mp hi).2
    exact (Finset.mem_sdiff.mp (hYU hiY)).2 hiI
  have hdisjXY : Disjoint X Y := by
    rw [Finset.disjoint_iff_inter_eq_empty]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hiX := (Finset.mem_inter.mp hi).1
    have hiY := (Finset.mem_inter.mp hi).2
    exact (Finset.mem_sdiff.mp (hYUX hiY)).2 hiX
  refine ⟨I ∪ X, I ∪ Y, I, ?_, ?_, hI, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisjIX, hI, hX]; omega
  · rw [Finset.card_union_of_disjoint hdisjIY, hI, hY]; omega
  · intro i hi
    have hi1 := (Finset.mem_inter.mp hi).1
    have hi2 := (Finset.mem_inter.mp hi).2
    rcases Finset.mem_union.mp hi1 with hiI | hiX
    · exact hiI
    · rcases Finset.mem_union.mp hi2 with hiI | hiY
      · exact hiI
      · exfalso
        have hmem : i ∈ X ∩ Y := Finset.mem_inter.mpr ⟨hiX, hiY⟩
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisjXY] at hmem
        exact Finset.notMem_empty i hmem

/-- Upper-regime piecewise witness, marked-close verification:
`f = X^d`, `g = 0` on `T` and `g = R` off `T`, where
`R = ∏_{i ∈ I} (X - x_i)` vanishes on `T ∩ Tg ⊆ I`.  Then `g` agrees
with `R` on `Tg` (`I(g) = 1`) and every `f + lam g` agrees with `X^d`
on `T` (`N1 = q`). -/
lemma piecewise_witness_marked [DecidableEq ι] (domain : ι ↪ F) {d A : ℕ}
    {T Tg I : Finset ι} (hT : T.card = A) (hTg : Tg.card = A)
    (hI : I.card = d) (hsub : T ∩ Tg ⊆ I) :
    MarkedClose domain d A
        (fun i => if i ∈ T then 0
          else (∏ j ∈ I, (Polynomial.X - Polynomial.C (domain j))).eval
            (domain i))
      ∧ ∀ lam : F, MarkedClose domain d A
          (lineWord (wordOf domain (Polynomial.X ^ d))
            (fun i => if i ∈ T then 0
              else (∏ j ∈ I,
                (Polynomial.X - Polynomial.C (domain j))).eval (domain i))
            lam) := by
  set R : F[X] := ∏ j ∈ I, (Polynomial.X - Polynomial.C (domain j)) with hR
  have hRdeg : R.degree = (d : WithBot ℕ) := by
    simp [hR, Polynomial.degree_prod, hI]
  have hRzero : ∀ i ∈ I, R.eval (domain i) = 0 := by
    intro i hi
    rw [hR, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  constructor
  · refine ⟨R, hRdeg, ?_⟩
    rw [← hTg]
    apply Finset.card_le_card
    intro i hi
    rw [ReedSolomon.mem_polynomialAgreementSet]
    by_cases hiT : i ∈ T
    · have hiI : i ∈ I := hsub (Finset.mem_inter.mpr ⟨hiT, hi⟩)
      simp [hiT, hRzero i hiI]
    · simp [hiT]
  · intro lam
    refine ⟨Polynomial.X ^ d, Polynomial.degree_X_pow d, ?_⟩
    rw [← hT]
    apply Finset.card_le_card
    intro i hi
    rw [ReedSolomon.mem_polynomialAgreementSet]
    simp [lineWord, wordOf, hi]

/-! ### Count bounds and final assembly -/

/-- Upper bound for one word pair, both regimes.  Exceeding
`q^2 - q + 1` in the `2A > n + d` regime would give a full marked line
at radius `e = n - A` with `m = n - d > 2e`, contradicting
`no_full_marked_line` (this is where the gap `2e < m ≤ 3e` is used). -/
lemma excCount_le (domain : ι ↪ F) {d A s : ℕ} (hd : 1 ≤ d)
    (hA : d < A) (hAn : A ≤ Fintype.card ι)
    (hs : Fintype.card ι < d + s) (f g : ι → F) :
    excCount domain d A s f g
      ≤ if 2 * A ≤ Fintype.card ι + d then Fintype.card F ^ 2
        else Fintype.card F ^ 2 - Fintype.card F + 1 := by
  classical
  rw [reduction_count domain hd hA hAn hs f g]
  set q := Fintype.card F with hq
  have hI : Ival domain d A g ≤ 1 := by
    show (if MarkedClose domain d A g then 1 else 0) ≤ 1
    split <;> omega
  have hN1 : N1val domain d A f g ≤ q := by
    unfold N1val
    calc (Finset.univ.filter
          (fun lam : F => MarkedClose domain d A (lineWord f g lam))).card
        ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = q := by rw [Finset.card_univ]
  by_cases hreg : 2 * A ≤ Fintype.card ι + d
  · rw [if_pos hreg]
    have h1 : q * Ival domain d A g ≤ q * 1 :=
      Nat.mul_le_mul_left q hI
    have h2 : (q - 1) * N1val domain d A f g ≤ (q - 1) * q :=
      Nat.mul_le_mul_left (q - 1) hN1
    have h3 := StripLocator.challenge_count_full (q := q)
    omega
  · rw [if_neg hreg]
    apply StripLocator.challenge_count_le hI hN1
    rintro ⟨hI1, hN1q⟩
    -- `I = 1` and `N1 = q` is a full marked line at radius `n - A`.
    have hg : MarkedClose domain d A g := by
      by_contra h
      unfold Ival at hI1
      rw [if_neg h] at hI1
      omega
    have hfin : ∀ lam : F, MarkedClose domain d A (lineWord f g lam) := by
      intro lam
      by_contra hlam
      have hsub : Finset.univ.filter
            (fun lam : F => MarkedClose domain d A (lineWord f g lam))
          ⊆ Finset.univ.erase lam := by
        intro μ hμ
        rw [Finset.mem_filter] at hμ
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ μ⟩
        intro hμlam
        subst hμlam
        exact hlam hμ.2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ lam),
        Finset.card_univ, ← hq] at hle
      have hN1q' : (Finset.univ.filter
            (fun lam : F => MarkedClose domain d A (lineWord f g lam))).card
          = q := hN1q
      rw [hN1q'] at hle
      have hqpos : 0 < q := Fintype.card_pos
      omega
    have hline : FullMarkedLine domain d (Fintype.card ι - A) f g := by
      constructor
      · intro T
        show MarkedClose domain d (Fintype.card ι - (Fintype.card ι - A))
          (lineWord f g T)
        rw [show Fintype.card ι - (Fintype.card ι - A) = A by omega]
        exact hfin T
      · show MarkedClose domain d (Fintype.card ι - (Fintype.card ι - A)) g
        rw [show Fintype.card ι - (Fintype.card ι - A) = A by omega]
        exact hg
    have hm' : 2 * (Fintype.card ι - A) < Fintype.card ι - d := by omega
    exact no_full_marked_line (Fintype.card ι - A) domain hd hm' f g hline

/-- Lower bound: both regime values are attained. -/
lemma excCount_witness (domain : ι ↪ F) {d A s : ℕ} (hd : 1 ≤ d)
    (hA : d < A) (hAn : A ≤ Fintype.card ι)
    (hs : Fintype.card ι < d + s) :
    ∃ f g : ι → F, excCount domain d A s f g
      = if 2 * A ≤ Fintype.card ι + d then Fintype.card F ^ 2
        else Fintype.card F ^ 2 - Fintype.card F + 1 := by
  classical
  set q := Fintype.card F with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  by_cases hreg : 2 * A ≤ Fintype.card ι + d
  · classical
    obtain ⟨T, Tg, I, hT, hTg, hI, hsub⟩ := witness_sets hA hAn hreg
    set gw : ι → F := fun i => if i ∈ T then 0
      else (∏ j ∈ I, (Polynomial.X - Polynomial.C (domain j))).eval
        (domain i) with hgw
    obtain ⟨hg0, hfin0⟩ := piecewise_witness_marked domain hT hTg hI hsub
    have hg : MarkedClose domain d A gw := hg0
    have hfin : ∀ lam : F, MarkedClose domain d A
        (lineWord (wordOf domain (Polynomial.X ^ d)) gw lam) := hfin0
    refine ⟨wordOf domain (Polynomial.X ^ d), gw, ?_⟩
    rw [reduction_count domain hd hA hAn hs, if_pos hreg]
    have hIval : Ival domain d A gw = 1 := by
      show (if MarkedClose domain d A gw then 1 else 0) = 1
      rw [if_pos hg]
    have hN1 : N1val domain d A (wordOf domain (Polynomial.X ^ d)) gw = q := by
      unfold N1val
      have hset : Finset.univ.filter (fun lam : F => MarkedClose domain d A
            (lineWord (wordOf domain (Polynomial.X ^ d)) gw lam))
          = Finset.univ := by
        ext lam
        simp [hfin lam]
      rw [hset, Finset.card_univ]
    rw [hIval, hN1]
    exact StripLocator.challenge_count_full
  · refine ⟨wordOf domain (Polynomial.X ^ d),
      wordOf domain (Polynomial.X ^ d), ?_⟩
    rw [reduction_count domain hd hA hAn hs, if_neg hreg]
    have hg : MarkedClose domain d A (wordOf domain (Polynomial.X ^ d)) :=
      markedClose_wordOf domain (Polynomial.degree_X_pow d) hAn
    have hIval : Ival domain d A (wordOf domain (Polynomial.X ^ d)) = 1 := by
      show (if MarkedClose domain d A (wordOf domain (Polynomial.X ^ d))
        then 1 else 0) = 1
      rw [if_pos hg]
    have hN1 : N1val domain d A (wordOf domain (Polynomial.X ^ d))
        (wordOf domain (Polynomial.X ^ d)) = q - 1 := by
      unfold N1val
      have hset : Finset.univ.filter (fun lam : F => MarkedClose domain d A
            (lineWord (wordOf domain (Polynomial.X ^ d))
              (wordOf domain (Polynomial.X ^ d)) lam))
          = Finset.univ.erase (-1 : F) := by
        ext lam
        constructor
        · intro h
          rw [Finset.mem_filter] at h
          rw [Finset.mem_erase]
          exact ⟨(markedClose_lineWord_X_pow domain hA hAn lam).mp h.2,
            Finset.mem_univ lam⟩
        · intro h
          rw [Finset.mem_erase] at h
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ lam,
            (markedClose_lineWord_X_pow domain hA hAn lam).mpr h.1⟩
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ (-1 : F)),
        Finset.card_univ]
    rw [hIval, hN1]
    -- `q * 1 + (q - 1) * (q - 1) = q^2 - q + 1` for `q ≥ 2`.
    show q * 1 + (q - 1) * (q - 1) = q ^ 2 - q + 1
    obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
    rw [hk]
    show (k + 2) * 1 + (k + 1) * (k + 1) = (k + 2) ^ 2 - (k + 2) + 1
    ring_nf
    omega

end StripDichotomy

namespace Contribution

open StripDichotomy

/-- **Root (NOT READY — see blockers (1)–(3) in the file header).**
Exact equal-degree MCA error in the strip cell `1 ≤ d < A ≤ n < d + s`
(hence `s ≥ 2`), the cell #3361 left undetermined: `1/q` if
`2A ≤ n + d` (boundary inclusive), else `(q^2 - q + 1)/q^3`. -/
theorem result {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {ι : Type*} [Fintype ι] (domain : ι ↪ F) (d A s : ℕ) :
    1 ≤ d → d < A → A ≤ Fintype.card ι → Fintype.card ι < d + s →
    ReedSolomon.equalDegreeMcaError domain d A s =
      if 2 * A ≤ Fintype.card ι + d
      then ENNReal.ofReal (1 / (Fintype.card F : ℝ))
      else ENNReal.ofReal
        (((Fintype.card F : ℝ) ^ 2 - Fintype.card F + 1) /
          (Fintype.card F : ℝ) ^ 3) := by
  intro hd hA hAn hs
  set q : ℕ := Fintype.card F with hqdef
  have hq2 : (2 : ℝ) ≤ q := by
    have : 2 ≤ q := Fintype.one_lt_card
    exact_mod_cast this
  have hqpos : (0 : ℝ) < q := by linarith
  -- Real form of the count bound/value in each regime.
  have hval : ∀ c : ℕ,
      c ≤ (if 2 * A ≤ Fintype.card ι + d then q ^ 2
        else q ^ 2 - q + 1) →
      (c : ℝ) / (q : ℝ) ^ 3 ≤
        (if 2 * A ≤ Fintype.card ι + d then 1 / (q : ℝ)
          else ((q : ℝ) ^ 2 - q + 1) / (q : ℝ) ^ 3) := by
    intro c hc
    by_cases hreg : 2 * A ≤ Fintype.card ι + d
    · rw [if_pos hreg] at hc ⊢
      have hc' : (c : ℝ) ≤ (q : ℝ) ^ 2 := by exact_mod_cast hc
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 3)]
      have : (1 / (q : ℝ)) * (q : ℝ) ^ 3 = (q : ℝ) ^ 2 := by
        field_simp
      rw [this]
      exact hc'
    · rw [if_neg hreg] at hc ⊢
      have hcast : ((q ^ 2 - q + 1 : ℕ) : ℝ)
          = (q : ℝ) ^ 2 - q + 1 := by
        have hq2' : 2 ≤ q := Fintype.one_lt_card
        have hnat : q ^ 2 - q + 1 + q = q ^ 2 + 1 := by
          obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
          rw [hk]; ring_nf; omega
        have hcastR : ((q ^ 2 - q + 1 : ℕ) : ℝ) + (q : ℝ)
            = (q : ℝ) ^ 2 + 1 := by exact_mod_cast hnat
        linarith
      have hc' : (c : ℝ) ≤ (q : ℝ) ^ 2 - q + 1 := by
        have hcR : (c : ℝ) ≤ ((q ^ 2 - q + 1 : ℕ) : ℝ) := by
          exact_mod_cast hc
        rwa [hcast] at hcR
      have hinv := mul_le_mul_of_nonneg_right hc'
        (le_of_lt (inv_pos.mpr (by positivity : (0 : ℝ) < (q : ℝ) ^ 3)))
      simpa [div_eq_mul_inv] using hinv
  apply le_antisymm
  · -- Upper bound: supremum over word pairs.
    unfold ReedSolomon.equalDegreeMcaError
    apply iSup_le
    rintro ⟨f, g⟩
    show ENNReal.ofReal ((excCount domain d A s f g : ℝ) / (q : ℝ) ^ 3) ≤ _
    by_cases hreg : 2 * A ≤ Fintype.card ι + d
    · rw [if_pos hreg]
      apply ENNReal.ofReal_le_ofReal
      have h := hval (excCount domain d A s f g)
        (excCount_le domain hd hA hAn hs f g)
      rw [if_pos hreg] at h
      exact h
    · rw [if_neg hreg]
      apply ENNReal.ofReal_le_ofReal
      have h := hval (excCount domain d A s f g)
        (excCount_le domain hd hA hAn hs f g)
      rw [if_neg hreg] at h
      exact h
  · -- Lower bound: attainment witness.
    obtain ⟨f, g, hcount⟩ := excCount_witness domain hd hA hAn hs
    have hle := ReedSolomon.le_equalDegreeMcaError domain d A s f g
    refine le_trans ?_ hle
    show _ ≤ ENNReal.ofReal ((excCount domain d A s f g : ℝ) / (q : ℝ) ^ 3)
    by_cases hreg : 2 * A ≤ Fintype.card ι + d
    · rw [if_pos hreg]
      apply ENNReal.ofReal_le_ofReal
      rw [if_pos hreg] at hcount
      have : ((excCount domain d A s f g : ℕ) : ℝ) = (q : ℝ) ^ 2 := by
        rw [hcount]; push_cast; ring
      rw [this, le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 3)]
      have heq : (1 / (q : ℝ)) * (q : ℝ) ^ 3 = (q : ℝ) ^ 2 := by
        field_simp
      rw [heq]
    · rw [if_neg hreg]
      apply ENNReal.ofReal_le_ofReal
      rw [if_neg hreg] at hcount
      have hcast : ((q ^ 2 - q + 1 : ℕ) : ℝ)
          = (q : ℝ) ^ 2 - q + 1 := by
        have hq2' : 2 ≤ q := Fintype.one_lt_card
        have hnat : q ^ 2 - q + 1 + q = q ^ 2 + 1 := by
          obtain ⟨k, hk⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
          rw [hk]; ring_nf; omega
        have hcastR : ((q ^ 2 - q + 1 : ℕ) : ℝ) + (q : ℝ)
            = (q : ℝ) ^ 2 + 1 := by exact_mod_cast hnat
        linarith
      have : ((excCount domain d A s f g : ℕ) : ℝ)
          = (q : ℝ) ^ 2 - q + 1 := by
        rw [hcount]; exact hcast
      rw [this]


end Contribution
