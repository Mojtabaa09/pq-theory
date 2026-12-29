/-
Gap-two second level, Muse 1 part: #4448 instantiation (N values at
m = k+1, divided L values at m = k+2).

The only #4448 dependency is its root theorem `GapTwoParity.result`
(PR #4448, credited), taken here as the explicit hypothesis `h4448`
with exactly that theorem's type (universe `Type u` for `Type*`).
Everything else is proved here: the locator bridge
`Lcount m h = Ncount m a b` (m ≥ 3), partner centres in the opposite
class for each residue, solving the pair equations, the direct
m = 2 case (k = 1 for N), and the Fin k → F bridge for L.
Trace input is only the Artin–Schreier characterization `hAS`
(Muse 3's trace package supplies it for the Frobenius-sum trace).

Conclusions are verbatim the `hNk0`–`hNk3` binder types of
`GapTwoRootWiring.hS_of_inputs` and the `hLk0`–`hLk3` binder types of
`GapTwoRootWiring.hL_of_inputs`, with the ambient parameters
instantiated (q = card F, C1/C2/H1/H2 the binomials, e/d/κ/p1/p2 as
in RootWiring's lets).  Compile appended to the Muse 4 chain
(MeasMin, AssemblyMin2, CPortMin2, IdentMin2, Adapter, Spike,
RootWiring), which provides `GapTwoIdentScratch.Ncast/Dplus/Dminus/
Dkappa` and `GapTwoRootWiring.Lc`.
-/
import Mathlib.Tactic
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

open Polynomial Finset

namespace GapTwoInputs4448

universe u

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- Subset count `N_m(α,β)`: m-subsets with sum α and second
elementary symmetric function (coeff of X^(m-2) in ∏ (X+x)) equal β. -/
noncomputable def Ncount (m : ℕ) (α β : F) : ℕ :=
  ((Finset.univ.powersetCard m).filter (fun T : Finset F =>
    ∑ x ∈ T, x = α ∧
    (∏ x ∈ T, (Polynomial.X + Polynomial.C x)).coeff (m - 2) = β)).card

/-- Top-level list count at level m: polynomials of degree < m-2
agreeing with h in exactly m points.  This is #4448's `L (m-2) h`. -/
noncomputable def Lcount (m : ℕ) (h : F[X]) : ℕ :=
  {p : F[X] | p.natDegree < m - 2 ∧
    {x : F | p.eval x = h.eval x}.ncard = m}.ncard

/-- Monic centre with prescribed top coefficients α, β at level m. -/
noncomputable def centre (m : ℕ) (α β : F) : F[X] :=
  X ^ m + C α * X ^ (m - 1) + C β * X ^ (m - 2)

/-- RootWiring's `Pr` polynomial (lets Q, e, d substituted). -/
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

/-- Agreement finset of p with h. -/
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

/-- Factorisation of h - p over its agreement set, with coefficient
identities.  Key step of the locator bridge. -/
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

/-- Converse: a subset T with the right sum and e₂ gives a polynomial
of degree < m-2 agreeing with h exactly on T. -/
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

/-- Locator bridge: top-level list count equals subset count. -/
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

/-- Exact type of the credited root theorem `GapTwoParity.result`
(PR #4448), copied verbatim except `Type u` for `Type*`.  This is
the sole #4448 dependency, taken as a hypothesis. -/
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
  · rw [if_pos h, h, zero_mul]
  · have h1 : r % 2 = 1 := by omega
    rw [if_neg h, h1, one_mul]

lemma kappa_eq (r : ℕ) :
    (if r % 2 = 0 then (1 : ℂ) else Complex.I) = Complex.I ^ (r % 2) := by
  by_cases h : r % 2 = 0
  · rw [if_pos h, h, pow_zero]
  · have h1 : r % 2 = 1 := by omega
    rw [if_neg h, h1, pow_one]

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

/-- Clean form of the exact conjuncts of #4448, in terms of
`Lcount (k+2)` and `PrPoly`. -/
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

/-- The four residue class-value conjunctions for `Ncount m`. -/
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
  · -- m ≡ 1: k = m-2 ≡ 3, β = 0 versus β ≠ 0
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
  · -- m ≡ 2: k = m-2 ≡ 0, α = 0 direct; trace classes for α ≠ 0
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
  · -- m ≡ 3: k = m-2 ≡ 1, β = α² versus β ≠ α²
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
  · -- m ≡ 0: k = m-2 ≡ 2, α ≠ 0 direct; α = 0 pair by β = 0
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

/-- Direct m = 2 count: `N₂(α,β) = 1` iff `α ≠ 0` and
`Tr (β / α²) = 0`. -/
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

/-- `Δ₂ = q`: the m = 2 discriminant identity. -/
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

/-- General-m N values for all m ≥ 2 (m = 2 direct). -/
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
    · rw [Ncount_two h2 hAS, if_pos ⟨hα, hTr⟩]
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
    · rw [Ncount_two h2 hAS, if_neg (by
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

/-- Codeword polynomial of `f : Fin k → F`. -/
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

/-- Bridge: root's `Fin k → F` top-level count equals `Lcount`. -/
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

/-- N values at m = k+1: exactly the `hNk0`–`hNk3` binder types of
`GapTwoRootWiring.hS_of_inputs`, parameters instantiated
(q = card F, C1/H1 binomials, e/d/κ/p1 as in RootWiring). -/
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

/-- Divided L values at m = k+2: exactly the `hLk0`–`hLk3` binder
types of `GapTwoRootWiring.hL_of_inputs`, parameters instantiated
(q = card F, C2/H2 binomials, e/d/κ/p2 as in RootWiring, a/b the
centre ratios, L the root's `Fin k → F` top-level count). -/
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
