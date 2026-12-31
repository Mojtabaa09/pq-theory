import ArkLib.Data.CodingTheory.ReedSolomon.Folded
import ArkLib.Data.CodingTheory.ReedSolomon.Multiplicity
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

open Finset Polynomial ReedSolomon

namespace CoveringRadiusExact

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [DecidableEq F]

omit [Field F] in
/-- Agreeing on `T` bounds the column distance by the complement size. -/
lemma dist_le_of_agree_on {s : ℕ} (u c : ι → Fin s → F) (T : Finset ι)
    (hagree : ∀ i ∈ T, u i = c i) :
    hammingDist u c ≤ Fintype.card ι - T.card := by
  classical
  have hsub : Finset.univ.filter (fun i => u i ≠ c i) ⊆ Tᶜ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_compl]
    exact fun hiT => hi (hagree i hiT)
  calc hammingDist u c = (Finset.univ.filter (fun i => u i ≠ c i)).card := rfl
    _ ≤ Tᶜ.card := Finset.card_le_card hsub
    _ = Fintype.card ι - T.card := by
        rw [Finset.card_compl]

omit [DecidableEq ι] [Field F] in
/-- An agreement bound gives the matching distance lower bound. -/
lemma le_dist_of_agree_card_le {s t : ℕ} (u c : ι → Fin s → F)
    (ht : t ≤ Fintype.card ι)
    (hA : (Finset.univ.filter (fun i => u i = c i)).card ≤ t) :
    Fintype.card ι - t ≤ hammingDist u c := by
  classical
  have hsplit : hammingDist u c +
      (Finset.univ.filter (fun i => u i = c i)).card = Fintype.card ι := by
    rw [hammingDist, add_comm]
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => u i = c i)
    simpa [ne_eq] using h
  omega

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Ordinary derivatives of order `< s` vanishing at `a` give multiplicity
at least `s`, under the sharp characteristic hypothesis `s ≤ char`. -/
lemma pow_dvd_of_derivs_eq_zero {s : ℕ} {p : Polynomial F} {a : F}
    (hchar : ringChar F = 0 ∨ s ≤ ringChar F)
    (hzero : ∀ j : Fin s, (Polynomial.derivative^[j.val] p).eval a = 0) :
    (Polynomial.X - Polynomial.C a) ^ s ∣ p := by
  rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  intro d hd
  change (Polynomial.taylor a p).coeff d = 0
  rw [Polynomial.taylor_coeff]
  have hfac : IsUnit (d.factorial : F) := by
    rcases hchar with hchar0 | hcharpos
    · let : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp hchar0
      exact IsUnit.natCast_factorial_of_algebra F d
    · have hdlt : d < ringChar F := lt_of_lt_of_le hd hcharpos
      let : NeZero (ringChar F) := ⟨Nat.ne_zero_of_lt (lt_of_le_of_lt (Nat.zero_le d) hdlt)⟩
      let : Fact (Nat.Prime (ringChar F)) := CharP.char_is_prime_of_pos F _
      exact (IsUnit.natCast_factorial_iff_of_charP (ringChar F)).2 hdlt
  have hder := hzero ⟨d, hd⟩
  change (Polynomial.derivative^[d] p).eval a = 0 at hder
  have hscale := congrFun (Polynomial.factorial_smul_hasseDeriv (R := F) d) p
  rw [← hscale] at hder
  simp only [LinearMap.smul_apply, Polynomial.eval_smul] at hder
  rw [nsmul_eq_mul] at hder
  exact (mul_eq_zero.mp hder).resolve_left hfac.ne_zero

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
/-- Multiplicity counting: `s` times the number of vanishing columns is at
most the degree. -/
lemma mul_card_le_natDegree_of_derivs {s : ℕ} (domain : ι ↪ F)
    (hchar : ringChar F = 0 ∨ s ≤ ringChar F)
    {p : Polynomial F} (hp : p ≠ 0) (A : Finset ι)
    (hzero : ∀ i ∈ A, ∀ j : Fin s,
      (Polynomial.derivative^[j.val] p).eval (domain i) = 0) :
    s * A.card ≤ p.natDegree := by
  classical
  have hmult : ∀ i ∈ A, s ≤ p.rootMultiplicity (domain i) := by
    intro i hi
    exact (Polynomial.le_rootMultiplicity_iff hp).mpr
      (pow_dvd_of_derivs_eq_zero hchar (hzero i hi))
  calc s * A.card = ∑ _i ∈ A, s := by simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ i ∈ A, p.rootMultiplicity (domain i) := Finset.sum_le_sum hmult
    _ = ∑ a ∈ A.map domain, p.rootMultiplicity a := by rw [Finset.sum_map]
    _ ≤ p.natDegree := Polynomial.sum_rootMultiplicity_le_natDegree _

omit [Fintype ι] [DecidableEq ι] [DecidableEq F] in
lemma natDegree_lt_of_mem_degreeLT_of_ne_zero {p : Polynomial F} {k : ℕ}
    (hp : p ∈ Polynomial.degreeLT F k) (hp0 : p ≠ 0) : p.natDegree < k := by
  have h := Polynomial.mem_degreeLT.mp hp
  rw [Polynomial.degree_eq_natDegree hp0] at h
  exact_mod_cast h

/-- The deep-hole polynomial `X^k - p` has degree exactly `k`. -/
lemma natDegree_X_pow_sub_of_mem_degreeLT {p : Polynomial F} {k : ℕ}
    (hp : p ∈ Polynomial.degreeLT F k) :
    (Polynomial.X ^ k - p).natDegree = k ∧ Polynomial.X ^ k - p ≠ 0 := by
  have hcoeff : (Polynomial.X ^ k - p).coeff k = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_degree_lt (Polynomial.mem_degreeLT.mp hp), sub_zero]
  have hne : Polynomial.X ^ k - p ≠ 0 := fun h => by
    rw [h] at hcoeff; simp at hcoeff
  refine ⟨le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)), hne⟩
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · by_cases hp0 : p = 0
    · simp [hp0]
    · exact (natDegree_lt_of_mem_degreeLT_of_ne_zero hp hp0).le

/-- Covering for folded Reed–Solomon: Lagrange interpolation on any
`t = min n (k/s)` columns. -/
lemma frs_cover (domain : ι ↪ F) (k s : ℕ) (ω : F) (hs : 1 ≤ s)
    (hadm : Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (u : ι → Fin s → F) :
    ∃ c ∈ Folded.frsCode domain k s ω,
      hammingDist u c ≤ Fintype.card ι - min (Fintype.card ι) (k / s) := by
  classical
  set t := min (Fintype.card ι) (k / s) with ht
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (n := t)
    (by rw [Finset.card_univ]; exact min_le_left _ _)
  set v : ↥T × Fin s → F := fun x => domain x.1.1 * ω ^ (x.2 : ℕ) with hv
  have hinj : Set.InjOn v ↑(Finset.univ : Finset (↥T × Fin s)) := by
    intro a _ b _ hab
    have hab' : domain a.1.1 * ω ^ (a.2 : ℕ) = domain b.1.1 * ω ^ (b.2 : ℕ) := hab
    have h := Folded.admissible_foldedPoints_injective domain ω hadm hω
      (a₁ := (a.1.1, a.2)) (a₂ := (b.1.1, b.2)) hab'
    exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
  set p := Lagrange.interpolate Finset.univ v (fun x => u x.1.1 x.2) with hp
  have hcard : (Finset.univ : Finset (↥T × Fin s)).card = t * s := by
    simp [hTcard]
  have hts : t * s ≤ k :=
    (Nat.le_div_iff_mul_le hs).mp (min_le_right _ _)
  have hpdeg : p ∈ Polynomial.degreeLT F k := by
    refine Polynomial.mem_degreeLT.mpr ?_
    have hlt := Lagrange.degree_interpolate_lt (fun x : ↥T × Fin s => u x.1.1 x.2) hinj
    rw [hcard] at hlt
    exact lt_of_lt_of_le hlt (by exact_mod_cast hts)
  refine ⟨Folded.frsEvalOnPoints domain s ω p,
    Submodule.mem_map_of_mem hpdeg, ?_⟩
  have hdist := dist_le_of_agree_on u (Folded.frsEvalOnPoints domain s ω p) T (by
    intro i hi
    funext j
    have h := Lagrange.eval_interpolate_at_node (fun x : ↥T × Fin s => u x.1.1 x.2)
      hinj (Finset.mem_univ (⟨i, hi⟩, j))
    exact h.symm)
  rwa [hTcard] at hdist

omit [DecidableEq ι] in
/-- Deep hole for folded Reed–Solomon: the folded evaluations of `X^k`. -/
lemma frs_deep (domain : ι ↪ F) (k s : ℕ) (ω : F) (hs : 1 ≤ s)
    (hadm : Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0) :
    ∃ u : ι → Fin s → F, ∀ c ∈ Folded.frsCode domain k s ω,
      Fintype.card ι - min (Fintype.card ι) (k / s) ≤ hammingDist u c := by
  classical
  refine ⟨Folded.frsEvalOnPoints domain s ω (Polynomial.X ^ k), ?_⟩
  intro c hc
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hc
  set A := Finset.univ.filter
    (fun i => Folded.frsEvalOnPoints domain s ω (Polynomial.X ^ k) i =
      Folded.frsEvalOnPoints domain s ω p i) with hA
  have hbound : A.card * s ≤ k := by
    by_contra hnot
    have hnot : k < A.card * s := Nat.lt_of_not_le hnot
    obtain ⟨hdeg, hne⟩ := natDegree_X_pow_sub_of_mem_degreeLT hp
    apply hne
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (Polynomial.X ^ k - p) (f := fun x : ↥A × Fin s => domain x.1.1 * ω ^ (x.2 : ℕ)) ?_ ?_ ?_
    · intro a b hab
      have hab' : domain a.1.1 * ω ^ (a.2 : ℕ) = domain b.1.1 * ω ^ (b.2 : ℕ) := hab
      have h := Folded.admissible_foldedPoints_injective domain ω hadm hω
        (a₁ := (a.1.1, a.2)) (a₂ := (b.1.1, b.2)) hab'
      exact Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
    · rintro ⟨⟨i, hi⟩, j⟩
      have hagree := congrFun (Finset.mem_filter.mp hi).2 j
      simp only [Folded.frsEvalOnPoints, LinearMap.coe_mk, AddHom.coe_mk] at hagree
      rw [Polynomial.eval_sub, hagree, sub_self]
    · rw [hdeg]
      have : Fintype.card (↥A × Fin s) = A.card * s := by simp
      omega
  have hAcard : A.card ≤ min (Fintype.card ι) (k / s) :=
    le_min (by
      calc A.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card ι := Finset.card_univ)
      ((Nat.le_div_iff_mul_le hs).mpr hbound)
  exact le_dist_of_agree_card_le _ _ (min_le_left _ _) hAcard

/-- Covering for multiplicity codes: Hermite interpolation on any
`t = min n (k/s)` columns, by dimension counting. -/
lemma um_cover (domain : ι ↪ F) (k s : ℕ) (hs : 1 ≤ s)
    (hchar : ringChar F = 0 ∨ s ≤ ringChar F) (u : ι → Fin s → F) :
    ∃ c ∈ Multiplicity.umCode domain k s,
      hammingDist u c ≤ Fintype.card ι - min (Fintype.card ι) (k / s) := by
  classical
  set t := min (Fintype.card ι) (k / s) with ht
  obtain ⟨T, -, hTcard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset ι)) (n := t)
    (by rw [Finset.card_univ]; exact min_le_left _ _)
  -- The Hermite evaluation map on the columns `T`.
  let φ : Polynomial.degreeLT F (s * t) →ₗ[F] (↥T → Fin s → F) :=
    (LinearMap.funLeft F (Fin s → F) (fun i : ↥T => i.1)).comp
      ((Multiplicity.umEvalOnPoints domain s).domRestrict
        (Polynomial.degreeLT F (s * t)))
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    ext p
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hp
      apply Subtype.ext
      by_contra hp0
      have hzero : ∀ i ∈ T, ∀ j : Fin s,
          (Polynomial.derivative^[j.val] p.1).eval (domain i) = 0 := by
        intro i hi j
        have h := congrFun (congrFun hp ⟨i, hi⟩) j
        simpa [φ, Multiplicity.umEvalOnPoints] using h
      have hbound := mul_card_le_natDegree_of_derivs domain hchar hp0 T hzero
      rw [hTcard] at hbound
      have hdeg := natDegree_lt_of_mem_degreeLT_of_ne_zero p.2 hp0
      omega
    · intro hp
      simp [hp]
  have hdim : Module.finrank F (Polynomial.degreeLT F (s * t)) =
      Module.finrank F (↥T → Fin s → F) := by
    rw [Polynomial.finrank_degreeLT_n]
    simp [Module.finrank_pi_fintype, hTcard, mul_comm]
  have : FiniteDimensional F (Polynomial.degreeLT F (s * t)) :=
    FiniteDimensional.of_injective (Polynomial.degreeLTEquiv F (s * t)).toLinearMap
      (Polynomial.degreeLTEquiv F (s * t)).injective
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  obtain ⟨p, hp⟩ := hsurj (fun i j => u i.1 j)
  have hts : s * t ≤ k := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hs).mp (min_le_right (Fintype.card ι) (k / s))
  have hpdeg : p.1 ∈ Polynomial.degreeLT F k :=
    Polynomial.degreeLT_mono hts p.2
  refine ⟨Multiplicity.umEvalOnPoints domain s p.1,
    Submodule.mem_map_of_mem hpdeg, ?_⟩
  have hdist := dist_le_of_agree_on u (Multiplicity.umEvalOnPoints domain s p.1) T (by
    intro i hi
    funext j
    have h := congrFun (congrFun hp ⟨i, hi⟩) j
    simpa [φ, Multiplicity.umEvalOnPoints] using h.symm)
  rwa [hTcard] at hdist

omit [DecidableEq ι] in
/-- Deep hole for multiplicity codes: the derivative evaluations of `X^k`. -/
lemma um_deep (domain : ι ↪ F) (k s : ℕ) (hs : 1 ≤ s)
    (hchar : ringChar F = 0 ∨ s ≤ ringChar F) :
    ∃ u : ι → Fin s → F, ∀ c ∈ Multiplicity.umCode domain k s,
      Fintype.card ι - min (Fintype.card ι) (k / s) ≤ hammingDist u c := by
  classical
  refine ⟨Multiplicity.umEvalOnPoints domain s (Polynomial.X ^ k), ?_⟩
  intro c hc
  obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hc
  set A := Finset.univ.filter
    (fun i => Multiplicity.umEvalOnPoints domain s (Polynomial.X ^ k) i =
      Multiplicity.umEvalOnPoints domain s p i) with hA
  obtain ⟨hdeg, hne⟩ := natDegree_X_pow_sub_of_mem_degreeLT hp
  have hbound : s * A.card ≤ k := by
    have h := mul_card_le_natDegree_of_derivs domain hchar hne A (by
      intro i hi j
      have hagree := congrFun (Finset.mem_filter.mp hi).2 j
      simp only [Multiplicity.umEvalOnPoints, LinearMap.coe_mk, AddHom.coe_mk] at hagree
      rw [Polynomial.iterate_derivative_sub, Polynomial.eval_sub, hagree, sub_self])
    omega
  have hAcard : A.card ≤ min (Fintype.card ι) (k / s) :=
    le_min (by
      calc A.card ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card ι := Finset.card_univ)
      ((Nat.le_div_iff_mul_le hs).mpr (by rwa [mul_comm] at hbound))
  exact le_dist_of_agree_card_le _ _ (min_le_left _ _) hAcard

/-- Sharpness of `s ≤ ringChar F` for covering: over `ZMod 2` with
`s = k = 3 > 2 = ringChar (ZMod 2)` and `n = 2`, the formula would give
radius `1`, but the all-ones centre is at column distance `2` from every
codeword, since the second ordinary derivative vanishes identically in
characteristic `2`. So the characteristic hypothesis cannot be dropped. -/
lemma um_cover_sharp :
    ¬ 3 ≤ ringChar (ZMod 2) ∧ ∃ domain : Fin 2 ↪ ZMod 2,
      ¬ ∀ u : Fin 2 → Fin 3 → ZMod 2, ∃ c ∈ Multiplicity.umCode domain 3 3,
        hammingDist u c ≤
          Fintype.card (Fin 2) - min (Fintype.card (Fin 2)) (3 / 3) := by
  set domain : Fin 2 ↪ ZMod 2 := ⟨fun i => (i.val : ZMod 2), by decide⟩ with hdomain
  refine ⟨by simp [ZMod.ringChar_zmod_n], domain, ?_⟩
  intro hcover
  obtain ⟨c, hc, hdist⟩ := hcover (fun _ _ => 1)
  obtain ⟨p, -, rfl⟩ := Submodule.mem_map.mp hc
  have hderiv : ∀ a : ZMod 2, (Polynomial.derivative^[2] p).eval a = 0 := by
    intro a
    have h := congrFun (Polynomial.factorial_smul_hasseDeriv (R := ZMod 2) 2) p
    simp at h
    rw [show Polynomial.derivative^[2] p =
        Polynomial.derivative (Polynomial.derivative p) from rfl, ← h]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  have hne : ∀ i : Fin 2, (fun _ _ => (1 : ZMod 2)) i ≠
      Multiplicity.umEvalOnPoints domain 3 p i := by
    intro i hi
    have h2 := congrFun hi ⟨2, by decide⟩
    simp only [Multiplicity.umEvalOnPoints, LinearMap.coe_mk, AddHom.coe_mk] at h2
    rw [hderiv] at h2
    exact one_ne_zero h2
  have hdist2 : hammingDist (fun _ _ => (1 : ZMod 2))
      (Multiplicity.umEvalOnPoints domain 3 p) = 2 := by
    rw [hammingDist, Finset.filter_true_of_mem (fun i _ => hne i)]
    simp
  rw [hdist2] at hdist
  norm_num at hdist

/-- Sharpness against the weaker upstream hypothesis `k ≤ ringChar F`:
over `ZMod 5` with `k = 5 ≤ 5 = ringChar (ZMod 5) < 6 = s` and `n = 1`,
the canonical deep-hole centre `X ^ k` is itself a codeword (it agrees
with the constant `1` at the domain point, and its derivative vanishes),
so it is at distance `0`, not at least the formula value `1`, from the
code. Hence `k ≤ ringChar F` alone does not suffice; the sharp
condition is on `s`. -/
lemma um_witness_sharp :
    5 ≤ ringChar (ZMod 5) ∧ ¬ 6 ≤ ringChar (ZMod 5) ∧
    ∃ domain : Fin 1 ↪ ZMod 5,
      ¬ ∀ c ∈ Multiplicity.umCode domain 5 6,
        Fintype.card (Fin 1) - min (Fintype.card (Fin 1)) (5 / 6) ≤
          hammingDist (Multiplicity.umEvalOnPoints domain 6 (Polynomial.X ^ 5)) c := by
  set domain : Fin 1 ↪ ZMod 5 := ⟨fun _ => 1, by decide⟩ with hdomain
  refine ⟨by simp [ZMod.ringChar_zmod_n], by simp [ZMod.ringChar_zmod_n], domain, ?_⟩
  intro hdeep
  have hmem : Multiplicity.umEvalOnPoints domain 6 (Polynomial.X ^ 5) ∈
      Multiplicity.umCode domain 5 6 := by
    have heq : Multiplicity.umEvalOnPoints domain 6
          (Polynomial.X ^ 5 : Polynomial (ZMod 5)) =
        Multiplicity.umEvalOnPoints domain 6 (Polynomial.C 1) := by
      funext i j
      obtain ⟨j, hj⟩ := j
      have hdom : domain i = 1 := rfl
      cases j with
      | zero => simp [Multiplicity.umEvalOnPoints, hdom]
      | succ m =>
        have hd : Polynomial.derivative (Polynomial.X ^ 5 : Polynomial (ZMod 5)) = 0 := by
          rw [Polynomial.derivative_X_pow]
          simp only [ZMod.natCast_self, Polynomial.C_0, zero_mul]
        simp only [Multiplicity.umEvalOnPoints, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hd,
          Polynomial.derivative_C,
          Function.iterate_fixed Polynomial.derivative_zero]
    rw [heq]
    exact Submodule.mem_map_of_mem
      (Polynomial.degreeLT_mono (by norm_num)
        (Polynomial.mem_degreeLT.mpr Polynomial.degree_C_lt))
  have h := hdeep _ hmem
  simp at h

/-- Exact column covering radius of folded Reed–Solomon and univariate
multiplicity codes: both equal `n - min n (k / s)` for every `k` and `s ≥ 1`,
with covering and deep-hole attainment in one root. The last two conjuncts
are the sharpness counterexamples for the characteristic hypothesis
`s ≤ ringChar F` on the multiplicity side: it cannot be dropped
(`ZMod 2`, `s = k = 3`, `n = 2`, covering fails), and the weaker upstream
condition `k ≤ ringChar F` does not suffice for the canonical deep hole
`X ^ k` (`ZMod 5`, `s = 6`, `k = 5`, `n = 1`, where `X ^ 5` is itself a
codeword). -/
theorem result (domain : ι ↪ F) (k s : ℕ) (ω : F) (hs : 1 ≤ s)
    (hadm : Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hchar : ringChar F = 0 ∨ s ≤ ringChar F) :
    (∀ u : ι → Fin s → F, ∃ c ∈ Folded.frsCode domain k s ω,
        hammingDist u c ≤ Fintype.card ι - min (Fintype.card ι) (k / s)) ∧
    (∃ u : ι → Fin s → F, ∀ c ∈ Folded.frsCode domain k s ω,
        Fintype.card ι - min (Fintype.card ι) (k / s) ≤ hammingDist u c) ∧
    (∀ u : ι → Fin s → F, ∃ c ∈ Multiplicity.umCode domain k s,
        hammingDist u c ≤ Fintype.card ι - min (Fintype.card ι) (k / s)) ∧
    (∃ u : ι → Fin s → F, ∀ c ∈ Multiplicity.umCode domain k s,
        Fintype.card ι - min (Fintype.card ι) (k / s) ≤ hammingDist u c) ∧
    (¬ 3 ≤ ringChar (ZMod 2) ∧ ∃ domain : Fin 2 ↪ ZMod 2,
      ¬ ∀ u : Fin 2 → Fin 3 → ZMod 2, ∃ c ∈ Multiplicity.umCode domain 3 3,
        hammingDist u c ≤
          Fintype.card (Fin 2) - min (Fintype.card (Fin 2)) (3 / 3)) ∧
    (5 ≤ ringChar (ZMod 5) ∧ ¬ 6 ≤ ringChar (ZMod 5) ∧
    ∃ domain : Fin 1 ↪ ZMod 5,
      ¬ ∀ c ∈ Multiplicity.umCode domain 5 6,
        Fintype.card (Fin 1) - min (Fintype.card (Fin 1)) (5 / 6) ≤
          hammingDist (Multiplicity.umEvalOnPoints domain 6 (Polynomial.X ^ 5)) c) :=
  ⟨fun u => frs_cover domain k s ω hs hadm hω u,
   frs_deep domain k s ω hs hadm hω,
   fun u => um_cover domain k s hs hchar u,
   um_deep domain k s hs hchar,
   um_cover_sharp,
   um_witness_sharp⟩

end CoveringRadiusExact

