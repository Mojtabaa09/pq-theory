import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.Frs
import ArkLib.Data.CodingTheory.ProximityGap.CurveDecoding
import ArkLib.Data.CodingTheory.ListDecodability
import Mathlib.Tactic

open Finset Polynomial

namespace FrsLambdaExact

variable {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [DecidableEq F]

/-- The coefficient `a_r = (-1)^r e_r(1, ω, …, ω^{s-1})`, as a powerset sum. -/
def aCoeff (s : ℕ) (ω : F) (r : ℕ) : F :=
  ∑ T ∈ (Finset.range s).powersetCard r, ∏ t ∈ T, (-ω ^ t)

/-- The polynomial `∏_{t<s} (1 - ω^t X)`, whose coefficients are the `aCoeff`. -/
noncomputable def ePoly (s : ℕ) (ω : F) : Polynomial F :=
  ∏ t ∈ Finset.range s, (1 - C (ω ^ t) * X)

lemma coeff_ePoly (s : ℕ) (ω : F) (r : ℕ) : (ePoly s ω).coeff r = aCoeff s ω r := by
  unfold ePoly aCoeff
  have hfactor : ∀ t ∈ Finset.range s,
      (1 - C (ω ^ t) * X : Polynomial F) = (-(C (ω ^ t) * X)) + 1 := fun t _ => by ring
  rw [Finset.prod_congr rfl hfactor, Finset.prod_add, finsetSum_coeff]
  have hterm : ∀ T ∈ (Finset.range s).powerset,
      ((∏ t ∈ T, -(C (ω ^ t) * X)) * (∏ t ∈ Finset.range s \ T, (1 : Polynomial F))).coeff r
        = if #T = r then ∏ t ∈ T, (-ω ^ t) else 0 := by
    intro T _
    rw [Finset.prod_const_one, mul_one]
    have hprod : (∏ t ∈ T, -(C (ω ^ t) * X)) = C (∏ t ∈ T, (-ω ^ t)) * X ^ #T := by
      calc (∏ t ∈ T, -(C (ω ^ t) * X)) = ∏ t ∈ T, ((-C (ω ^ t)) * X) :=
            Finset.prod_congr rfl fun t _ => by ring
        _ = (∏ t ∈ T, -C (ω ^ t)) * (∏ t ∈ T, X) := Finset.prod_mul_distrib
        _ = C (∏ t ∈ T, (-ω ^ t)) * X ^ #T := by
            rw [Finset.prod_const]
            congr 1
            simp only [← map_neg]
            rw [← map_prod]
    rw [hprod, coeff_C_mul_X_pow]
    by_cases h : #T = r
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  congr 1
  ext T
  simp [Finset.mem_powersetCard, and_comm]

lemma aCoeff_zero (s : ℕ) (ω : F) : aCoeff s ω 0 = 1 := by
  simp [aCoeff, Finset.powersetCard_zero]

lemma aCoeff_self (s : ℕ) (ω : F) : aCoeff s ω s = ∏ t ∈ Finset.range s, (-ω ^ t) := by
  have h : (Finset.range s).powersetCard s = {Finset.range s} := by
    simpa using Finset.powersetCard_self (Finset.range s)
  simp [aCoeff, h]

lemma aCoeff_eq_zero_of_gt {s r : ℕ} (ω : F) (h : s < r) : aCoeff s ω r = 0 := by
  unfold aCoeff
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

lemma natDegree_ePoly_le (s : ℕ) (ω : F) : (ePoly s ω).natDegree ≤ s := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_ePoly]
  exact aCoeff_eq_zero_of_gt ω hm

lemma expand_prod (s : ℕ) (ω y x : F) :
    ∏ t ∈ Finset.range s, (y - ω ^ t * x)
      = ∑ r ∈ Finset.range (s + 1), aCoeff s ω r * y ^ (s - r) * x ^ r := by
  by_cases hy : y = 0
  · subst hy
    have hL : ∏ t ∈ Finset.range s, (0 - ω ^ t * x) = (∏ t ∈ Finset.range s, (-ω ^ t)) * x ^ s := by
      calc ∏ t ∈ Finset.range s, (0 - ω ^ t * x) = ∏ t ∈ Finset.range s, ((-ω ^ t) * x) :=
            Finset.prod_congr rfl fun t _ => by ring
        _ = (∏ t ∈ Finset.range s, (-ω ^ t)) * (∏ t ∈ Finset.range s, x) :=
            Finset.prod_mul_distrib
        _ = (∏ t ∈ Finset.range s, (-ω ^ t)) * x ^ s := by
            rw [Finset.prod_const, Finset.card_range]
    rw [hL, Finset.sum_eq_single s]
    · rw [aCoeff_self]
      simp
    · intro r hr hrs
      have hrle : r ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hpos : 0 < s - r := Nat.sub_pos_of_lt (lt_of_le_of_ne hrle hrs)
      simp [zero_pow (Nat.pos_iff_ne_zero.mp hpos)]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s)) h
  · have hE : ePoly s ω = ∑ r ∈ Finset.range (s + 1), C (aCoeff s ω r) * X ^ r := by
      rw [Polynomial.as_sum_range_C_mul_X_pow' _ (n := s + 1)
        (Nat.lt_succ_of_le (natDegree_ePoly_le s ω))]
      exact Finset.sum_congr rfl fun r _ => by rw [coeff_ePoly]
    have hL : ∏ t ∈ Finset.range s, (y - ω ^ t * x)
        = y ^ s * (ePoly s ω).eval (x / y) := by
      calc ∏ t ∈ Finset.range s, (y - ω ^ t * x)
          = ∏ t ∈ Finset.range s, (y * (1 - ω ^ t * (x / y))) :=
            Finset.prod_congr rfl fun t _ => by field_simp
        _ = (∏ t ∈ Finset.range s, y) * ∏ t ∈ Finset.range s, (1 - ω ^ t * (x / y)) :=
            Finset.prod_mul_distrib
        _ = y ^ s * (ePoly s ω).eval (x / y) := by
            rw [Finset.prod_const, Finset.card_range]
            unfold ePoly
            rw [eval_prod]
            congr 1
            apply Finset.prod_congr rfl
            intro t _
            simp
    rw [hL, hE, eval_finsetSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hrle : r ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have hpow : y ^ s * (x / y) ^ r = y ^ (s - r) * x ^ r := by
      have hsplit : y ^ s = y ^ (s - r) * y ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hrle]
      rw [hsplit, div_pow]
      field_simp
    calc y ^ s * (aCoeff s ω r * (x / y) ^ r)
        = aCoeff s ω r * (y ^ s * (x / y) ^ r) := by ring
      _ = aCoeff s ω r * y ^ (s - r) * x ^ r := by rw [hpow]; ring

lemma aCoeff_recurrence (s : ℕ) (ω : F) (r : ℕ) :
    aCoeff s ω (r + 1) * (ω ^ (r + 1) - 1) = aCoeff s ω r * (ω ^ r - ω ^ s) := by
  have hid : (1 - X) * (ePoly s ω).comp (C ω * X) = (1 - C (ω ^ s) * X) * ePoly s ω := by
    have hcomp : (ePoly s ω).comp (C ω * X)
        = ∏ t ∈ Finset.range s, (1 - C (ω ^ (t + 1)) * X) := by
      unfold ePoly
      rw [Polynomial.prod_comp]
      apply Finset.prod_congr rfl
      intro t _
      simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp]
      have hC : C (ω ^ (t + 1)) = C (ω ^ t) * C ω := by
        rw [pow_succ, ← C_mul]
      rw [hC]
      ring
    rw [hcomp]
    unfold ePoly
    have h1 := Finset.prod_range_succ' (fun t => (1 - C (ω ^ t) * X : Polynomial F)) s
    have h2 := Finset.prod_range_succ (fun t => (1 - C (ω ^ t) * X : Polynomial F)) s
    simp only [pow_zero, map_one, one_mul] at h1
    rw [mul_comm (1 - X), ← h1, h2]
    ring
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff (r + 1)) hid
  simp only [sub_mul, one_mul, coeff_sub, coeff_X_mul, mul_sub, mul_assoc, coeff_C_mul,
    Polynomial.comp_C_mul_X_coeff, coeff_ePoly] at hcoeff
  linear_combination hcoeff

/-- Admissibility forces `ω^i ≠ 1` for `0 < i < s`. -/
lemma pow_ne_one_of_admissible {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω)
    (x0 : ι) {i : ℕ} (hi0 : 0 < i) (his : i < s) : ω ^ i ≠ 1 := by
  intro hωi
  exact hadm.2 (domain x0) (Finset.mem_map_of_mem domain (Finset.mem_univ x0)) i his hi0
    (by rw [hωi, mul_one])

lemma aCoeff_ne_zero_of_pow_ne {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω)
    (x0 : ι) (hω : ω ≠ 0) (hωs : ω ^ s ≠ 1) :
    ∀ r ≤ s, aCoeff s ω r ≠ 0 := by
  intro r
  induction r with
  | zero => intro _; rw [aCoeff_zero]; exact one_ne_zero
  | succ r ih =>
    intro hr
    have ihr : aCoeff s ω r ≠ 0 := ih (by omega)
    have hrec := aCoeff_recurrence s ω r
    have hfac : ω ^ (r + 1) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      by_cases h : r + 1 = s
      · rw [h]; exact hωs
      · exact pow_ne_one_of_admissible hadm x0 (by omega) (by omega)
    have hrhs : aCoeff s ω r * (ω ^ r - ω ^ s) ≠ 0 := by
      apply mul_ne_zero ihr
      rw [sub_ne_zero]
      intro heq
      have hsplit : ω ^ s = ω ^ r * ω ^ (s - r) := by
        rw [← pow_add]
        congr 1
        omega
      have h1 : ω ^ (s - r) = 1 := by
        have hωr : ω ^ r ≠ 0 := pow_ne_zero r hω
        apply mul_left_cancel₀ hωr
        rw [mul_one, ← hsplit, heq]
      by_cases h : s - r = s
      · rw [h] at h1; exact hωs h1
      · exact pow_ne_one_of_admissible hadm x0 (by omega) (by omega) h1
    intro ha
    rw [ha, zero_mul] at hrec
    exact hrhs hrec.symm

lemma aCoeff_eq_zero_of_pow_eq {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω)
    (x0 : ι) (hωs : ω ^ s = 1) :
    ∀ r, 0 < r → r < s → aCoeff s ω r = 0 := by
  have key : ∀ r, r < s → r = 0 ∨ aCoeff s ω r = 0 := by
    intro r
    induction r with
    | zero => intro _; exact Or.inl rfl
    | succ r ih =>
      intro hr
      right
      have hrec := aCoeff_recurrence s ω r
      rw [hωs] at hrec
      have hrhs : aCoeff s ω r * (ω ^ r - 1) = 0 := by
        rcases ih (by omega) with rfl | h
        · simp [aCoeff_zero]
        · rw [h, zero_mul]
      rw [hrhs] at hrec
      have hfac : ω ^ (r + 1) - 1 ≠ 0 := by
        rw [sub_ne_zero]
        exact pow_ne_one_of_admissible hadm x0 (by omega) hr
      exact (mul_eq_zero.mp hrec).resolve_right hfac
  intro r hr0 hrs
  rcases key r hrs with h | h
  · omega
  · exact h

/-- Folded evaluation points. -/
def pt (domain : ι ↪ F) (s : ℕ) (ω : F) (i : ι) (j : Fin s) : F :=
  domain i * ω ^ (j : ℕ)

/-- Lagrange weights at the folded points. -/
def wt (domain : ι ↪ F) (s : ℕ) (ω : F) (i : ι) (j : Fin s) : F :=
  (∏ a ∈ Finset.univ.erase (i, j), (pt domain s ω i j - pt domain s ω a.1 a.2))⁻¹

/-- The `d`-th moment of a word against the Lagrange weights. -/
def moment (domain : ι ↪ F) (s : ℕ) (ω : F) (u : ι → Fin s → F) (d : ℕ) : F :=
  ∑ i, ∑ j, u i j * wt domain s ω i j * (pt domain s ω i j) ^ d

/-- The auxiliary polynomial of a word: coefficients `a_r * moment (s-r)`. -/
noncomputable def aux (domain : ι ↪ F) (s : ℕ) (ω : F) (u : ι → Fin s → F) : Polynomial F :=
  ∑ r ∈ Finset.range (s + 1), C (aCoeff s ω r * moment domain s ω u (s - r)) * X ^ r

lemma pt_injective {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0) :
    Function.Injective (fun a : ι × Fin s => pt domain s ω a.1 a.2) :=
  ReedSolomon.Folded.admissible_foldedPoints_injective domain ω hadm hω

lemma moment_add (domain : ι ↪ F) (s : ℕ) (ω : F) (u v : ι → Fin s → F) (d : ℕ) :
    moment domain s ω (u + v) d = moment domain s ω u d + moment domain s ω v d := by
  unfold moment
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.add_apply]
  ring

lemma moment_smul (domain : ι ↪ F) (s : ℕ) (ω : F) (c : F) (u : ι → Fin s → F) (d : ℕ) :
    moment domain s ω (c • u) d = c * moment domain s ω u d := by
  unfold moment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma moment_zero (domain : ι ↪ F) (s : ℕ) (ω : F) (d : ℕ) :
    moment domain s ω 0 d = 0 := by
  simp [moment]

lemma moment_sum {α : Type} [DecidableEq α] (domain : ι ↪ F) (s : ℕ) (ω : F) (S : Finset α)
    (a : α → F) (u : α → ι → Fin s → F) (d : ℕ) :
    moment domain s ω (∑ t ∈ S, a t • u t) d = ∑ t ∈ S, a t * moment domain s ω (u t) d := by
  induction S using Finset.induction with
  | empty => simp [moment_zero]
  | insert t S ht ih =>
    rw [Finset.sum_insert ht, moment_add, moment_smul, ih, Finset.sum_insert ht]

/-- Top coefficient of an interpolant as a Lagrange-weight sum. -/
lemma coeff_top_eq_sum {α : Type} [DecidableEq α] {S : Finset α} {v : α → F}
    (hv : Set.InjOn v S) (Q : Polynomial F) (hQ : Q.degree < S.card) :
    Q.coeff (S.card - 1) = ∑ a ∈ S, Q.eval (v a) * (∏ b ∈ S.erase a, (v a - v b))⁻¹ := by
  have hQeq : Q = Lagrange.interpolate S v (fun a => Q.eval (v a)) :=
    Lagrange.eq_interpolate hv hQ
  nth_rewrite 1 [hQeq]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro a ha
  rw [coeff_C_mul]
  have hcoeff : (Lagrange.basis S v a).coeff (S.card - 1)
      = (∏ b ∈ S.erase a, (v a - v b))⁻¹ := by
    have h1 := Lagrange.leadingCoeff_basis hv ha
    rw [leadingCoeff, Lagrange.natDegree_basis hv ha] at h1
    exact h1
  rw [hcoeff]

lemma moment_eval {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (P : Polynomial F) (d : ℕ)
    (hdeg : (X ^ d * P).degree < ((s * Fintype.card ι : ℕ) : WithBot ℕ)) :
    moment domain s ω (fun i j => P.eval (pt domain s ω i j)) d
      = (X ^ d * P).coeff (s * Fintype.card ι - 1) := by
  have hcard : (Finset.univ : Finset (ι × Fin s)).card = s * Fintype.card ι := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hsum := coeff_top_eq_sum (S := (Finset.univ : Finset (ι × Fin s)))
    (v := fun a : ι × Fin s => pt domain s ω a.1 a.2)
    (pt_injective hadm hω).injOn (X ^ d * P) (by rwa [hcard])
  rw [hcard] at hsum
  rw [hsum]
  unfold moment wt
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [eval_mul, eval_pow, eval_X]
  ring

lemma moment_eq_zero_of_mem {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) {u : ι → Fin s → F}
    (hu : u ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω)
    {d : ℕ} (hd : d ≤ s) : moment domain s ω u d = 0 := by
  obtain ⟨P, hP, huP⟩ := (ReedSolomon.Folded.mem_frsCode_iff domain _ s ω u).mp hu
  have hu_eq : u = fun i j => P.eval (pt domain s ω i j) := by
    funext i j
    exact huP i j
  have hk : s + (s * (Fintype.card ι - 1) - 1) = s * Fintype.card ι - 1 := by
    have h1 : 1 ≤ s * (Fintype.card ι - 1) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have h2 : s * (Fintype.card ι - 1) = s * Fintype.card ι - s := by
      rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hdegP : P.degree < (s * (Fintype.card ι - 1) - 1 : ℕ) := Polynomial.mem_degreeLT.mp hP
  have hdeg : (X ^ d * P).degree < ((s * Fintype.card ι - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    have hsn : s ≤ s * Fintype.card ι - 1 := by
      have h := Nat.mul_le_mul_left s hn
      omega
    have hdm : d ≤ m := by omega
    rw [Polynomial.coeff_X_pow_mul', if_pos hdm]
    apply coeff_eq_zero_of_degree_lt
    refine lt_of_lt_of_le hdegP ?_
    exact_mod_cast (by omega : s * (Fintype.card ι - 1) - 1 ≤ m - d)
  rw [hu_eq, moment_eval hadm hω P d
    (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.sub_le _ _))]
  exact coeff_eq_zero_of_degree_lt hdeg

/-- Solving a unit lower-triangular system by induction on the bound. -/
lemma triangular_solve {T : ℕ → ℕ → F} {μ : ℕ → F} :
    ∀ bound : ℕ, (∀ d ≤ bound, T d d = 1) →
      (∀ d' d, d' < d → d ≤ bound → T d' d = 0) →
      ∃ a : ℕ → F, ∀ d' ≤ bound, ∑ d ∈ Finset.range (d' + 1), T d' d * a d = μ d' := by
  intro bound
  induction bound with
  | zero =>
    intro hdiag _
    refine ⟨fun d => if d = 0 then μ 0 else 0, fun d' hd' => ?_⟩
    interval_cases d'
    simp [hdiag 0 le_rfl]
  | succ bound ih =>
    intro hdiag habove
    obtain ⟨a, ha⟩ := ih (fun d hd => hdiag d (by omega))
      (fun d' d h1 h2 => habove d' d h1 (by omega))
    refine ⟨Function.update a (bound + 1)
      (μ (bound + 1) - ∑ d ∈ Finset.range (bound + 1), T (bound + 1) d * a d), ?_⟩
    intro d' hd'
    rcases Nat.lt_or_eq_of_le hd' with hlt | rfl
    · have hd'le : d' ≤ bound := by omega
      rw [← ha d' hd'le]
      apply Finset.sum_congr rfl
      intro d hd
      have hdle : d ≤ bound := by
        have := Finset.mem_range.mp hd
        omega
      rw [Function.update_of_ne (by omega : d ≠ bound + 1)]
    · rw [Finset.sum_range_succ]
      have hlast : T (bound + 1) (bound + 1) *
          Function.update a (bound + 1)
            (μ (bound + 1) - ∑ d ∈ Finset.range (bound + 1), T (bound + 1) d * a d)
            (bound + 1)
          = μ (bound + 1) - ∑ d ∈ Finset.range (bound + 1), T (bound + 1) d * a d := by
        rw [Function.update_self, hdiag _ le_rfl, one_mul]
      rw [hlast]
      have hprev : ∑ d ∈ Finset.range (bound + 1), T (bound + 1) d *
            Function.update a (bound + 1)
              (μ (bound + 1) - ∑ d ∈ Finset.range (bound + 1), T (bound + 1) d * a d) d
          = ∑ d ∈ Finset.range (bound + 1), T (bound + 1) d * a d := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdle : d ≤ bound := by
          have := Finset.mem_range.mp hd
          omega
        rw [Function.update_of_ne (by omega : d ≠ bound + 1)]
      rw [hprev]
      abel

lemma moment_monomial {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) {d d' : ℕ} (hd : d ≤ s) (hd' : d' ≤ d) :
    moment domain s ω
        (fun i j => (X ^ (s * Fintype.card ι - 1 - d)).eval (pt domain s ω i j)) d'
      = if d' = d then 1 else 0 := by
  have hN : 2 ≤ s * Fintype.card ι := by
    calc 2 = 1 * 2 := rfl
      _ ≤ s * Fintype.card ι := Nat.mul_le_mul hs hn
  have hdN : d ≤ s * Fintype.card ι - 1 := by
    have h := Nat.mul_le_mul_left s hn
    omega
  have hexp : d' + (s * Fintype.card ι - 1 - d) ≤ s * Fintype.card ι - 1 := by omega
  have hdeg : (X ^ d' * X ^ (s * Fintype.card ι - 1 - d) : Polynomial F).degree
      < ((s * Fintype.card ι : ℕ) : WithBot ℕ) := by
    rw [← pow_add, degree_X_pow]
    exact_mod_cast (by omega : d' + (s * Fintype.card ι - 1 - d) < s * Fintype.card ι)
  rw [moment_eval hadm hω _ d' hdeg, ← pow_add, coeff_X_pow]
  by_cases h : d' = d
  · rw [if_pos h, if_pos]
    omega
  · rw [if_neg h, if_neg]
    omega

lemma exists_moment_eq {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (μ : ℕ → F) :
    ∃ u : ι → Fin s → F, ∀ d ≤ s, moment domain s ω u d = μ d := by
  set T : ℕ → ℕ → F := fun d' d => moment domain s ω
    (fun i j => (X ^ (s * Fintype.card ι - 1 - d)).eval (pt domain s ω i j)) d' with hT
  obtain ⟨a, ha⟩ := triangular_solve (T := T) (μ := μ) s
    (fun d hd => by
      have h := moment_monomial hadm hω hn hs hd le_rfl
      rwa [if_pos rfl] at h)
    (fun d' d hlt hd => by
      have h := moment_monomial hadm hω hn hs hd (le_of_lt hlt)
      rwa [if_neg (ne_of_lt hlt)] at h)
  refine ⟨∑ d ∈ Finset.range (s + 1), a d •
    (fun i j => (X ^ (s * Fintype.card ι - 1 - d)).eval (pt domain s ω i j)), ?_⟩
  intro d' hd'
  rw [moment_sum]
  have htrunc : ∑ d ∈ Finset.range (s + 1), a d * T d' d
      = ∑ d ∈ Finset.range (d' + 1), T d' d * a d := by
    rw [Finset.sum_subset (Finset.range_mono (by omega : d' + 1 ≤ s + 1))]
    · apply Finset.sum_congr rfl
      intro d _
      ring
    · intro d hd hdnot
      have hdle : d ≤ s := by
        have := Finset.mem_range.mp hd
        omega
      have hgt : d' < d := by
        by_contra h
        push_neg at h
        exact hdnot (Finset.mem_range.mpr (by omega))
      have h := moment_monomial hadm hω hn hs hdle (le_of_lt hgt)
      rw [if_neg (ne_of_lt hgt)] at h
      simp [show T d' d = 0 from h]
  rw [htrunc, ha d' hd']

/-- The moment map to `Fin (s+1) → F`. -/
def momentMap (domain : ι ↪ F) (s : ℕ) (ω : F) :
    (ι → Fin s → F) →ₗ[F] (Fin (s + 1) → F) where
  toFun u d := moment domain s ω u d
  map_add' u v := funext fun d => moment_add domain s ω u v d
  map_smul' c u := funext fun d => moment_smul domain s ω c u d

lemma ker_momentMap_eq {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) :
    LinearMap.ker (momentMap domain s ω)
      = ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω := by
  have hle : ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω
      ≤ LinearMap.ker (momentMap domain s ω) := by
    intro u hu
    rw [LinearMap.mem_ker]
    funext d
    exact moment_eq_zero_of_mem hadm hω hn hs hu (by omega : (d : ℕ) ≤ s)
  refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  have hsurj : Function.Surjective (momentMap domain s ω) := by
    intro μ
    obtain ⟨u, hu⟩ := exists_moment_eq hadm hω hn hs (fun d => if h : d ≤ s then μ ⟨d, by omega⟩ else 0)
    refine ⟨u, funext fun d => ?_⟩
    have hd : (d : ℕ) ≤ s := by omega
    show moment domain s ω u d = μ d
    rw [hu d hd]
    simp [hd]
  have hfin := LinearMap.finrank_range_add_finrank_ker (momentMap domain s ω)
  rw [LinearMap.range_eq_top.mpr hsurj] at hfin
  have htop : Module.finrank F (⊤ : Submodule F (Fin (s + 1) → F)) = s + 1 := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hdom : Module.finrank F (ι → Fin s → F) = Fintype.card ι * s := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcode : Module.finrank F
      (ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω)
      = s * (Fintype.card ι - 1) - 1 := by
    apply ReedSolomon.Folded.dim_frsCode domain _ s ω hadm hω
    have h1 : s * (Fintype.card ι - 1) ≤ s * Fintype.card ι :=
      Nat.mul_le_mul_left s (Nat.sub_le _ _)
    omega
  rw [htop, hdom] at hfin
  rw [hcode]
  have h1 : 1 ≤ s * (Fintype.card ι - 1) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h2 : Fintype.card ι * s = s * Fintype.card ι := Nat.mul_comm _ _
  have h3 : s * (Fintype.card ι - 1) = s * Fintype.card ι - s := by
    rw [Nat.mul_sub, Nat.mul_one]
  omega

lemma mem_code_of_moment_eq_zero {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) {u : ι → Fin s → F}
    (hu : ∀ d ≤ s, moment domain s ω u d = 0) :
    u ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω := by
  have hker : u ∈ LinearMap.ker (momentMap domain s ω) := by
    rw [LinearMap.mem_ker]
    funext d
    exact hu d (by omega : (d : ℕ) ≤ s)
  rwa [ker_momentMap_eq hadm hω hn hs] at hker

lemma aux_coeff (domain : ι ↪ F) (s : ℕ) (ω : F) (u : ι → Fin s → F)
    {r : ℕ} (hr : r ≤ s) :
    (aux domain s ω u).coeff r = aCoeff s ω r * moment domain s ω u (s - r) := by
  unfold aux
  rw [finsetSum_coeff, Finset.sum_eq_single r]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro b hb hbr
    rw [coeff_C_mul_X_pow, if_neg (fun h => hbr h.symm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

lemma aux_coeff_eq_zero_of_gt (domain : ι ↪ F) (s : ℕ) (ω : F) (u : ι → Fin s → F)
    {r : ℕ} (hr : s < r) : (aux domain s ω u).coeff r = 0 := by
  unfold aux
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro b hb
  have hble : b ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  rw [coeff_C_mul_X_pow, if_neg (by omega : r ≠ b)]

lemma aux_natDegree_le (domain : ι ↪ F) (s : ℕ) (ω : F) (u : ι → Fin s → F) :
    (aux domain s ω u).natDegree ≤ s := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  exact aux_coeff_eq_zero_of_gt domain s ω u hm

lemma aux_eq_zero_of_mem {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) {u : ι → Fin s → F}
    (hu : u ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω) :
    aux domain s ω u = 0 := by
  ext r
  rw [coeff_zero]
  by_cases hr : r ≤ s
  · rw [aux_coeff domain s ω u hr,
      moment_eq_zero_of_mem hadm hω hn hs hu (Nat.sub_le s r), mul_zero]
  · exact aux_coeff_eq_zero_of_gt domain s ω u (by omega)

lemma aux_ne_zero_of_not_mem {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (hωs : ω ^ s ≠ 1)
    {u : ι → Fin s → F}
    (hu : u ∉ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω) :
    aux domain s ω u ≠ 0 := by
  obtain ⟨x0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  intro haux
  apply hu
  apply mem_code_of_moment_eq_zero hadm hω hn hs
  intro d hd
  have hcoeff := congrArg (fun p : Polynomial F => p.coeff (s - d)) haux
  rw [aux_coeff domain s ω u (Nat.sub_le s d), coeff_zero,
    Nat.sub_sub_self hd] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_left
    (aCoeff_ne_zero_of_pow_ne hadm x0 hω hωs (s - d) (Nat.sub_le s d))

lemma exists_aux_eq {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (hωs : ω ^ s ≠ 1)
    (P : Polynomial F) (hP : P.natDegree ≤ s) :
    ∃ u : ι → Fin s → F, aux domain s ω u = P := by
  obtain ⟨x0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, hu⟩ := exists_moment_eq hadm hω hn hs
    (fun d => P.coeff (s - d) / aCoeff s ω (s - d))
  refine ⟨u, ?_⟩
  ext r
  by_cases hr : r ≤ s
  · rw [aux_coeff domain s ω u hr, hu (s - r) (Nat.sub_le s r),
      Nat.sub_sub_self hr]
    field_simp [aCoeff_ne_zero_of_pow_ne hadm x0 hω hωs r hr]
  · rw [aux_coeff_eq_zero_of_gt domain s ω u (by omega)]
    exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega : s < r))).symm

lemma aux_eval_domain (domain : ι ↪ F) (s : ℕ) (ω : F) (u : ι → Fin s → F) (m : ι) :
    (aux domain s ω u).eval (domain m)
      = ∑ i ∈ Finset.univ.erase m, ∑ j, u i j * wt domain s ω i j
          * ∏ t ∈ Finset.range s, (pt domain s ω i j - ω ^ t * domain m) := by
  have step1 : (aux domain s ω u).eval (domain m)
      = ∑ i, ∑ j, u i j * wt domain s ω i j
          * ∏ t ∈ Finset.range s, (pt domain s ω i j - ω ^ t * domain m) := by
    unfold aux
    rw [eval_finsetSum]
    have hterm : ∀ r ∈ Finset.range (s + 1),
        (C (aCoeff s ω r * moment domain s ω u (s - r)) * X ^ r).eval (domain m)
          = ∑ i, ∑ j, u i j * wt domain s ω i j
              * (aCoeff s ω r * (pt domain s ω i j) ^ (s - r) * (domain m) ^ r) := by
      intro r _
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      unfold moment
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    congr 1
    exact (expand_prod s ω (pt domain s ω i j) (domain m)).symm
  rw [step1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  have hm0 : ∑ j, u m j * wt domain s ω m j
      * ∏ t ∈ Finset.range s, (pt domain s ω m j - ω ^ t * domain m) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hprod : ∏ t ∈ Finset.range s, (pt domain s ω m j - ω ^ t * domain m) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt)
      unfold pt
      ring
    rw [hprod, mul_zero]
  rw [hm0, zero_add]

lemma exists_mem_agree_off_iff {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (u : ι → Fin s → F) (m : ι) :
    (∃ c ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω,
      ∀ i ≠ m, c i = u i)
    ↔ (aux domain s ω u).eval (domain m) = 0 := by
  constructor
  · rintro ⟨c, hc, hagree⟩
    rw [aux_eval_domain]
    have hsum : (∑ i ∈ Finset.univ.erase m, ∑ j, u i j * wt domain s ω i j
          * ∏ t ∈ Finset.range s, (pt domain s ω i j - ω ^ t * domain m))
        = ∑ i ∈ Finset.univ.erase m, ∑ j, c i j * wt domain s ω i j
          * ∏ t ∈ Finset.range s, (pt domain s ω i j - ω ^ t * domain m) := by
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      rw [hagree i him]
    rw [hsum, ← aux_eval_domain domain s ω c m,
      aux_eq_zero_of_mem hadm hω hn hs hc]
    simp
  · intro haux
    set S : Finset (ι × Fin s) := Finset.univ.filter (fun a => a.1 ≠ m) with hSdef
    have hS : S = (Finset.univ.erase m) ×ˢ Finset.univ := by
      ext a
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_erase]
      tauto
    have hScard : S.card = s * (Fintype.card ι - 1) := by
      rw [hS, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ m),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
    have hv : Set.InjOn (fun a : ι × Fin s => pt domain s ω a.1 a.2) S :=
      (pt_injective hadm hω).injOn.mono (Set.subset_univ _)
    set Q := Lagrange.interpolate S (fun a : ι × Fin s => pt domain s ω a.1 a.2)
      (fun a : ι × Fin s => u a.1 a.2) with hQdef
    have hQdeg : Q.degree < S.card := Lagrange.degree_interpolate_lt _ hv
    have hcoeffQ : Q.coeff (s * (Fintype.card ι - 1) - 1) = 0 := by
      have hcoeff := coeff_top_eq_sum hv Q hQdeg
      rw [hScard] at hcoeff
      rw [hcoeff, ← haux, aux_eval_domain]
      have hsumS : (∑ a ∈ S, Q.eval (pt domain s ω a.1 a.2)
            * (∏ b ∈ S.erase a, (pt domain s ω a.1 a.2 - pt domain s ω b.1 b.2))⁻¹)
          = ∑ i ∈ Finset.univ.erase m, ∑ j, u i j
            * (∏ b ∈ S.erase (i, j), (pt domain s ω i j - pt domain s ω b.1 b.2))⁻¹ := by
        rw [hS, Finset.sum_product]
        apply Finset.sum_congr rfl
        intro i hi
        have him : i ≠ m := (Finset.mem_erase.mp hi).1
        apply Finset.sum_congr rfl
        intro j _
        have hmem : (i, j) ∈ S := by simp [hSdef, him]
        have heval := Lagrange.eval_interpolate_at_node
          (fun a : ι × Fin s => u a.1 a.2) hv hmem
        rw [heval]
      rw [hsumS]
      apply Finset.sum_congr rfl
      intro i hi
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      apply Finset.sum_congr rfl
      intro j _
      have hsplit : ∏ b ∈ Finset.univ.erase (i, j),
            (pt domain s ω i j - pt domain s ω b.1 b.2)
          = (∏ b ∈ S.erase (i, j), (pt domain s ω i j - pt domain s ω b.1 b.2))
            * ∏ t ∈ Finset.range s, (pt domain s ω i j - ω ^ t * domain m) := by
        have hprod := Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase (i, j))
          (fun b : ι × Fin s => b.1 = m)
          (fun b : ι × Fin s => pt domain s ω i j - pt domain s ω b.1 b.2)
        have hfilter1 : (Finset.univ.erase (i, j)).filter (fun b : ι × Fin s => b.1 = m)
            = {m} ×ˢ Finset.univ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
            Finset.mem_product, Finset.mem_singleton]
          constructor
          · rintro ⟨-, hb⟩; exact ⟨hb, trivial⟩
          · rintro ⟨hb, -⟩
            refine ⟨⟨?_, trivial⟩, hb⟩
            intro hbij
            apply him
            have : (i, j).1 = b.1 := congrArg Prod.fst hbij.symm
            simpa [hb] using this
        have hfilter2 : (Finset.univ.erase (i, j)).filter (fun b : ι × Fin s => ¬b.1 = m)
            = S.erase (i, j) := by
          ext b
          simp only [hSdef, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
          tauto
        rw [hfilter1, hfilter2] at hprod
        rw [← hprod, mul_comm]
        congr 1
        rw [Finset.prod_product, Finset.prod_singleton]
        rw [← Fin.prod_univ_eq_prod_range
          (fun t => pt domain s ω i j - ω ^ t * domain m) s]
        apply Finset.prod_congr rfl
        intro y _
        unfold pt
        ring
      have hB : ∏ t ∈ Finset.range s, (pt domain s ω i j - ω ^ t * domain m) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro t ht
        rw [Finset.mem_range] at ht
        rw [sub_ne_zero]
        intro heq
        apply him
        have hpt : pt domain s ω i j = pt domain s ω m ⟨t, ht⟩ := by
          calc pt domain s ω i j = ω ^ t * domain m := heq
            _ = pt domain s ω m ⟨t, ht⟩ := by unfold pt; ring
        have hpair := pt_injective hadm hω (a₁ := (i, j)) (a₂ := (m, ⟨t, ht⟩)) hpt
        exact congrArg (Prod.fst (α := ι) (β := Fin s)) hpair
      unfold wt
      rw [hsplit, mul_inv]
      field_simp
      ring
    have hQmem : Q ∈ Polynomial.degreeLT F (s * (Fintype.card ι - 1) - 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro r hr
      rcases Nat.lt_or_eq_of_le hr with hlt | rfl
      · apply coeff_eq_zero_of_degree_lt
        refine lt_of_lt_of_le hQdeg ?_
        rw [hScard]
        have h1 : 1 ≤ s * (Fintype.card ι - 1) :=
          Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        exact_mod_cast (by omega : s * (Fintype.card ι - 1) ≤ r)
      · exact hcoeffQ
    refine ⟨fun i j => Q.eval (pt domain s ω i j), ?_, ?_⟩
    · rw [ReedSolomon.Folded.mem_frsCode_iff]
      exact ⟨Q, hQmem, fun i j => rfl⟩
    · intro i hi
      funext j
      have hmem : (i, j) ∈ S := by
        simp [hSdef, hi]
      have heval := Lagrange.eval_interpolate_at_node (fun a : ι × Fin s => u a.1 a.2) hv hmem
      exact heval

lemma eq_of_mem_agree_off {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) {c c' : ι → Fin s → F}
    (hc : c ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω)
    (hc' : c' ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω)
    (m : ι) (h : ∀ i ≠ m, c i = c' i) : c = c' := by
  obtain ⟨P, hP, hcP⟩ := (ReedSolomon.Folded.mem_frsCode_iff domain _ s ω c).mp hc
  obtain ⟨Q, hQ, hcQ⟩ := (ReedSolomon.Folded.mem_frsCode_iff domain _ s ω c').mp hc'
  have hPQ : P = Q := by
    by_cases hdiff : P - Q = 0
    · exact sub_eq_zero.mp hdiff
    · exfalso
      have hnat : (P - Q).natDegree < s * (Fintype.card ι - 1) - 1 := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hdiff]
        exact Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ hP hQ)
      have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q)
        (f := fun a : {i // i ∈ Finset.univ.erase m} × Fin s => pt domain s ω a.1.1 a.2)
        (by
          intro a b hab
          have hpair := pt_injective hadm hω (a₁ := (a.1.1, a.2)) (a₂ := (b.1.1, b.2)) hab
          have h1 : a.1.1 = b.1.1 := congrArg (Prod.fst (α := ι) (β := Fin s)) hpair
          have h2 : a.2 = b.2 := congrArg (Prod.snd (α := ι) (β := Fin s)) hpair
          exact Prod.ext (Subtype.ext h1) h2)
        (by
          intro a
          have him : a.1.1 ≠ m := (Finset.mem_erase.mp a.1.2).1
          rw [eval_sub]
          have hPc : P.eval (pt domain s ω a.1.1 a.2) = c a.1.1 a.2 := (hcP a.1.1 a.2).symm
          have hQc : Q.eval (pt domain s ω a.1.1 a.2) = c' a.1.1 a.2 := (hcQ a.1.1 a.2).symm
          rw [hPc, hQc, h a.1.1 him, sub_self])
        (by
          rw [Fintype.card_prod, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ m),
            Finset.card_univ, Fintype.card_fin]
          have h1 : 1 ≤ s * (Fintype.card ι - 1) :=
            Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
          have h2 : (Fintype.card ι - 1) * s = s * (Fintype.card ι - 1) := Nat.mul_comm _ _
          omega)
      exact hdiff hzero
  funext i j
  rw [hcP i j, hcQ i j, hPQ]

lemma hamming_le_one_of_mem_close {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hn : 2 ≤ Fintype.card ι) {u c : ι → Fin s → F}
    (hc : c ∈ Code.closeCodewordsRel
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      u (1 / (Fintype.card ι : ℝ))) :
    hammingDist u c ≤ 1 ∧
      c ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [Code.mem_closeCodewordsRel_iff] at hc
  refine ⟨?_, hc.1⟩
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  rw [Code.relHammingDist_coe] at hc
  have hle : (hammingDist u c : ℝ) ≤ 1 := by
    have h := hc.2
    rw [div_le_div_iff_of_pos_right hnR] at h
    simpa using h
  exact_mod_cast hle

lemma mem_close_of_agree_off {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hn : 2 ≤ Fintype.card ι) {u c : ι → Fin s → F} {m : ι}
    (hc : c ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω)
    (h : ∀ i ≠ m, c i = u i) :
    c ∈ Code.closeCodewordsRel
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      u (1 / (Fintype.card ι : ℝ)) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [Code.mem_closeCodewordsRel_iff]
  refine ⟨hc, ?_⟩
  have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  rw [Code.relHammingDist_coe]
  have hham : hammingDist u c ≤ 1 := by
    have hsub : Finset.univ.filter (fun i => u i ≠ c i) ⊆ {m} := by
      intro i hi
      rw [Finset.mem_filter] at hi
      by_contra him
      rw [Finset.mem_singleton] at him
      exact hi.2 (h i him).symm
    calc hammingDist u c = (Finset.univ.filter (fun i => u i ≠ c i)).card := rfl
      _ ≤ ({m} : Finset ι).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton m
  have hhamR : (hammingDist u c : ℝ) ≤ 1 := by exact_mod_cast hham
  rw [div_le_div_iff_of_pos_right hnR]
  simpa using hhamR

lemma exists_agree_off_of_hamming_le_one {s : ℕ} (hn : 2 ≤ Fintype.card ι)
    {u c : ι → Fin s → F} (hham : hammingDist u c ≤ 1) :
    ∃ m : ι, ∀ i ≠ m, c i = u i := by
  obtain ⟨x0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set D := Finset.univ.filter (fun i => u i ≠ c i) with hDdef
  have hDcard : D.card ≤ 1 := hham
  by_cases hD : D = ∅
  · refine ⟨x0, fun i _ => ?_⟩
    by_contra hne
    have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h => hne h.symm⟩
    rw [hD] at hiD
    simp at hiD
  · have hcard1 : D.card = 1 := by
      have hpos : 0 < D.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hD)
      omega
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard1
    refine ⟨m, fun i hi => ?_⟩
    by_contra hne
    have hiD : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h => hne h.symm⟩
    rw [hm] at hiD
    exact hi (Finset.mem_singleton.mp hiD)

lemma list_card_le_core {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (u : ι → Fin s → F)
    (T : Finset (ι → Fin s → F))
    (hT : ∀ c ∈ T, c ∈ Code.closeCodewordsRel
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      u (1 / (Fintype.card ι : ℝ))) :
    (u ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω ∧ T.card ≤ 1)
      ∨ (u ∉ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω
          ∧ T.card ≤ (Finset.univ.filter
            (fun m => (aux domain s ω u).eval (domain m) = 0)).card) := by
  by_cases hu : u ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω
  · left
    refine ⟨hu, ?_⟩
    have hsub : T ⊆ {u} := by
      intro c hc
      obtain ⟨hham, hcC⟩ := hamming_le_one_of_mem_close hn (hT c hc)
      obtain ⟨m, hm⟩ := exists_agree_off_of_hamming_le_one hn hham
      rw [Finset.mem_singleton]
      exact eq_of_mem_agree_off hadm hω hn hs hcC hu m hm
    calc T.card ≤ ({u} : Finset (ι → Fin s → F)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton u
  · right
    refine ⟨hu, ?_⟩
    obtain ⟨x0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hex : ∀ c : ι → Fin s → F, ∃ m : ι, c ∈ T → ∀ i ≠ m, c i = u i := by
      intro c
      by_cases hc : c ∈ T
      · obtain ⟨hham, -⟩ := hamming_le_one_of_mem_close hn (hT c hc)
        obtain ⟨m, hm⟩ := exists_agree_off_of_hamming_le_one hn hham
        exact ⟨m, fun _ => hm⟩
      · exact ⟨x0, fun h => absurd h hc⟩
    choose mOf hmOf using hex
    apply Finset.card_le_card_of_injOn mOf
    · intro c hc
      obtain ⟨-, hcC⟩ := hamming_le_one_of_mem_close hn (hT c hc)
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (exists_mem_agree_off_iff hadm hω hn hs u (mOf c)).mp ⟨c, hcC, hmOf c hc⟩
    · intro c hc c' hc' heq
      obtain ⟨-, hcC⟩ := hamming_le_one_of_mem_close hn (hT c hc)
      obtain ⟨-, hc'C⟩ := hamming_le_one_of_mem_close hn (hT c' hc')
      apply eq_of_mem_agree_off hadm hω hn hs hcC hc'C (mOf c)
      intro i hi
      rw [hmOf c hc i hi, hmOf c' hc' i (heq ▸ hi)]

lemma card_root_filter_le (domain : ι ↪ F) (s : ℕ) (ω : F) (u : ι → Fin s → F)
    (haux : aux domain s ω u ≠ 0) :
    (Finset.univ.filter (fun m => (aux domain s ω u).eval (domain m) = 0)).card ≤ s := by
  calc (Finset.univ.filter (fun m => (aux domain s ω u).eval (domain m) = 0)).card
      = ((Finset.univ.filter
          (fun m => (aux domain s ω u).eval (domain m) = 0)).image domain).card :=
        (Finset.card_image_of_injective _ domain.injective).symm
    _ ≤ (aux domain s ω u).roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_filter] at hm
        rw [Multiset.mem_toFinset, Polynomial.mem_roots haux]
        exact hm.2
    _ ≤ (aux domain s ω u).roots.card := Multiset.toFinset_card_le _
    _ ≤ (aux domain s ω u).natDegree := Polynomial.card_roots' _
    _ ≤ s := aux_natDegree_le domain s ω u

lemma list_card_le_min {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (hωs : ω ^ s ≠ 1) (u : ι → Fin s → F)
    (T : Finset (ι → Fin s → F))
    (hT : ∀ c ∈ T, c ∈ Code.closeCodewordsRel
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      u (1 / (Fintype.card ι : ℝ))) :
    T.card ≤ min (Fintype.card ι) s := by
  rcases list_card_le_core hadm hω hn hs u T hT with ⟨-, h1⟩ | ⟨hu, h⟩
  · omega
  · have hle_s := card_root_filter_le domain s ω u
      (aux_ne_zero_of_not_mem hadm hω hn hs hωs hu)
    have hle_n : (Finset.univ.filter
        (fun m => (aux domain s ω u).eval (domain m) = 0)).card ≤ Fintype.card ι := by
      calc (Finset.univ.filter (fun m => (aux domain s ω u).eval (domain m) = 0)).card
          ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = Fintype.card ι := Finset.card_univ
    omega

lemma list_card_le_card {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (u : ι → Fin s → F)
    (T : Finset (ι → Fin s → F))
    (hT : ∀ c ∈ T, c ∈ Code.closeCodewordsRel
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      u (1 / (Fintype.card ι : ℝ))) :
    T.card ≤ Fintype.card ι := by
  rcases list_card_le_core hadm hω hn hs u T hT with ⟨-, h1⟩ | ⟨-, h⟩
  · omega
  · have hle_n : (Finset.univ.filter
        (fun m => (aux domain s ω u).eval (domain m) = 0)).card ≤ Fintype.card ι := by
      calc (Finset.univ.filter (fun m => (aux domain s ω u).eval (domain m) = 0)).card
          ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = Fintype.card ι := Finset.card_univ
    omega

lemma lambda_ge_of_injOn {domain : ι ↪ F} {s : ℕ} {ω : F} (M : Finset ι)
    (u : ι → Fin s → F) (cOf : ι → ι → Fin s → F)
    (hinj : Set.InjOn cOf M)
    (hclose : ∀ m ∈ M, cOf m ∈ Code.closeCodewordsRel
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      u (1 / (Fintype.card ι : ℝ))) :
    (M.card : ℕ∞) ≤ Code.Lambda
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      (1 / (Fintype.card ι : ℝ)) := by
  have hsub : ↑(M.image cOf) ⊆ Code.closeCodewordsRel
      ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      u (1 / (Fintype.card ι : ℝ)) := by
    intro c hc
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    exact hclose m hm
  have h := Code.encard_le_Lambda_of_subset_closeCodewordsRel hsub
  rwa [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hinj] at h

lemma exists_codewords_of_root {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω) (hω : ω ≠ 0)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (u : ι → Fin s → F) (M : Finset ι)
    (hroot : ∀ m ∈ M, (aux domain s ω u).eval (domain m) = 0) :
    ∃ cOf : ι → ι → Fin s → F, ∀ m ∈ M,
      cOf m ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω
        ∧ ∀ i ≠ m, cOf m i = u i := by
  have hex : ∀ m : ι, ∃ c : ι → Fin s → F, m ∈ M →
      c ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω
        ∧ ∀ i ≠ m, c i = u i := by
    intro m
    by_cases hm : m ∈ M
    · obtain ⟨c, hc, hagree⟩ :=
        (exists_mem_agree_off_iff hadm hω hn hs u m).mpr (hroot m hm)
      exact ⟨c, fun _ => ⟨hc, hagree⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose cOf hcOf using hex
  exact ⟨cOf, fun m hm => hcOf m hm⟩

lemma injOn_codewords_of_not_mem {domain : ι ↪ F} {s : ℕ} {ω : F}
    (u : ι → Fin s → F) (M : Finset ι) (cOf : ι → ι → Fin s → F)
    (hu : u ∉ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω)
    (hcOf : ∀ m ∈ M,
      cOf m ∈ ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω
        ∧ ∀ i ≠ m, cOf m i = u i) :
    Set.InjOn cOf M := by
  intro m hm l hl heq
  by_contra hne
  apply hu
  have hueq : u = cOf m := by
    funext i
    by_cases hi : i = m
    · subst hi
      rw [heq]
      exact ((hcOf l hl).2 _ hne).symm
    · exact ((hcOf m hm).2 i hi).symm
  rw [hueq]
  exact (hcOf m hm).1

/-- Exact list size of the folded Reed–Solomon code at `k = s(n-1)-1`, radius `1/n`,
when `ω^s ≠ 1`: it is `min n s`. -/
theorem result_of_pow_ne_one (F ι : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (domain : ι ↪ F) (s : ℕ) (ω : F)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s) (hω : ω ≠ 0)
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω)
    (hωs : ω ^ s ≠ 1) :
    Code.Lambda
        ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
          Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
        (1 / (Fintype.card ι : ℝ))
      = (min (Fintype.card ι) s : ℕ∞) := by
  apply le_antisymm
  · apply Code.Lambda_le_of_forall_finset_card_le
    intro u T hT
    exact list_card_le_min hadm hω hn hs hωs u T hT
  · obtain ⟨M, -, hMcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset ι)) (n := min (Fintype.card ι) s)
      (by rw [Finset.card_univ]; exact min_le_left _ _)
    set Pstar : Polynomial F := ∏ m ∈ M, (X - C (domain m)) with hPstar
    have hPdeg : Pstar.natDegree ≤ s := by
      rw [hPstar]
      calc (∏ m ∈ M, (X - C (domain m))).natDegree ≤ ∑ m ∈ M, (X - C (domain m)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _m ∈ M, 1 := Finset.sum_le_sum (f := fun m => (X - C (domain m)).natDegree) (g := fun _ => 1) fun m _ => Polynomial.natDegree_X_sub_C_le _
        _ = M.card := by simp
        _ ≤ s := by rw [hMcard]; exact min_le_right _ _
    obtain ⟨u, huaux⟩ := exists_aux_eq hadm hω hn hs hωs Pstar hPdeg
    have hu_not_mem : u ∉ ReedSolomon.Folded.frsCode
        domain (s * (Fintype.card ι - 1) - 1) s ω := by
      intro hu
      have h0 : Pstar = 0 := by
        rw [← huaux]
        exact aux_eq_zero_of_mem hadm hω hn hs hu
      rw [hPstar] at h0
      exact (Finset.prod_ne_zero_iff.mpr fun m _ => Polynomial.X_sub_C_ne_zero _) h0
    have hroot : ∀ m ∈ M, (aux domain s ω u).eval (domain m) = 0 := by
      intro m hm
      rw [huaux, hPstar, eval_prod]
      apply Finset.prod_eq_zero hm
      simp
    obtain ⟨cOf, hcOf⟩ := exists_codewords_of_root hadm hω hn hs u M hroot
    have hge := lambda_ge_of_injOn M u cOf
      (injOn_codewords_of_not_mem u M cOf hu_not_mem hcOf)
      (fun m hm => mem_close_of_agree_off hn (hcOf m hm).1 (hcOf m hm).2)
    rwa [hMcard] at hge

lemma aux_eq_zero_of_moment_delta {domain : ι ↪ F} {s : ℕ} {ω : F}
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω)
    (hn : 2 ≤ Fintype.card ι) (hs : 2 ≤ s) (hωs : ω ^ s = 1)
    (u : ι → Fin s → F)
    (hu : ∀ d ≤ s, moment domain s ω u d = if d = 1 then 1 else 0) :
    aux domain s ω u = 0 := by
  obtain ⟨x0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  ext r
  rw [coeff_zero]
  by_cases hr : r ≤ s
  · rw [aux_coeff domain s ω u hr]
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.sub_zero, hu s (le_refl s), if_neg (by omega : s ≠ 1), mul_zero]
    · by_cases hrs : r = s
      · subst hrs
        rw [Nat.sub_self, hu 0 (by omega), if_neg (by norm_num : (0 : ℕ) ≠ 1), mul_zero]
      · rw [aCoeff_eq_zero_of_pow_eq hadm x0 hωs r (by omega) (by omega), zero_mul]
  · exact aux_coeff_eq_zero_of_gt domain s ω u (by omega)

/-- Exact list size of the folded Reed–Solomon code at `k = s(n-1)-1`, radius `1/n`,
when `2 ≤ s` and `ω^s = 1`: it is `n`. -/
theorem result_of_pow_eq_one (F ι : Type) [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (domain : ι ↪ F) (s : ℕ) (ω : F)
    (hn : 2 ≤ Fintype.card ι) (hs : 2 ≤ s) (hω : ω ≠ 0)
    (hadm : ReedSolomon.Folded.Admissible (Finset.univ.map domain) s ω)
    (hωs : ω ^ s = 1) :
    Code.Lambda
        ((ReedSolomon.Folded.frsCode domain (s * (Fintype.card ι - 1) - 1) s ω :
          Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
        (1 / (Fintype.card ι : ℝ))
      = (Fintype.card ι : ℕ∞) := by
  apply le_antisymm
  · apply Code.Lambda_le_of_forall_finset_card_le
    intro u T hT
    exact list_card_le_card hadm hω hn (by omega) u T hT
  · obtain ⟨u, hu⟩ := exists_moment_eq hadm hω hn (by omega)
      (fun d => if d = 1 then 1 else 0)
    have hu_not_mem : u ∉ ReedSolomon.Folded.frsCode
        domain (s * (Fintype.card ι - 1) - 1) s ω := by
      intro hmem
      have h0 := moment_eq_zero_of_mem hadm hω hn (by omega) hmem (d := 1) (by omega)
      rw [hu 1 (by omega), if_pos rfl] at h0
      exact one_ne_zero h0
    have haux0 : aux domain s ω u = 0 :=
      aux_eq_zero_of_moment_delta hadm hn hs hωs u hu
    have hroot : ∀ m ∈ (Finset.univ : Finset ι), (aux domain s ω u).eval (domain m) = 0 := by
      intro m _
      rw [haux0]
      simp
    obtain ⟨cOf, hcOf⟩ := exists_codewords_of_root hadm hω hn (by omega) u Finset.univ hroot
    have hge := lambda_ge_of_injOn Finset.univ u cOf
      (injOn_codewords_of_not_mem u Finset.univ cOf hu_not_mem hcOf)
      (fun m hm => mem_close_of_agree_off hn (hcOf m hm).1 (hcOf m hm).2)
    rwa [Finset.card_univ] at hge

end FrsLambdaExact
