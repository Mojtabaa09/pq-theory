import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.EqualDegree
import Mathlib.Tactic
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/- Gate109 strip PR-B: exact equal-degree MCA error (q^2-q+1)/q^3 in the
   upper half n+d<2A of #3361's open strip cell (1<=d<A<=n<d+s).
   ONE dependency: #4948 (slug t5-equal-degree-strip-no-full-marked-line),
   root `Contribution.result` (no full marked line, N1<=q-1), declared as the
   sole dependency at packaging; this file uses only that root from it.
   Imports are a subset of #4948's imports (EqualDegree first, then
   Mathlib.Tactic). No shadowing constructs.
   Proof: a challenge is exceptional iff beta=0 and the scalar combination
   alpha*f+(1+alpha*theta)*g is marked-close (degree exactly d, agreement
   >=A); interpolation on d-1 agreement points kills beta!=0 and degree<d
   candidates. Counting then reduces to marked slopes, bounded by #4948. -/

open Finset Polynomial

namespace StripPrB

variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
  {domain : ι ↪ F} {d A s : ℕ}

/-- A word is marked-close if some degree-exactly-`d` polynomial agrees
with it on at least `A` domain points. -/
def Marked (domain : ι ↪ F) (d A : ℕ) (w : ι → F) : Prop :=
  ∃ P : F[X], P.degree = d ∧
    A ≤ #(ReedSolomon.polynomialAgreementSet domain w P)

theorem degree_C_mul_le (a : F) (p : F[X]) : (C a * p).degree ≤ p.degree := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [degree_C_mul ha]

omit [DecidableEq F] [Fintype ι] in
theorem degree_lt_of_degree_lt_card {p : F[X]} {T : Finset ι}
    (h : p.degree < #T) (hT : #T = d - 1) (hd : 1 ≤ d) : p.degree < d := by
  refine h.trans ?_
  rw [hT]
  exact_mod_cast Nat.sub_lt hd one_pos

/- Lagrange interpolation on a finset of domain points. -/
omit [DecidableEq F] [Fintype ι] in
theorem interp_exists (T : Finset ι) (w : ι → F) :
    ∃ U : F[X], U.degree < #T ∧ ∀ i ∈ T, U.eval (domain i) = w i := by
  classical
  refine ⟨Lagrange.interpolate T (⇑domain) w, ?_, ?_⟩
  · exact Lagrange.degree_interpolate_lt w
      (domain.injective.injOn)
  · intro i hi
    exact Lagrange.eval_interpolate_at_node w domain.injective.injOn hi

theorem marked_smul_iff {c : F} (hc : c ≠ 0) (w : ι → F) :
    Marked domain d A (fun i => c * w i) ↔ Marked domain d A w := by
  constructor
  · rintro ⟨P, hP, hA⟩
    refine ⟨C c⁻¹ * P, by rw [degree_C_mul (inv_ne_zero hc), hP], hA.trans_eq ?_⟩
    congr 1
    ext i
    simp only [ReedSolomon.mem_polynomialAgreementSet, eval_mul, eval_C]
    constructor
    · intro h
      have h' : c⁻¹ * P.eval (domain i) = c⁻¹ * (c * w i) := by rw [h]
      rwa [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at h'
    · intro h
      have h' : P.eval (domain i) = c * (c⁻¹ * P.eval (domain i)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
      rw [h', h]
  · rintro ⟨P, hP, hA⟩
    refine ⟨C c * P, by rw [degree_C_mul hc, hP], hA.trans_eq ?_⟩
    congr 1
    ext i
    simp only [ReedSolomon.mem_polynomialAgreementSet, eval_mul, eval_C]
    exact ⟨fun h => by rw [h], fun h => mul_left_cancel₀ hc h⟩

/-- Characterisation of exceptional challenges in the strip regime:
exactly the `beta = 0` challenges whose scalar combination is marked-close.
Only `1 <= d`, `d < A` and `n < d + s` are used. -/
theorem exceptional_iff (hd : 1 ≤ d) (hdA : d < A)
    (hns : Fintype.card ι < d + s) (f g : ι → F) (θ α β : F) :
    (∃ P, ReedSolomon.IsEqualDegreeExceptional domain f g d A s θ α β P) ↔
      β = 0 ∧ Marked domain d A (fun i => α * f i + (1 + α * θ) * g i) := by
  classical
  constructor
  · rintro ⟨P, hPdeg, hA, hexc⟩
    set S := ReedSolomon.polynomialAgreementSet domain
      (ReedSolomon.equalDegreeWord domain f g θ α β) P with hSdef
    obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (s := S) (n := d - 1)
      (by omega)
    have hword : ∀ i ∈ S, P.eval (domain i) =
        g i + (α + β * domain i) * (f i + θ * g i) := by
      intro i hi
      have h := (ReedSolomon.mem_polynomialAgreementSet domain
        (ReedSolomon.equalDegreeWord domain f g θ α β) P i).mp hi
      simpa [ReedSolomon.equalDegreeWord] using h
    -- Any decomposition agreeing with (f, g) on T has loss at most s.
    have key : ∀ F₀ G₀ : F[X], F₀.degree < d → G₀.degree < d →
        P = G₀ + ReedSolomon.affineMultiplier α β * (F₀ + C θ * G₀) →
        (∀ i ∈ T, F₀.eval (domain i) = f i ∧ G₀.eval (domain i) = g i) →
        False := by
      intro F₀ G₀ hF hG hEq hT
      have hloss := hexc F₀ G₀ hF hG hEq
      have hsub : {i ∈ S | F₀.eval (domain i) ≠ f i ∨
            G₀.eval (domain i) ≠ g i} ⊆ S \ T := by
        intro i hi
        simp only [mem_filter] at hi
        refine mem_sdiff.mpr ⟨hi.1, fun hiT => ?_⟩
        rcases hi.2 with h | h
        · exact h (hT i hiT).1
        · exact h (hT i hiT).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hTS, hTcard] at hcard
      have hSle : #S ≤ Fintype.card ι := by
        calc #S ≤ #(univ : Finset ι) := Finset.card_le_card (Finset.subset_univ S)
          _ = Fintype.card ι := Finset.card_univ
      omega
    by_cases hβ : β = 0
    · refine ⟨hβ, P, ?_, ?_⟩
      · by_contra hne
        have hPlt : P.degree < d := lt_of_le_of_ne hPdeg hne
        by_cases h1 : (1 + α * θ) = 0
        · obtain ⟨G₀, hGdeg, hGval⟩ := interp_exists (domain := domain) T g
          have hα : α ≠ 0 := by
            intro hα
            rw [hα] at h1
            simp at h1
          refine key (C α⁻¹ * P) G₀ ?_
            (degree_lt_of_degree_lt_card hGdeg hTcard hd) ?_ ?_
          · rw [degree_C_mul (inv_ne_zero hα)]
            exact hPlt
          · have hmult : ReedSolomon.affineMultiplier α β = C α := by
              simp [hβ, ReedSolomon.affineMultiplier]
            rw [hmult]
            have h2 : C α * (C α⁻¹ * P + C θ * G₀) = P - G₀ := by
              rw [mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1,
                one_mul, ← mul_assoc, ← C_mul]
              have h3 : C (α * θ) * G₀ = -G₀ := by
                have h4 : C (1 + α * θ) * G₀ = 0 := by rw [h1]; simp
                rw [map_add, C_1, add_mul, one_mul] at h4
                exact eq_neg_of_add_eq_zero_right h4
              rw [h3]
              abel
            rw [h2]
            abel
          · intro i hiT
            refine ⟨?_, hGval i hiT⟩
            have hPev : P.eval (domain i) = α * f i := by
              rw [hword i (hTS hiT), hβ]
              simp only [zero_mul, add_zero]
              linear_combination (g i) * h1
            simp only [eval_mul, eval_C, hPev, ← mul_assoc,
              inv_mul_cancel₀ hα, one_mul]
        · obtain ⟨F₀, hFdeg, hFval⟩ := interp_exists (domain := domain) T f
          refine key F₀ (C (1 + α * θ)⁻¹ * (P - C α * F₀))
            (degree_lt_of_degree_lt_card hFdeg hTcard hd) ?_ ?_ ?_
          · refine (degree_C_mul_le _ _).trans_lt ?_
            refine (degree_sub_le _ _).trans_lt (max_lt hPlt ?_)
            exact (degree_C_mul_le α F₀).trans_lt
              (degree_lt_of_degree_lt_card hFdeg hTcard hd)
          · have hmult : ReedSolomon.affineMultiplier α β = C α := by
              simp [hβ, ReedSolomon.affineMultiplier]
            rw [hmult]
            have haux : C (1 + α * θ) *
                (C (1 + α * θ)⁻¹ * (P - C α * F₀)) = P - C α * F₀ := by
              rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ h1, C_1, one_mul]
            have haux' : (1 + C α * C θ) *
                (C (1 + α * θ)⁻¹ * (P - C α * F₀)) = P - C α * F₀ := by
              convert haux using 2
              simp [map_add, map_mul]
            linear_combination -haux'
          · intro i hiT
            refine ⟨hFval i hiT, ?_⟩
            have hPev := hword i (hTS hiT)
            rw [hβ] at hPev
            simp only [zero_mul, add_zero] at hPev
            apply mul_left_cancel₀ h1
            simp only [eval_mul, eval_C, eval_sub, hFval i hiT, ← mul_assoc,
              mul_inv_cancel₀ h1, one_mul]
            rw [hPev]
            ring
      · have hwordEq : (fun i => α * f i + (1 + α * θ) * g i) =
            ReedSolomon.equalDegreeWord domain f g θ α β := by
          funext i
          simp only [ReedSolomon.equalDegreeWord, hβ, zero_mul, add_zero]
          ring
        rw [hwordEq]
        exact hA
    · exfalso
      obtain ⟨U₀, hU₀deg, hU₀val⟩ :=
        interp_exists (domain := domain) T (fun i => f i + θ * g i)
      set R : F[X] := ∏ i ∈ T, (X - C (domain i)) with hRdef
      have hRmonic : R.Monic := monic_prod_X_sub_C (⇑domain) T
      have hRnat : R.natDegree = d - 1 := by
        rw [hRdef, natDegree_prod_of_monic T (fun i => X - C (domain i))
          (fun i _ => monic_X_sub_C _)]
        simp [hTcard]
      set U : F[X] := U₀ + C (P.coeff d / β) * R with hUdef
      have hUdeg : U.degree < d := by
        refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · exact degree_lt_of_degree_lt_card hU₀deg hTcard hd
        · refine (degree_C_mul_le _ _).trans_lt ?_
          rw [degree_eq_natDegree hRmonic.ne_zero, hRnat]
          exact_mod_cast Nat.sub_lt hd one_pos
      have hUcoeff : U.coeff (d - 1) = P.coeff d / β := by
        rw [hUdef, coeff_add, coeff_C_mul,
          coeff_eq_zero_of_degree_lt (p := U₀) (by
            rw [hTcard] at hU₀deg
            exact hU₀deg), zero_add]
        have h1 : R.coeff (d - 1) = 1 := by
          rw [← hRnat]
          exact hRmonic.coeff_natDegree
        rw [h1, mul_one]
      have hUcoeffd : U.coeff d = 0 :=
        coeff_eq_zero_of_degree_lt hUdeg
      set V : F[X] := P - ReedSolomon.affineMultiplier α β * U with hVdef
      have hVdeg : V.degree < d := by
        have hnat : V.natDegree ≤ d - 1 := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro m hm
          rw [hVdef, coeff_sub]
          by_cases hmd : m = d
          · rw [hmd]
            have hcoeff : (ReedSolomon.affineMultiplier α β * U).coeff d =
                P.coeff d := by
              rw [ReedSolomon.affineMultiplier, add_mul, coeff_add,
                coeff_C_mul, hUcoeffd, mul_zero, zero_add]
              have h2 : (C β * X * U).coeff d = β * U.coeff (d - 1) := by
                rw [mul_assoc, coeff_C_mul]
                congr 1
                rw [show d = (d - 1) + 1 by omega, coeff_X_mul,
                  Nat.add_sub_cancel]
              rw [h2, hUcoeff, mul_div_cancel₀ _ hβ]
            rw [hcoeff, sub_self]
          · have hm' : d < m := by omega
            rw [coeff_eq_zero_of_degree_lt (hPdeg.trans_lt (by exact_mod_cast hm')),
              coeff_eq_zero_of_natDegree_lt ?_, sub_zero]
            refine lt_of_le_of_lt natDegree_mul_le ?_
            have h3 := ReedSolomon.natDegree_affineMultiplier_le α β
            have h4 : U.natDegree ≤ d - 1 := by
              rw [natDegree_le_iff_coeff_eq_zero]
              intro k hk
              exact coeff_eq_zero_of_degree_lt
                (hUdeg.trans_le (by exact_mod_cast (by omega : d ≤ k)))
            omega
        refine (degree_le_of_natDegree_le hnat).trans_lt ?_
        exact_mod_cast Nat.sub_lt hd one_pos
      refine key (U - C θ * V) V ?_ hVdeg ?_ ?_
      · refine (degree_sub_le _ _).trans_lt (max_lt hUdeg ?_)
        exact (degree_C_mul_le θ V).trans_lt hVdeg
      · have h1 : U - C θ * V + C θ * V = U := sub_add_cancel _ _
        rw [h1, hVdef]
        abel
      · intro i hiT
        have hUev : U.eval (domain i) = f i + θ * g i := by
          rw [hUdef, eval_add, hU₀val i hiT, eval_mul, eval_C]
          have hR0 : R.eval (domain i) = 0 := by
            rw [hRdef, eval_prod]
            exact Finset.prod_eq_zero hiT (by simp)
          rw [hR0, mul_zero, add_zero]
        have hVev : V.eval (domain i) = g i := by
          rw [hVdef, eval_sub, eval_mul, hUev, hword i (hTS hiT)]
          simp only [ReedSolomon.affineMultiplier, eval_add, eval_mul,
            eval_C, eval_X]
          ring
        refine ⟨?_, hVev⟩
        simp only [eval_sub, eval_mul, eval_C, hUev, hVev]
        ring
  · rintro ⟨rfl, P, hPdeg, hA⟩
    refine ⟨P, hPdeg.le, ?_, ?_⟩
    · have hwordEq : ReedSolomon.equalDegreeWord domain f g θ α 0 =
          (fun i => α * f i + (1 + α * θ) * g i) := by
        funext i
        simp only [ReedSolomon.equalDegreeWord, zero_mul, add_zero]
        ring
      rw [hwordEq]
      exact hA
    · intro F₀ G₀ hF hG hEq
      have hdeg : (G₀ + ReedSolomon.affineMultiplier α 0 *
          (F₀ + C θ * G₀)).degree < d := by
        have hmult : ReedSolomon.affineMultiplier α 0 = C α := by
          simp [ReedSolomon.affineMultiplier]
        rw [hmult]
        refine (degree_add_le _ _).trans_lt (max_lt hG ?_)
        refine (degree_C_mul_le α _).trans_lt ?_
        refine (degree_add_le _ _).trans_lt (max_lt hF ?_)
        exact (degree_C_mul_le θ G₀).trans_lt hG
      rw [← hEq, hPdeg] at hdeg
      exact False.elim (lt_irrefl _ hdeg)

/- Exact exceptional count in terms of marked slopes. -/
open Classical in
theorem count_eq [Fintype F] (hd : 1 ≤ d) (hdA : d < A)
    (hns : Fintype.card ι < d + s) (f g : ι → F) :
    #(univ.filter fun c : F × F × F =>
        ∃ P, ReedSolomon.IsEqualDegreeExceptional domain f g d A s
          c.1 c.2.1 c.2.2 P) =
      (if Marked domain d A g then Fintype.card F else 0) +
        (Fintype.card F - 1) *
          #(univ.filter fun lam : F =>
            Marked domain d A (fun i => f i + lam * g i)) := by
  classical
  set E := univ.filter fun c : F × F × F =>
    ∃ P, ReedSolomon.IsEqualDegreeExceptional domain f g d A s c.1 c.2.1 c.2.2 P
    with hEdef
  set Lset := univ.filter fun lam : F =>
    Marked domain d A (fun i => f i + lam * g i) with hLdef
  have hchar : ∀ c ∈ E, c.2.2 = 0 ∧
      Marked domain d A (fun i => c.2.1 * f i + (1 + c.2.1 * c.1) * g i) := by
    intro c hc
    simp only [hEdef, mem_filter, mem_univ, true_and] at hc
    exact (exceptional_iff hd hdA hns f g c.1 c.2.1 c.2.2).mp hc
  have hpart : #E = #(E.filter fun c => c.2.1 = 0) +
      #(E.filter fun c => ¬c.2.1 = 0) :=
    (Finset.card_filter_add_card_filter_not (s := E)
      (p := fun c => c.2.1 = 0)).symm
  have hE0 : #(E.filter fun c => c.2.1 = 0) =
      if Marked domain d A g then Fintype.card F else 0 := by
    by_cases hg : Marked domain d A g
    · simp only [hg, ite_true]
      have hset : E.filter (fun c => c.2.1 = 0) =
          univ.image (fun θ : F => (θ, 0, 0)) := by
        ext ⟨θ, α, β⟩
        simp only [mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨hc, hα⟩
          obtain ⟨hβ, -⟩ := hchar (θ, α, β) hc
          exact ⟨θ, rfl, hα.symm, hβ.symm⟩
        · rintro ⟨θ', rfl, rfl, rfl⟩
          refine ⟨?_, rfl⟩
          simp only [hEdef, mem_filter, mem_univ, true_and]
          exact (exceptional_iff hd hdA hns f g θ' 0 0).mpr
            ⟨rfl, by simpa using hg⟩
      rw [hset, Finset.card_image_of_injective]
      · exact Finset.card_univ
      · intro a b hab
        exact congrArg Prod.fst hab
    · simp only [hg, ite_false]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro ⟨θ, α, β⟩ hc hα
      obtain ⟨hβ, hmarked⟩ := hchar (θ, α, β) hc
      change α = 0 at hα
      subst hα
      apply hg
      simpa using hmarked
  set M1 := univ.filter fun p : F × F =>
    p.1 ≠ 0 ∧ Marked domain d A (fun i => p.1 * f i + p.2 * g i) with hM1def
  have hE1 : #(E.filter fun c => ¬c.2.1 = 0) = #M1 := by
    refine Finset.card_bij' (fun c _ => (c.2.1, 1 + c.2.1 * c.1))
      (fun p _ => ((p.2 - 1) / p.1, p.1, 0)) ?_ ?_ ?_ ?_
    · intro ⟨θ, α, β⟩ hc
      simp only [mem_filter] at hc
      obtain ⟨hβ, hmarked⟩ := hchar (θ, α, β) hc.1
      simp only [hM1def, mem_filter, mem_univ, true_and]
      exact ⟨hc.2, hmarked⟩
    · intro ⟨α, ν⟩ hp
      simp only [hM1def, mem_filter, mem_univ, true_and] at hp
      simp only [mem_filter]
      refine ⟨?_, hp.1⟩
      simp only [hEdef, mem_filter, mem_univ, true_and]
      refine (exceptional_iff hd hdA hns f g ((ν - 1) / α) α 0).mpr ⟨rfl, ?_⟩
      have hν : 1 + α * ((ν - 1) / α) = ν := by
        rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.1]
        simp
      rw [hν]
      exact hp.2
    · intro ⟨θ, α, β⟩ hc
      simp only [mem_filter] at hc
      obtain ⟨hβ, -⟩ := hchar (θ, α, β) hc.1
      subst hβ
      have hα : α ≠ 0 := hc.2
      show ((1 + α * θ - 1) / α, α, 0) = (θ, α, 0)
      rw [show (1 + α * θ - 1) / α = θ by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hα]]
    · intro ⟨α, ν⟩ hp
      simp only [hM1def, mem_filter, mem_univ, true_and] at hp
      have hα : α ≠ 0 := hp.1
      show (α, 1 + α * ((ν - 1) / α)) = (α, ν)
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hα]
      simp
  have hM1 : #M1 = (Fintype.card F - 1) * #Lset := by
    have hfiber : ∀ α ∈ univ.filter (fun a : F => a ≠ 0),
        #(M1.filter fun p => p.1 = α) = #Lset := by
      intro α hα
      simp only [mem_filter, mem_univ, true_and] at hα
      refine Finset.card_bij' (fun p _ => p.2 / α)
        (fun lam _ => (α, α * lam)) ?_ ?_ ?_ ?_
      · intro ⟨α', ν⟩ hp
        simp only [mem_filter] at hp
        obtain ⟨hpM, hpα⟩ := hp
        change α' = α at hpα
        rw [hpα] at hpM
        simp only [hM1def, mem_filter, mem_univ, true_and] at hpM
        simp only [hLdef, mem_filter, mem_univ, true_and]
        have hword : (fun i => α * (f i + (ν / α) * g i)) =
            (fun i => α * f i + ν * g i) := by
          funext i
          field_simp
        have hmarked : Marked domain d A
            (fun i => α * (f i + (ν / α) * g i)) := by
          rw [hword]
          exact hpM.2
        exact (marked_smul_iff (domain := domain) (d := d) (A := A) hα
          (fun i => f i + (ν / α) * g i)).mp hmarked
      · intro lam hlam
        simp only [hLdef, mem_filter, mem_univ, true_and] at hlam
        simp only [mem_filter]
        refine ⟨?_, trivial⟩
        simp only [hM1def, mem_filter, mem_univ, true_and]
        refine ⟨hα, ?_⟩
        have hword : (fun i => α * f i + (α * lam) * g i) =
            (fun i => α * (f i + lam * g i)) := by
          funext i
          ring
        rw [hword]
        exact (marked_smul_iff (domain := domain) (d := d) (A := A) hα
          (fun i => f i + lam * g i)).mpr hlam
      · intro ⟨α', ν⟩ hp
        simp only [mem_filter] at hp
        obtain ⟨-, hpα⟩ := hp
        change α' = α at hpα
        show (α, α * (ν / α)) = (α', ν)
        rw [hpα, mul_div_cancel₀ _ hα]
      · intro lam _hlam
        show α * lam / α = lam
        exact mul_div_cancel_left₀ lam hα
    refine (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
      (t := univ.filter fun a : F => a ≠ 0) ?_).trans ?_
    · intro ⟨α, ν⟩ hp
      rw [hM1def] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ α,
        (Finset.mem_filter.mp hp).2.1⟩
    · rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
      congr 1
      have h1 : (univ.filter fun a : F => a = 0) = {0} := by
        ext a
        simp
      have h := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset F)) (p := fun a => a = 0)
      rw [h1, Finset.card_singleton, Finset.card_univ] at h
      have h' : 1 + #(univ.filter fun a : F => a ≠ 0) =
          Fintype.card F := h
      have hqpos : 0 < Fintype.card F := Fintype.card_pos
      omega
  rw [hpart, hE0, hE1, hM1]

/- Marked slopes are at most `q - 1` when `g` is marked-close: this is
exactly the dependency #4948 root `Contribution.result`. -/
open Classical in
theorem marked_line_le [Fintype F] (hd : 1 ≤ d) (hdA : d < A)
    (hAn : A ≤ Fintype.card ι) (hns : Fintype.card ι < d + s)
    (hreg : Fintype.card ι + d < 2 * A) (f g : ι → F)
    (hg : Marked domain d A g) :
    #(univ.filter fun lam : F =>
        Marked domain d A (fun i => f i + lam * g i)) ≤
      Fintype.card F - 1 :=
  Contribution.result domain d A s f g hd hdA hAn hns hreg hg

/- Marked slopes are at most `q` when `g` is not marked-close, by applying
#4948 with a marked slope as the new direction. -/
open Classical in
theorem marked_line_le_of_not [Fintype F] (hd : 1 ≤ d) (hdA : d < A)
    (hAn : A ≤ Fintype.card ι) (hns : Fintype.card ι < d + s)
    (hreg : Fintype.card ι + d < 2 * A) (f g : ι → F)
    (_hg : ¬Marked domain d A g) :
    #(univ.filter fun lam : F =>
        Marked domain d A (fun i => f i + lam * g i)) ≤
      Fintype.card F := by
  classical
  by_cases hex : ∃ lam, Marked domain d A (fun i => f i + lam * g i)
  · obtain ⟨lam0, hlam0⟩ := hex
    have hbound : #(univ.filter fun τ : F =>
          Marked domain d A (fun i => g i + τ * (f i + lam0 * g i))) ≤
        Fintype.card F - 1 :=
      Contribution.result domain d A s g
        (fun i => f i + lam0 * g i) hd hdA hAn hns hreg hlam0
    have hmaps : ∀ lam ∈ univ.filter (fun lam : F =>
          Marked domain d A (fun i => f i + lam * g i)),
        (lam - lam0)⁻¹ ∈ insert 0 (univ.filter fun τ : F =>
          Marked domain d A (fun i => g i + τ * (f i + lam0 * g i))) := by
      intro lam hlam
      simp only [mem_filter, mem_univ, true_and] at hlam
      by_cases hne : lam = lam0
      · subst hne
        simp
      · refine Finset.mem_insert_of_mem ?_
        simp only [mem_filter, mem_univ, true_and]
        have hτ : (lam - lam0)⁻¹ ≠ 0 :=
          inv_ne_zero (sub_ne_zero.mpr hne)
        have hword : (fun i => g i + (lam - lam0)⁻¹ * (f i + lam0 * g i)) =
            (fun i => (lam - lam0)⁻¹ * (f i + lam * g i)) := by
          funext i
          have h1 : (lam - lam0)⁻¹ * (lam - lam0) = 1 :=
            inv_mul_cancel₀ (sub_ne_zero.mpr hne)
          linear_combination -(g i) * h1
        rw [hword]
        exact (marked_smul_iff (domain := domain) (d := d) (A := A) hτ
          (fun i => f i + lam * g i)).mpr hlam
    have hinj := Finset.card_le_card_of_injOn (fun lam : F => (lam - lam0)⁻¹)
      hmaps (fun a _ b _ hab => by
        have h := inv_injective hab
        linear_combination h)
    have hinsert := Finset.card_insert_le (0 : F)
      (univ.filter fun τ : F =>
        Marked domain d A (fun i => g i + τ * (f i + lam0 * g i)))
    have hqpos : 0 < Fintype.card F := Fintype.card_pos
    exact hinj.trans (hinsert.trans (by omega))
  · push Not at hex
    have h0 : #(univ.filter fun lam : F =>
        Marked domain d A (fun i => f i + lam * g i)) = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro lam _hlam
      exact hex lam
    rw [h0]
    exact Nat.zero_le _

theorem marked_pow_iff (hdA : d < A) (hAn : A ≤ Fintype.card ι) (ν : F) :
    Marked domain d A (fun i => ν * (domain i) ^ d) ↔ ν ≠ 0 := by
  classical
  constructor
  · intro hmarked hν
    obtain ⟨P, hPdeg, hA⟩ := hmarked
    subst hν
    simp only [zero_mul] at hA
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0] at hPdeg
      simp at hPdeg
    set S := ReedSolomon.polynomialAgreementSet domain (fun _ => (0 : F)) P
      with hSdef
    have hsub : S.image (⇑domain) ⊆ P.roots.toFinset := by
      intro x hx
      simp only [mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      rw [Multiset.mem_toFinset, mem_roots hPne]
      have h := (ReedSolomon.mem_polynomialAgreementSet domain
        (fun _ => (0 : F)) P i).mp hi
      simpa using h
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ domain.injective] at hcard
    have hroots := (Multiset.toFinset_card_le P.roots).trans (card_roots' P)
    have hnat : P.natDegree = d := natDegree_eq_of_degree_eq_some hPdeg
    omega
  · intro hν
    refine ⟨C ν * X ^ d, by rw [degree_C_mul hν]; simp, ?_⟩
    have hsub : (univ : Finset ι) ⊆
        ReedSolomon.polynomialAgreementSet domain
          (fun i => ν * (domain i) ^ d) (C ν * X ^ d) := by
      intro i _hi
      rw [ReedSolomon.mem_polynomialAgreementSet]
      simp
    exact hAn.trans ((le_of_eq Finset.card_univ.symm).trans
      (Finset.card_le_card hsub))

theorem arith1 {q : ℕ} (hq : 2 ≤ q) :
    q + (q - 1) * (q - 1) = q ^ 2 - q + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have h1 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
  have h2 : (k + 2 - 1) * (k + 2 - 1) = k * k + 2 * k + 1 := by
    have hk : k + 2 - 1 = k + 1 := by omega
    rw [hk]
    ring
  omega

theorem arith2 {q : ℕ} (hq : 2 ≤ q) :
    (q - 1) * q ≤ q ^ 2 - q + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 2 := ⟨q - 2, by omega⟩
  have h1 : (k + 2) ^ 2 = k * k + 4 * k + 4 := by ring
  have h2 : (k + 2 - 1) * (k + 2) = k * k + 3 * k + 2 := by
    have hk : k + 2 - 1 = k + 1 := by omega
    rw [hk]
    ring
  omega

/-- Strip PR-B root: exact value `(q^2-q+1)/q^3` in the upper half
`n+d<2A` of #3361's open strip cell. Dependency: #4948
(`Contribution.result`) only. -/
theorem result [Fintype F] (hd : 1 ≤ d) (hdA : d < A)
    (hAn : A ≤ Fintype.card ι) (hns : Fintype.card ι < d + s)
    (hreg : Fintype.card ι + d < 2 * A) :
    ReedSolomon.equalDegreeMcaError domain d A s =
      ENNReal.ofReal (((Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) + 1) /
        (Fintype.card F : ℝ) ^ 3) := by
  classical
  have hq : 2 ≤ Fintype.card F := by
    have hle : Fintype.card ι ≤ Fintype.card F :=
      Fintype.card_le_of_injective (⇑domain) domain.injective
    omega
  have hcount_le : ∀ f g : ι → F,
      #(univ.filter fun c : F × F × F =>
          ∃ P, ReedSolomon.IsEqualDegreeExceptional domain f g d A s
            c.1 c.2.1 c.2.2 P) ≤
        Fintype.card F ^ 2 - Fintype.card F + 1 := by
    intro f g
    rw [count_eq hd hdA hns f g]
    by_cases hg : Marked domain d A g
    · simp only [hg, ite_true]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (marked_line_le hd hdA hAn hns hreg f g hg)) _).trans
        (le_of_eq (arith1 hq))
    · simp only [hg, ite_false, Nat.zero_add]
      exact (Nat.mul_le_mul_left _
        (marked_line_le_of_not hd hdA hAn hns hreg f g hg)).trans
        (arith2 hq)
  have hcount_attain :
      #(univ.filter fun c : F × F × F =>
          ∃ P, ReedSolomon.IsEqualDegreeExceptional domain (0 : ι → F)
            (fun i => (domain i) ^ d) d A s c.1 c.2.1 c.2.2 P) =
        Fintype.card F ^ 2 - Fintype.card F + 1 := by
    rw [count_eq hd hdA hns (0 : ι → F) (fun i => (domain i) ^ d)]
    have hg : Marked domain d A (fun i => (domain i) ^ d) := by
      have h := (marked_pow_iff (domain := domain) hdA hAn (1 : F)).mpr
        one_ne_zero
      simpa using h
    simp only [hg, ite_true]
    have hL : #(univ.filter fun lam : F =>
          Marked domain d A (fun i => (0 : ι → F) i +
            lam * (domain i) ^ d)) = Fintype.card F - 1 := by
      have hset : (univ.filter fun lam : F =>
            Marked domain d A (fun i => (0 : ι → F) i +
              lam * (domain i) ^ d)) =
          univ.filter (fun lam : F => lam ≠ 0) := by
        ext lam
        simp only [mem_filter, mem_univ, true_and, Pi.zero_apply, zero_add]
        exact marked_pow_iff (domain := domain) hdA hAn lam
      rw [hset]
      have h1 : (univ.filter fun a : F => a = 0) = {0} := by
        ext a
        simp
      have h := Finset.card_filter_add_card_filter_not
        (s := (univ : Finset F)) (p := fun a => a = 0)
      rw [h1, Finset.card_singleton, Finset.card_univ] at h
      have h' : 1 + #(univ.filter fun a : F => a ≠ 0) =
          Fintype.card F := h
      have hqpos : 0 < Fintype.card F := Fintype.card_pos
      omega
    rw [hL]
    exact arith1 hq
  have hcast : ((Fintype.card F ^ 2 - Fintype.card F + 1 : ℕ) : ℝ) =
      (Fintype.card F : ℝ) ^ 2 - (Fintype.card F : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by
      calc Fintype.card F ≤ Fintype.card F ^ 2 :=
            Nat.le_self_pow (by norm_num) _
        _ ≤ Fintype.card F ^ 2 := le_rfl), Nat.cast_pow, Nat.cast_one]
  unfold ReedSolomon.equalDegreeMcaError
  apply le_antisymm
  · refine iSup_le fun ⟨f, g⟩ => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    gcongr
    rw [← hcast]
    exact_mod_cast hcount_le f g
  · have hterm : ENNReal.ofReal (((Fintype.card F : ℝ) ^ 2 -
          (Fintype.card F : ℝ) + 1) / (Fintype.card F : ℝ) ^ 3) =
        ENNReal.ofReal ((#(univ.filter fun c : F × F × F =>
            ∃ P, ReedSolomon.IsEqualDegreeExceptional domain (0 : ι → F)
              (fun i => (domain i) ^ d) d A s c.1 c.2.1 c.2.2 P) : ℝ) /
          (Fintype.card F : ℝ) ^ 3) := by
      rw [hcount_attain, hcast]
    rw [hterm]
    exact le_iSup_of_le ((0 : ι → F), fun i => (domain i) ^ d) le_rfl

end StripPrB
