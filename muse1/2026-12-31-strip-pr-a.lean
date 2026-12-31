import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.EqualDegree
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Roots
/-! Strip PR-A: beta=0 reduction of equal-degree exceptional challenges.
In strip cell 1<=d<A<=n<d+s, exceptional iff beta=0 and g+alpha(f+theta g)
is agreement->=A to a degree-exactly-d polynomial; count = q*I+(q-1)*N1. -/
open Finset Polynomial
namespace StripDichotomy
variable {F ι : Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype ι]
def MarkedClose (domain : ι ↪ F) (d A : ℕ) (w : ι → F) : Prop :=
  ∃ P : F[X], P.degree = d ∧
    A ≤ (ReedSolomon.polynomialAgreementSet domain w P).card
def lineWord (f g : ι → F) (T : F) : ι → F :=
  fun i => f i + T * g i
open Classical in

noncomputable def excCount (domain : ι ↪ F) (d A s : ℕ) (f g : ι → F) : ℕ :=
  #{c : F × F × F | ∃ P,
    ReedSolomon.IsEqualDegreeExceptional domain f g d A s c.1 c.2.1 c.2.2 P}

open Classical in

noncomputable def Ival (domain : ι ↪ F) (d A : ℕ) (g : ι → F) : ℕ :=
  if MarkedClose domain d A g then 1 else 0

open Classical in

noncomputable def N1val (domain : ι ↪ F) (d A : ℕ) (f g : ι → F) : ℕ :=
  (Finset.univ.filter
    (fun lam : F => MarkedClose domain d A (lineWord f g lam))).card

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

theorem reduction_count (domain : ι ↪ F) {d A s : ℕ} (hd : 1 ≤ d)
    (hA : d < A) (hAn : A ≤ Fintype.card ι)
    (hs : Fintype.card ι < d + s) (f g : ι → F) :
    excCount domain d A s f g
      = Fintype.card F * Ival domain d A g
        + (Fintype.card F - 1) * N1val domain d A f g := by
  classical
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


end StripDichotomy
namespace Contribution
open StripDichotomy
open Classical in
theorem result {F ι : Type*} [Field F] [DecidableEq F] [Fintype F] [Fintype ι]
    (domain : ι ↪ F) {d A s : ℕ} (hd : 1 ≤ d) (hA : d < A)
    (hAn : A ≤ Fintype.card ι) (hs : Fintype.card ι < d + s) (f g : ι → F) :
    (∀ θ α β : F, (∃ P, ReedSolomon.IsEqualDegreeExceptional domain f g d A s θ α β P)
      ↔ β = 0 ∧ ∃ P : F[X], P.degree = d ∧ A ≤
        (ReedSolomon.polynomialAgreementSet domain (fun i => g i + α * (f i + θ * g i)) P).card) ∧
    #{c : F × F × F | ∃ P, ReedSolomon.IsEqualDegreeExceptional domain f g d A s c.1 c.2.1 c.2.2 P}
      = Fintype.card F * (if ∃ P : F[X], P.degree = d ∧ A ≤
          (ReedSolomon.polynomialAgreementSet domain g P).card then 1 else 0)
        + (Fintype.card F - 1) * (Finset.univ.filter (fun lam : F =>
          ∃ P : F[X], P.degree = d ∧ A ≤ (ReedSolomon.polynomialAgreementSet domain
            (fun i => f i + lam * g i) P).card)).card := by
  classical
  refine ⟨fun θ α β => exceptional_iff domain hd hA hs, ?_⟩
  exact reduction_count domain hd hA hAn hs f g
end Contribution
