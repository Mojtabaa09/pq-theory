import ArkLib.Data.CodingTheory.ProximityGap.CapacityBounds.Frs
import ArkLib.Data.CodingTheory.ProximityGap.CurveDecoding
import Mathlib.Tactic

open Finset Polynomial

namespace UmExact

variable {ι F A : Type} [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F]
  [AddCommGroup A] [Module F A]

/-- Witness predicate for the affine line at agreement set `T`. -/
def Wit (MC : ModuleCode ι F A) (U : Fin 2 → ι → A) (T : Finset ι) (z : F) : Prop :=
  LinearCode.projectedWord (fun i => U 0 i + z • U 1 i) T ∈
      LinearCode.projectedCodeSubmod MC T ∧
    ∃ j : Fin 2, LinearCode.projectedWord (U j) T ∉ LinearCode.projectedCodeSubmod MC T

lemma isMCA_iff_exists_wit (MC : ModuleCode ι F A) (U : Fin 2 → ι → A) (z : F)
    (hn : 2 ≤ Fintype.card ι) :
    CoreDefinitions.IsMCA (CoreDefinitions.univariatePowersGenerator F 1) MC z U
        (1 / (Fintype.card ι : ℝ)) ↔
      ∃ T : Finset ι, (T.card : ℝ) ≥ (Fintype.card ι : ℝ) - 1 ∧ Wit MC U T z := by
  constructor
  · rintro ⟨T, hT, hv, j, hj⟩
    refine ⟨T, ?_, ?_, j, hj⟩
    · have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
      have : (Fintype.card ι : ℝ) * (1 - 1 / (Fintype.card ι : ℝ)) =
          (Fintype.card ι : ℝ) - 1 := by field_simp
      rw [this] at hT
      exact hT
    · convert hv using 2
      funext i
      simp [Fin.sum_univ_two, CoreDefinitions.univariatePowersGenerator]
  · rintro ⟨T, hT, hv, j, hj⟩
    refine ⟨T, ?_, ?_, j, hj⟩
    · have hnR : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
      have heq : (Fintype.card ι : ℝ) * (1 - 1 / (Fintype.card ι : ℝ)) =
          (Fintype.card ι : ℝ) - 1 := by field_simp
      rw [heq]
      exact hT
    · convert hv using 2
      funext i
      simp [Fin.sum_univ_two, CoreDefinitions.univariatePowersGenerator]

/-- If `z` has witness `T` and the combination at `z'` also lies in the
projected code, then `z' = z`: otherwise both `U 0, U 1` would project into
the code. -/
lemma eq_of_wit_of_mem (MC : ModuleCode ι F A) (U : Fin 2 → ι → A) (T : Finset ι)
    {z z' : F} (hw : Wit MC U T z)
    (hmem : LinearCode.projectedWord (fun i => U 0 i + z' • U 1 i) T ∈
      LinearCode.projectedCodeSubmod MC T) : z' = z := by
  by_contra hne
  obtain ⟨hv, j, hj⟩ := hw
  have hsub : LinearCode.projectedWord (fun i => (z' - z) • U 1 i) T ∈
      LinearCode.projectedCodeSubmod MC T := by
    have heq : LinearCode.projectedWord (fun i => (z' - z) • U 1 i) T =
        LinearCode.projectedWord (fun i => U 0 i + z' • U 1 i) T -
          LinearCode.projectedWord (fun i => U 0 i + z • U 1 i) T := by
      funext i
      simp [LinearCode.projectedWord, sub_smul]
    rw [heq]
    exact Submodule.sub_mem _ hmem hv
  have hU1 : LinearCode.projectedWord (U 1) T ∈ LinearCode.projectedCodeSubmod MC T := by
    have heq : LinearCode.projectedWord (U 1) T =
        (z' - z)⁻¹ • LinearCode.projectedWord (fun i => (z' - z) • U 1 i) T := by
      funext i
      simp [LinearCode.projectedWord, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
    rw [heq]
    exact Submodule.smul_mem _ _ hsub
  have hU0 : LinearCode.projectedWord (U 0) T ∈ LinearCode.projectedCodeSubmod MC T := by
    have heq : LinearCode.projectedWord (U 0) T =
        LinearCode.projectedWord (fun i => U 0 i + z • U 1 i) T -
          z • LinearCode.projectedWord (U 1) T := by
      funext i
      simp [LinearCode.projectedWord]
    rw [heq]
    exact Submodule.sub_mem _ hv (Submodule.smul_mem _ _ hU1)
  apply hj
  fin_cases j
  · exact hU0
  · exact hU1

lemma classify (T : Finset ι) (hT : (T.card : ℝ) ≥ (Fintype.card ι : ℝ) - 1) :
    T = Finset.univ ∨ ∃ m : ι, T = Finset.univ \ {m} := by
  have hle : T.card ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ T)
  have hge : Fintype.card ι - 1 ≤ T.card := by
    by_contra h
    push_neg at h
    have : (T.card : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
      have h' : T.card + 2 ≤ Fintype.card ι := by omega
      have := (Nat.cast_le (α := ℝ)).mpr h'
      push_cast at this
      linarith
    linarith
  by_cases hcard : T.card = Fintype.card ι
  · left
    apply Finset.eq_univ_of_card
    exact hcard
  · right
    have hcard' : T.card = Fintype.card ι - 1 := by omega
    have hcompl : (Finset.univ \ T).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hcard']
      omega
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcompl
    have hmT : m ∉ T := by
      have hmem : m ∈ Finset.univ \ T := by rw [hm]; exact Finset.mem_singleton_self m
      exact (Finset.mem_sdiff.mp hmem).2
    refine ⟨m, ?_⟩
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hi hEq
      subst hEq
      exact hmT hi
    · intro hi
      by_contra hni
      have : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩
      rw [hm] at this
      exact hi (Finset.mem_singleton.mp this)

open Classical in
/-- At most `n` bad seeds for any module code at radius `1/n`. -/
lemma card_bad_le (MC : ModuleCode ι F A) (U : Fin 2 → ι → A)
    (hn : 2 ≤ Fintype.card ι) :
    (Finset.univ.filter fun z : F =>
      CoreDefinitions.IsMCA (CoreDefinitions.univariatePowersGenerator F 1) MC z U
        (1 / (Fintype.card ι : ℝ))).card ≤ Fintype.card ι := by
  classical
  by_cases huniv : ∃ z₀ : F, Wit MC U Finset.univ z₀
  · obtain ⟨z₀, hz₀⟩ := huniv
    have hsub : Finset.univ.filter (fun z : F =>
        CoreDefinitions.IsMCA (CoreDefinitions.univariatePowersGenerator F 1) MC z U
          (1 / (Fintype.card ι : ℝ))) ⊆ {z₀} := by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨T, hT, hw⟩ := (isMCA_iff_exists_wit MC U z hn).mp hz.2
      rw [Finset.mem_singleton]
      -- restriction of the univ witness to `T`
      obtain ⟨c, hc, hceq⟩ :=
        (LinearCode.mem_projectedCodeSubmod_iff MC Finset.univ _).mp hz₀.1
      have hmemT : LinearCode.projectedWord (fun i => U 0 i + z₀ • U 1 i) T ∈
          LinearCode.projectedCodeSubmod MC T := by
        refine (LinearCode.mem_projectedCodeSubmod_iff MC T _).mpr ⟨c, hc, ?_⟩
        funext i
        have h := congrFun hceq ⟨i.val, Finset.mem_univ i.val⟩
        simpa [LinearCode.projectedWord] using h
      exact (eq_of_wit_of_mem MC U T hw hmemT).symm
    calc _ ≤ ({z₀} : Finset F).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton z₀
      _ ≤ Fintype.card ι := by omega
  · push_neg at huniv
    have hex : ∀ z : F, CoreDefinitions.IsMCA
        (CoreDefinitions.univariatePowersGenerator F 1) MC z U
          (1 / (Fintype.card ι : ℝ)) →
        ∃ m : ι, Wit MC U (Finset.univ \ {m}) z := by
      intro z hz
      obtain ⟨T, hT, hw⟩ := (isMCA_iff_exists_wit MC U z hn).mp hz
      rcases classify T hT with rfl | ⟨m, rfl⟩
      · exact absurd hw (huniv z)
      · exact ⟨m, hw⟩
    haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    choose! mOf hmOf using fun z hz => hex z hz
    apply Finset.card_le_card_of_injOn mOf
    · intro z _
      exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ hEq
      have hw₁ := hmOf z₁ (by simpa using hz₁)
      have hw₂ := hmOf z₂ (by simpa using hz₂)
      rw [← hEq] at hw₂
      exact (eq_of_wit_of_mem MC U _ hw₁ hw₂.1).symm

section Attainment

variable {s k : ℕ} (domain : ι ↪ F)

/-- Jet word of a polynomial. -/
noncomputable def jet (s : ℕ) (p : F[X]) : ι → Fin s → F :=
  fun i j => (derivative^[j.val] p).eval (domain i)

lemma mem_proj_umCode_iff (T : Finset ι) (w : ι → Fin s → F) :
    LinearCode.projectedWord w T ∈
        LinearCode.projectedCodeSubmod (ReedSolomon.Multiplicity.umCode domain k s) T ↔
      ∃ p : F[X], p.degree < (k : WithBot ℕ) ∧ ∀ i ∈ T, w i = jet domain s p i := by
  constructor
  · intro h
    obtain ⟨c, hc, hceq⟩ := (LinearCode.mem_projectedCodeSubmod_iff _ T _).mp h
    obtain ⟨p, hp, rfl⟩ := hc
    refine ⟨p, Polynomial.mem_degreeLT.mp hp, fun i hi => ?_⟩
    have h := congrFun hceq ⟨i, hi⟩
    exact h
  · rintro ⟨p, hp, hw⟩
    refine (LinearCode.mem_projectedCodeSubmod_iff _ T _).mpr
      ⟨ReedSolomon.Multiplicity.umEvalOnPoints domain s p,
        ⟨p, Polynomial.mem_degreeLT.mpr hp, rfl⟩, ?_⟩
    funext i
    have h := hw i.val i.property
    exact h

lemma iterate_derivative_sub (j : ℕ) (p q : F[X]) :
    derivative^[j] (p - q) = derivative^[j] p - derivative^[j] q := by
  induction j with
  | zero => simp
  | succ j ih => simp [Function.iterate_succ', ih, derivative_sub]

lemma iterate_derivative_add (j : ℕ) (p q : F[X]) :
    derivative^[j] (p + q) = derivative^[j] p + derivative^[j] q := by
  induction j with
  | zero => simp
  | succ j ih => simp [Function.iterate_succ', ih, derivative_add]

lemma jet_sub (p q : F[X]) (i : ι) : jet domain s (p - q) i = jet domain s p i - jet domain s q i := by
  funext j
  simp [jet, iterate_derivative_sub]

lemma jet_add (p q : F[X]) (i : ι) : jet domain s (p + q) i = jet domain s p i + jet domain s q i := by
  funext j
  simp [jet, iterate_derivative_add]

lemma jet_smul (c : F) (p : F[X]) (i : ι) :
    jet domain s (C c * p) i = c • jet domain s p i := by
  funext j
  simp [jet, iterate_derivative_C_mul]

/-- Jets of order `< s` vanish at a root of multiplicity `≥ s`. -/
lemma jet_eq_zero_of_pow_dvd {P : F[X]} {a : F} (h : (X - C a) ^ s ∣ P)
    {j : ℕ} (hj : j < s) : (derivative^[j] P).eval a = 0 := by
  have hX : X ^ s ∣ taylor a P := (X_sub_C_pow_dvd_iff).mp h
  have hcoeff : (taylor a P).coeff j = 0 := (X_pow_dvd_iff).mp hX j hj
  rw [taylor_coeff] at hcoeff
  have hscale := congrFun (factorial_smul_hasseDeriv (R := F) j) P
  rw [← hscale]
  simp [hcoeff]

/-- Converse under `s ≤ char` (or char zero): vanishing jets give multiplicity. -/
lemma pow_dvd_of_jet_eq_zero (hchar : ringChar F = 0 ∨ s ≤ ringChar F)
    {P : F[X]} {a : F} (hzero : ∀ j : ℕ, j < s → (derivative^[j] P).eval a = 0) :
    (X - C a) ^ s ∣ P := by
  rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
  intro d hd
  change (taylor a P).coeff d = 0
  rw [taylor_coeff]
  have hfac : IsUnit (d.factorial : F) := by
    rcases hchar with h0 | hle
    · haveI : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp h0
      exact IsUnit.natCast_factorial_of_algebra F d
    · haveI : NeZero (ringChar F) := ⟨Nat.ne_zero_of_lt (lt_of_le_of_lt (Nat.zero_le d)
        (hd.trans_le hle))⟩
      haveI : Fact (Nat.Prime (ringChar F)) := CharP.char_is_prime_of_pos F _
      exact (IsUnit.natCast_factorial_iff_of_charP (ringChar F)).2 (hd.trans_le hle)
  have hder := hzero d hd
  have hscale := congrFun (factorial_smul_hasseDeriv (R := F) d) P
  rw [← hscale] at hder
  simp only [LinearMap.smul_apply, eval_smul] at hder
  rw [nsmul_eq_mul] at hder
  exact (mul_eq_zero.mp hder).resolve_left hfac.ne_zero

end Attainment

section Witness

variable (domain : ι ↪ F) {s k : ℕ}

/-- The multiplicity vanishing polynomial on all points except `m`. -/
noncomputable def Lpoly (s : ℕ) (m : ι) : F[X] :=
  ∏ i ∈ Finset.univ \ {m}, (X - C (domain i)) ^ s

lemma Lpoly_monic (s : ℕ) (m : ι) : (Lpoly domain s m).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro i _
  exact (Polynomial.monic_X_sub_C _).pow s

lemma Lpoly_natDegree (s : ℕ) (m : ι) :
    (Lpoly domain s m).natDegree = s * (Fintype.card ι - 1) := by
  rw [Lpoly, Polynomial.natDegree_prod _ _ (fun i _ =>
    ((Polynomial.monic_X_sub_C _).pow s).ne_zero)]
  rw [Finset.sum_congr rfl (g := fun _ => s) (fun i _ => by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])]
  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Finset.card_singleton, smul_eq_mul, mul_comm]

lemma Lpoly_nextCoeff (s : ℕ) (m : ι) :
    (Lpoly domain s m).nextCoeff =
      -(s : F) * ∑ i ∈ Finset.univ \ {m}, domain i := by
  have heq : Lpoly domain s m =
      ∏ p ∈ (Finset.univ \ {m}) ×ˢ (Finset.univ : Finset (Fin s)), (X - C (domain p.1)) := by
    rw [Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [heq, Polynomial.prod_X_sub_C_nextCoeff]
  rw [Finset.sum_product]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]

lemma jet_X_pow_not_mem (hchar : ringChar F = 0 ∨ s ≤ ringChar F)
    (hk : k + 1 = s * (Fintype.card ι - 1)) (m : ι) :
    LinearCode.projectedWord (jet domain s (X ^ k)) (Finset.univ \ {m}) ∉
      LinearCode.projectedCodeSubmod (ReedSolomon.Multiplicity.umCode domain k s)
        (Finset.univ \ {m}) := by
  intro hmem
  obtain ⟨p, hpdeg, hp⟩ := (mem_proj_umCode_iff domain (Finset.univ \ {m}) _).mp hmem
  set P : F[X] := X ^ k - p with hP
  have hcoeffk : P.coeff k = 1 := by
    have hpcoeff : p.coeff k = 0 := by
      by_contra hne
      have hle := Polynomial.le_degree_of_ne_zero hne
      exact absurd (hle.trans_lt hpdeg) (lt_irrefl _)
    simp [hP, hpcoeff]
  have hPne : P ≠ 0 := fun h => by simp [h] at hcoeffk
  have hnatdeg : P.natDegree ≤ k := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · by_cases hp0 : p = 0
      · simp [hp0]
      · have : p.natDegree < k :=
          (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hpdeg
        omega
  have hpow : ∀ i ∈ Finset.univ \ {m}, (X - C (domain i)) ^ s ∣ P := by
    intro i hi
    apply pow_dvd_of_jet_eq_zero hchar
    intro j hj
    have hjet : jet domain s P i = 0 := by
      rw [jet_sub, ← hp i hi, sub_self]
    have h := congrFun hjet ⟨j, hj⟩
    simpa [jet] using h
  have hmult : ∀ i ∈ Finset.univ \ {m}, s ≤ P.rootMultiplicity (domain i) :=
    fun i hi => (Polynomial.le_rootMultiplicity_iff hPne).mpr (hpow i hi)
  have hsumlow : s * (Fintype.card ι - 1) ≤
      ∑ a ∈ (Finset.univ \ {m}).map domain, P.rootMultiplicity a := by
    simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
    calc s * (Fintype.card ι - 1)
        = ∑ _i ∈ Finset.univ \ {m}, s := by
          rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Finset.card_singleton, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ Finset.univ \ {m}, P.rootMultiplicity (domain i) :=
          Finset.sum_le_sum hmult
  have hsumhigh := Polynomial.sum_rootMultiplicity_le_natDegree
    (W := P) ((Finset.univ \ {m}).map domain)
  omega

end Witness

section AttainWit

variable (domain : ι ↪ F) {s k : ℕ}

lemma coeff_witness (t : ℕ) (z : F) (m : ι) (e : ℕ) :
    (X ^ (k + t) + C z * X ^ k - Lpoly domain s m * X ^ (t - 1)).coeff e =
      (if e = k + t then 1 else 0) + (if e = k then z else 0) -
        (if t - 1 ≤ e then (Lpoly domain s m).coeff (e - (t - 1)) else 0) := by
  rw [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_mul_X_pow']

lemma wit_attain (hchar : ringChar F = 0 ∨ s ≤ ringChar F)
    (hk : k + 1 = s * (Fintype.card ι - 1)) (t : ℕ) (z : F) (m : ι)
    (hdeg : (X ^ (k + t) + C z * X ^ k - Lpoly domain s m * X ^ (t - 1)).degree <
      (k : WithBot ℕ)) :
    Wit (ReedSolomon.Multiplicity.umCode domain k s)
      ![jet domain s (X ^ (k + t)), jet domain s (X ^ k)] (Finset.univ \ {m}) z := by
  constructor
  · rw [mem_proj_umCode_iff]
    refine ⟨X ^ (k + t) + C z * X ^ k - Lpoly domain s m * X ^ (t - 1), hdeg, ?_⟩
    intro i hi
    have hzero : jet domain s (Lpoly domain s m * X ^ (t - 1)) i = 0 := by
      funext j
      have hdvd : (X - C (domain i)) ^ s ∣ Lpoly domain s m * X ^ (t - 1) :=
        Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ hi) _
      simpa [jet] using jet_eq_zero_of_pow_dvd hdvd j.isLt
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [jet_sub, jet_add, jet_smul, hzero, sub_zero]
  · exact ⟨1, by simpa using jet_X_pow_not_mem domain hchar hk m⟩

lemma degree_witness_case_one (hk : k + 1 = s * (Fintype.card ι - 1)) (m : ι) :
    (X ^ (k + 1) + C (-(s : F) * ∑ i ∈ Finset.univ \ {m}, domain i) * X ^ k -
      Lpoly domain s m * X ^ (1 - 1)).degree < (k : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro e he
  rw [coeff_witness]
  have hLdeg : (Lpoly domain s m).natDegree = k + 1 := by
    rw [Lpoly_natDegree, ← hk]
  have hcoeffk : (Lpoly domain s m).coeff k =
      -(s : F) * ∑ i ∈ Finset.univ \ {m}, domain i := by
    have h := Lpoly_nextCoeff domain s m
    rw [Polynomial.nextCoeff_of_natDegree_pos (by omega : 0 < (Lpoly domain s m).natDegree),
      hLdeg] at h
    simpa using h
  have hcoeffk1 : (Lpoly domain s m).coeff (k + 1) = 1 := by
    rw [← hLdeg]
    exact (Lpoly_monic domain s m).coeff_natDegree
  by_cases h1 : e = k
  · subst h1
    simp [hcoeffk]
  · by_cases h2 : e = k + 1
    · subst h2
      simp [hcoeffk1]
    · have hgt : k + 1 < e := by omega
      have : (Lpoly domain s m).coeff e = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h1, h2, this, show ¬ e = k + 1 from h2]

lemma Lpoly_eq_expand (hs : 1 ≤ s) (hchar : ringChar F = s) (m : ι) :
    Lpoly domain s m =
      Polynomial.expand F s (∏ i ∈ Finset.univ \ {m}, (X - C ((domain i) ^ s))) := by
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  haveI : CharP F s := by rw [← hchar]; exact ringChar.charP F
  haveI : NeZero s := ⟨by omega⟩
  haveI : Fact (Nat.Prime s) := CharP.char_is_prime_of_pos F s
  have hfactor : (X - C (domain i)) ^ s = X ^ s - C ((domain i) ^ s) := by
    have h := add_pow_char (R := F[X]) (p := s) X (-C (domain i))
    rw [show X - C (domain i) = X + (-C (domain i)) by ring, h]
    congr 1
    rw [show (-C (domain i)) = C (-(domain i)) by simp, ← C_pow, neg_pow,
      neg_one_pow_char]
    simp [sub_eq_add_neg]
  rw [hfactor]
  simp [map_sub, Polynomial.expand_X, Polynomial.expand_C, C_pow]

lemma degree_witness_case_char (hs : 1 ≤ s) (hn : 2 ≤ Fintype.card ι)
    (hk : k + 1 = s * (Fintype.card ι - 1)) (hchar : ringChar F = s) (m : ι) :
    (X ^ (k + s) + C (-∑ i ∈ Finset.univ \ {m}, domain i ^ s) * X ^ k -
      Lpoly domain s m * X ^ (s - 1)).degree < (k : WithBot ℕ) := by
  set Q : F[X] := ∏ i ∈ Finset.univ \ {m}, (X - C ((domain i) ^ s)) with hQ
  have hQmonic : Q.Monic := Polynomial.monic_prod_of_monic _ _
    (fun i _ => Polynomial.monic_X_sub_C _)
  have hQdeg : Q.natDegree = Fintype.card ι - 1 := by
    rw [hQ, Polynomial.natDegree_prod _ _ (fun i _ =>
      (Polynomial.monic_X_sub_C _).ne_zero)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_singleton]
  have hQnext : Q.coeff (Fintype.card ι - 2) =
      -∑ i ∈ Finset.univ \ {m}, domain i ^ s := by
    have h := Polynomial.prod_X_sub_C_nextCoeff (s := Finset.univ \ {m})
      (fun i => domain i ^ s)
    rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [hQdeg]; omega), hQdeg] at h
    have : Fintype.card ι - 1 - 1 = Fintype.card ι - 2 := by omega
    rw [this] at h
    exact h
  have hQtop : Q.coeff (Fintype.card ι - 1) = 1 := by
    rw [← hQdeg]
    exact hQmonic.coeff_natDegree
  have hLcoeff : ∀ e : ℕ, (Lpoly domain s m).coeff e =
      if s ∣ e then Q.coeff (e / s) else 0 := by
    intro e
    rw [Lpoly_eq_expand domain hs hchar m, Polynomial.coeff_expand (by omega)]
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro e he
  rw [coeff_witness]
  have hsplit : s * (Fintype.card ι - 1) = s * (Fintype.card ι - 2) + s := by
    have : Fintype.card ι - 1 = (Fintype.card ι - 2) + 1 := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  by_cases h1 : e = k
  · subst h1
    have hidx : e - (s - 1) = s * (Fintype.card ι - 2) := by omega
    rw [if_neg (by omega), if_pos rfl, if_pos (by omega), hLcoeff, hidx,
      if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (by omega : 0 < s), hQnext]
    simp
  · by_cases h2 : e = k + s
    · subst h2
      have hidx : k + s - (s - 1) = s * (Fintype.card ι - 1) := by omega
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega), hLcoeff, hidx,
        if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (by omega : 0 < s), hQtop]
      norm_num
    · have hLzero : (Lpoly domain s m).coeff (e - (s - 1)) = 0 := by
        rw [hLcoeff]
        by_cases hdvd : s ∣ e - (s - 1)
        · rw [if_pos hdvd]
          obtain ⟨q, hq⟩ := hdvd
          rw [hq, Nat.mul_div_cancel_left _ (by omega : 0 < s)]
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [hQdeg]
          by_contra hle
          push_neg at hle
          have hqge : Fintype.card ι - 2 ≤ q := by
            apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < s)
            omega
          have hqcases : q = Fintype.card ι - 2 ∨ q = Fintype.card ι - 1 := by omega
          rcases hqcases with rfl | rfl <;> omega
        · rw [if_neg hdvd]
      simp [h1, h2, hLzero, show s - 1 ≤ e by omega]

end AttainWit

/-- Attainment: some family has `n` distinct bad seeds. -/
lemma exists_attain (domain : ι ↪ F) {s k : ℕ} (hs : 1 ≤ s)
    (hn : 2 ≤ Fintype.card ι) (hchar : ringChar F = 0 ∨ s ≤ ringChar F)
    (hk : k + 1 = s * (Fintype.card ι - 1)) :
    ∃ (U : Fin 2 → ι → Fin s → F) (zOf : ι → F), Function.Injective zOf ∧
      ∀ m : ι, CoreDefinitions.IsMCA (CoreDefinitions.univariatePowersGenerator F 1)
        (ReedSolomon.Multiplicity.umCode domain k s) (zOf m) U
        (1 / (Fintype.card ι : ℝ)) := by
  have hcardT : ∀ m : ι, ((Finset.univ \ {m}).card : ℝ) ≥ (Fintype.card ι : ℝ) - 1 := by
    intro m
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_singleton]
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι)]
    simp
  by_cases hs0 : (s : F) ≠ 0
  · refine ⟨![jet domain s (X ^ (k + 1)), jet domain s (X ^ k)],
      fun m => -(s : F) * ∑ i ∈ Finset.univ \ {m}, domain i, ?_, ?_⟩
    · intro a b hab
      have hsum : ∀ m : ι, ∑ i ∈ Finset.univ \ {m}, domain i =
          (∑ i, domain i) - domain m := by
        intro m
        rw [eq_sub_iff_add_eq]
        simpa using Finset.sum_sdiff (Finset.subset_univ {m}) (f := domain)
      dsimp only at hab
      rw [hsum a, hsum b] at hab
      have : domain a = domain b := by
        have h := mul_left_cancel₀ (neg_ne_zero.mpr hs0) hab
        linear_combination -h
      exact domain.injective this
    · intro m
      rw [isMCA_iff_exists_wit _ _ _ hn]
      exact ⟨Finset.univ \ {m}, hcardT m,
        wit_attain domain hchar hk 1 _ m (degree_witness_case_one domain hk m)⟩
  · push_neg at hs0
    have hchar_eq : ringChar F = s := by
      rcases hchar with h0 | hle
      · haveI : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp h0
        exact absurd (Nat.cast_eq_zero.mp hs0) (by omega)
      · have hdvd : ringChar F ∣ s := by
          haveI : CharP F (ringChar F) := ringChar.charP F
          exact (CharP.cast_eq_zero_iff F (ringChar F) s).mp hs0
        exact le_antisymm (Nat.le_of_dvd (by omega) hdvd) hle
    refine ⟨![jet domain s (X ^ (k + s)), jet domain s (X ^ k)],
      fun m => -∑ i ∈ Finset.univ \ {m}, (domain i) ^ s, ?_, ?_⟩
    · intro a b hab
      have hsum : ∀ m : ι, ∑ i ∈ Finset.univ \ {m}, (domain i) ^ s =
          (∑ i, (domain i) ^ s) - (domain m) ^ s := by
        intro m
        rw [eq_sub_iff_add_eq]
        simpa using Finset.sum_sdiff (Finset.subset_univ {m}) (f := domain)
      dsimp only at hab
      rw [hsum a, hsum b] at hab
      have hpow : (domain a) ^ s = (domain b) ^ s := by linear_combination hab
      haveI : CharP F s := by rw [← hchar_eq]; exact ringChar.charP F
      haveI : Fact (Nat.Prime s) := by
        haveI : NeZero s := ⟨by omega⟩
        exact CharP.char_is_prime_of_pos F s
      have hsub : (domain a - domain b) ^ s = 0 := by
        rw [sub_pow_char, hpow, sub_self]
      have : domain a - domain b = 0 := pow_eq_zero_iff (by omega : s ≠ 0) |>.mp hsub
      exact domain.injective (sub_eq_zero.mp this)
    · intro m
      rw [isMCA_iff_exists_wit _ _ _ hn]
      exact ⟨Finset.univ \ {m}, hcardT m,
        wit_attain domain hchar hk s _ m
          (degree_witness_case_char domain hs hn hk hchar_eq m)⟩

open scoped ProbabilityTheory in
/-- Exact MCA error of the univariate multiplicity code at the Singleton
boundary `k = s (n - 1) - 1`, radius `1 / n`: exactly `n / q`. -/
theorem result (F ι : Type) [Field F] [Fintype F] [DecidableEq F] [SampleableType F]
    [Fintype ι] [DecidableEq ι] (domain : ι ↪ F) (s : ℕ)
    (hn : 2 ≤ Fintype.card ι) (hs : 1 ≤ s)
    (hchar : ringChar F = 0 ∨ s ≤ ringChar F) :
    CoreDefinitions.mcaError (CoreDefinitions.univariatePowersGenerator F 1)
        (ReedSolomon.Multiplicity.umCode domain (s * (Fintype.card ι - 1) - 1) s)
        (1 / (Fintype.card ι : ℝ)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  set k := s * (Fintype.card ι - 1) - 1 with hkdef
  have hk : k + 1 = s * (Fintype.card ι - 1) := by
    rw [hkdef]
    have : 1 ≤ s * (Fintype.card ι - 1) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    omega
  apply le_antisymm
  · apply CoreDefinitions.mcaError_le_ofReal_of_forall_card_le
    intro U
    exact_mod_cast card_bad_le _ U hn
  · obtain ⟨U, zOf, hinj, hbad⟩ := exists_attain domain hs hn hchar hk
    have hprob : ENNReal.ofReal ((Fintype.card ι : ℝ) / (Fintype.card F : ℝ)) ≤
        Pr{let x ← $ᵗ F}[CoreDefinitions.IsMCA
          (CoreDefinitions.univariatePowersGenerator F 1)
          (ReedSolomon.Multiplicity.umCode domain k s) x U
          (1 / (Fintype.card ι : ℝ))] := by
      rw [SampleableType.prEvent_uniformSample_eq_ofReal]
      apply ENNReal.ofReal_le_ofReal
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hsub : Finset.univ.image zOf ⊆ Finset.univ.filter
          (fun x => CoreDefinitions.IsMCA
            (CoreDefinitions.univariatePowersGenerator F 1)
            (ReedSolomon.Multiplicity.umCode domain k s) x U
            (1 / (Fintype.card ι : ℝ))) := by
        intro x hx
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad m⟩
      have hcard : Fintype.card ι ≤ (Finset.univ.filter
          (fun x => CoreDefinitions.IsMCA
            (CoreDefinitions.univariatePowersGenerator F 1)
            (ReedSolomon.Multiplicity.umCode domain k s) x U
            (1 / (Fintype.card ι : ℝ)))).card := by
        calc Fintype.card ι = (Finset.univ.image zOf).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
          _ ≤ _ := Finset.card_le_card hsub
      exact_mod_cast hcard
    unfold CoreDefinitions.mcaError
    exact hprob.trans (le_iSup (fun U : Fin 2 → ι → Fin s → F =>
      Pr{let x ← $ᵗ F}[CoreDefinitions.IsMCA
        (CoreDefinitions.univariatePowersGenerator F 1)
        (ReedSolomon.Multiplicity.umCode domain k s) x U
        (1 / (Fintype.card ι : ℝ))]) U)

end UmExact
