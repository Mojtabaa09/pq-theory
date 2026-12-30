import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Basic
import Mathlib.Tactic

open Finset Polynomial

namespace AffineExact

variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]

omit [Fintype F] [DecidableEq ι] in
/-- Two polynomials of degree below the domain size agreeing on the whole
domain are equal. -/
lemma eq_of_eval_eq (domain : ι ↪ F) {P Q : F[X]}
    (hP : P.degree < Fintype.card ι) (hQ : Q.degree < Fintype.card ι)
    (h : ∀ i, P.eval (domain i) = Q.eval (domain i)) : P = Q := by
  by_contra hne
  have hsub : (P - Q).degree < Fintype.card ι :=
    (degree_sub_le P Q).trans_lt (max_lt hP hQ)
  have hroots : (Finset.univ.image domain).val ⊆ (P - Q).roots := by
    intro x hx
    obtain ⟨i, rfl⟩ := by simpa using hx
    rw [mem_roots (sub_ne_zero.mpr hne)]
    show (P - Q).eval (domain i) = 0
    rw [eval_sub, h i, sub_self]
  have hcard : Fintype.card ι ≤ (P - Q).natDegree := by
    have h1 := Polynomial.card_le_degree_of_subset_roots hroots
    rw [Finset.card_image_of_injective _ domain.injective, Finset.card_univ] at h1
    exact_mod_cast h1
  have hlt : (P - Q).natDegree < Fintype.card ι := by
    by_cases hz : P - Q = 0
    · exact absurd hz (sub_ne_zero.mpr hne)
    · exact (natDegree_lt_iff_degree_lt hz).mpr hsub
  omega

omit [Fintype F] [DecidableEq F] in
/-- Vanishing coefficients above `d` bound the degree by `d`. -/
lemma degree_le_of_coeff_eq_zero {P : F[X]} {d : ℕ}
    (h : ∀ m, d < m → P.coeff m = 0) : P.degree ≤ d := by
  apply degree_le_of_natDegree_le
  rw [natDegree_le_iff_coeff_eq_zero]
  exact h

omit [Fintype F] [DecidableEq F] in
/-- Vanishing coefficients from `d` on bound the degree below `d`. -/
lemma degree_lt_of_coeff_eq_zero {P : F[X]} {d : ℕ}
    (h : ∀ m, d ≤ m → P.coeff m = 0) : P.degree < d := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · rw [← natDegree_lt_iff_degree_lt hP]
    by_contra hle
    push Not at hle
    exact leadingCoeff_ne_zero.mpr hP (h P.natDegree hle)

/-- A nontrivial affine-linear equation in two variables has at most `q`
solutions. -/
lemma card_line_le {a b c : F} (h : ¬(a = 0 ∧ b = 0 ∧ c = 0)) :
    #{x : F × F | a + x.1 * b + x.2 * c = 0} ≤ Fintype.card F := by
  classical
  by_cases hb : b ≠ 0
  · calc #{x : F × F | a + x.1 * b + x.2 * c = 0}
        ≤ (Finset.univ : Finset F).card := by
          apply Finset.card_le_card_of_injOn (fun x : F × F => x.2)
          · intro x _
            exact Finset.mem_univ _
          · intro x hx y hy hxy
            simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
            have : x.1 = y.1 := by
              have h1 : x.1 * b = y.1 * b := by
                have := hx.2.trans hy.2.symm
                change x.2 = y.2 at hxy
                rw [hxy] at this
                linear_combination this
              exact mul_right_cancel₀ hb h1
            exact Prod.ext this hxy
      _ = Fintype.card F := Finset.card_univ
  · by_cases hc : c ≠ 0
    · calc #{x : F × F | a + x.1 * b + x.2 * c = 0}
          ≤ (Finset.univ : Finset F).card := by
            apply Finset.card_le_card_of_injOn (fun x : F × F => x.1)
            · intro x _
              exact Finset.mem_univ _
            · intro x hx y hy hxy
              simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
              have : x.2 = y.2 := by
                have h1 : x.2 * c = y.2 * c := by
                  have := hx.2.trans hy.2.symm
                  change x.1 = y.1 at hxy
                  rw [hxy] at this
                  linear_combination this
                exact mul_right_cancel₀ hc h1
              exact Prod.ext hxy this
        _ = Fintype.card F := Finset.card_univ
    · have ha : a ≠ 0 := by
        intro ha
        exact h ⟨ha, not_not.mp hb, not_not.mp hc⟩
      have hempty : ({x : F × F | a + x.1 * b + x.2 * c = 0} : Finset (F × F)) ⊆ ∅ := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        rw [not_not.mp hb, not_not.mp hc] at hx
        simp at hx
        exact absurd hx ha
      calc #{x : F × F | a + x.1 * b + x.2 * c = 0} ≤ (∅ : Finset (F × F)).card :=
            Finset.card_le_card hempty
        _ ≤ Fintype.card F := by simp

omit [Fintype F] in
lemma coeff_eq_of_exceptional (domain : ι ↪ F) {f g : ι → F} {d : ℕ}
    (hn2 : d + 2 ≤ Fintype.card ι) {α β : F} {P : F[X]}
    (hP : ReedSolomon.IsAffineExceptional domain f g d (Fintype.card ι) 0 α β P)
    {k : ℕ} (hk : d < k) :
    (Lagrange.interpolate Finset.univ domain f).coeff k +
      α * (Lagrange.interpolate Finset.univ domain g).coeff k +
      β * (Lagrange.interpolate Finset.univ domain (fun i => domain i * g i)).coeff k = 0 := by
  set Pf := Lagrange.interpolate Finset.univ domain f with hPf
  set Pg := Lagrange.interpolate Finset.univ domain g with hPg
  set Pg1 := Lagrange.interpolate Finset.univ domain (fun i => domain i * g i) with hPg1
  have hinj : Set.InjOn domain ((Finset.univ : Finset ι) : Set ι) :=
    fun a _ b _ hab => domain.injective hab
  have hdegPf : Pf.degree < Fintype.card ι := by
    have := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain) (r := f) hinj
    rw [hPf]; simpa using this
  have hdegPg : Pg.degree < Fintype.card ι := by
    have := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain) (r := g) hinj
    rw [hPg]; simpa using this
  have hdegPg1 : Pg1.degree < Fintype.card ι := by
    have := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain)
      (r := fun i => domain i * g i) hinj
    rw [hPg1]; simpa using this
  have hevPf : ∀ i, Pf.eval (domain i) = f i := fun i =>
    Lagrange.eval_interpolate_at_node f hinj (Finset.mem_univ i)
  have hevPg : ∀ i, Pg.eval (domain i) = g i := fun i =>
    Lagrange.eval_interpolate_at_node g hinj (Finset.mem_univ i)
  have hevPg1 : ∀ i, Pg1.eval (domain i) = domain i * g i := fun i =>
    Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)
  obtain ⟨hPdeg, hagree, -⟩ := hP
  have hset : ReedSolomon.polynomialAgreementSet domain
      (ReedSolomon.combinedWord domain f g (ReedSolomon.affineMultiplier α β)) P =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    exact le_antisymm (by
      calc (ReedSolomon.polynomialAgreementSet domain
              (ReedSolomon.combinedWord domain f g
                (ReedSolomon.affineMultiplier α β)) P).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card ι := Finset.card_univ) hagree
  have hevP : ∀ i, P.eval (domain i) = f i + (α + β * domain i) * g i := by
    intro i
    have hi : i ∈ ReedSolomon.polynomialAgreementSet domain
        (ReedSolomon.combinedWord domain f g (ReedSolomon.affineMultiplier α β)) P := by
      rw [hset]; exact Finset.mem_univ i
    rw [ReedSolomon.mem_polynomialAgreementSet] at hi
    rw [hi]
    simp only [ReedSolomon.combinedWord, ReedSolomon.affineMultiplier, eval_add, eval_mul, eval_C, eval_X]
  set Q : F[X] := Pf + C α * Pg + C β * Pg1 with hQ
  have hdegQ : Q.degree < Fintype.card ι := by
    rw [hQ]
    refine (degree_add_le (Pf + C α * Pg) (C β * Pg1)).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le Pf (C α * Pg)).trans_lt (max_lt hdegPf ?_)
      exact ((degree_mul_le (C α) Pg).trans (add_le_add_left degree_C_le Pg.degree)).trans_lt
        (by simpa using hdegPg)
    · exact ((degree_mul_le (C β) Pg1).trans (add_le_add_left degree_C_le Pg1.degree)).trans_lt
        (by simpa using hdegPg1)
  have hdegP : P.degree < Fintype.card ι :=
    hPdeg.trans_lt (by exact_mod_cast (by omega : d < Fintype.card ι))
  have hPQ : P = Q := by
    apply eq_of_eval_eq domain hdegP hdegQ
    intro i
    rw [hevP i]
    simp only [hQ, eval_add, eval_mul, eval_C, hevPf i, hevPg i, hevPg1 i]
    ring
  have hcoeff : P.coeff k = 0 := by
    apply coeff_eq_zero_of_degree_lt
    exact hPdeg.trans_lt (by exact_mod_cast hk)
  rw [hPQ] at hcoeff
  simp only [hQ, coeff_add, coeff_C_mul] at hcoeff
  show Pf.coeff k + α * Pg.coeff k + β * Pg1.coeff k = 0
  linear_combination hcoeff

/-- The exact affine MCA error at full agreement, for domain sizes
`d + 2` and `d + 3`, is `1 / q`. -/
theorem result (domain : ι ↪ F) (d : ℕ)
    (hn : Fintype.card ι = d + 2 ∨ Fintype.card ι = d + 3) :
    ReedSolomon.affineMcaError domain d (Fintype.card ι) 0 =
      ENNReal.ofReal (1 / (Fintype.card F : ℝ)) := by
  classical
  have hn2 : d + 2 ≤ Fintype.card ι := by rcases hn with h | h <;> omega
  have hn3 : Fintype.card ι ≤ d + 3 := by rcases hn with h | h <;> omega
  have hq : 2 ≤ Fintype.card F := by
    have := Fintype.card_le_of_injective domain domain.injective
    omega
  have hqR : (0 : ℝ) < Fintype.card F := by exact_mod_cast (by omega : 0 < Fintype.card F)
  apply le_antisymm
  · -- Upper bound: at most `q` exceptional challenges for every word pair.
    have hupper := ReedSolomon.affineMcaError_le_of_forall_exists (domain := domain)
      (d := d) (A := Fintype.card ι) (s := 0) (B := (Fintype.card F : ℝ)) ?_
    · refine hupper.trans_eq ?_
      congr 1
      field_simp
    · intro f g
      -- Interpolants of `f`, `g` and `x ↦ x * g x`.
      set Pf := Lagrange.interpolate Finset.univ domain f with hPf
      set Pg := Lagrange.interpolate Finset.univ domain g with hPg
      set Pg1 := Lagrange.interpolate Finset.univ domain (fun i => domain i * g i) with hPg1
      have hinj : Set.InjOn domain ((Finset.univ : Finset ι) : Set ι) :=
        fun a _ b _ hab => domain.injective hab
      have hdegPf : Pf.degree < Fintype.card ι := by
        have := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain) (r := f) hinj
        rw [hPf]; simpa using this
      have hdegPg : Pg.degree < Fintype.card ι := by
        have := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain) (r := g) hinj
        rw [hPg]; simpa using this
      have hdegPg1 : Pg1.degree < Fintype.card ι := by
        have := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain)
          (r := fun i => domain i * g i) hinj
        rw [hPg1]; simpa using this
      have hevPf : ∀ i, Pf.eval (domain i) = f i := fun i =>
        Lagrange.eval_interpolate_at_node f hinj (Finset.mem_univ i)
      have hevPg : ∀ i, Pg.eval (domain i) = g i := fun i =>
        Lagrange.eval_interpolate_at_node g hinj (Finset.mem_univ i)
      have hevPg1 : ∀ i, Pg1.eval (domain i) = domain i * g i := fun i =>
        Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)
      -- The two coefficient equations at `d + 1` and `d + 2`.
      -- Equation `k` is `a k + α * b k + β * c k = 0`.
      set a : ℕ → F := fun k => Pf.coeff k with ha
      set b : ℕ → F := fun k => Pg.coeff k with hb
      set c : ℕ → F := fun k => Pg1.coeff k with hc
      have hexc_eq : ∀ (α β : F) (P : F[X]),
          ReedSolomon.IsAffineExceptional domain f g d (Fintype.card ι) 0 α β P →
          ∀ k, d < k → a k + α * b k + β * c k = 0 :=
        fun α β P hP k hk => coeff_eq_of_exceptional domain hn2 hP hk
      by_cases htriv : (a (d + 1) = 0 ∧ b (d + 1) = 0 ∧ c (d + 1) = 0) ∧
          (a (d + 2) = 0 ∧ b (d + 2) = 0 ∧ c (d + 2) = 0)
      · -- Both equations trivial: `(Pf, Pg)` is a loss-zero witness, so no
        -- challenge is exceptional.
        obtain ⟨⟨ha1, hb1, hc1⟩, ⟨ha2, hb2, hc2⟩⟩ := htriv
        have hdegPf' : Pf.degree ≤ d := by
          apply degree_le_of_coeff_eq_zero
          intro m hm
          by_cases hm1 : m = d + 1
          · rw [hm1]; exact ha1
          by_cases hm2 : m = d + 2
          · rw [hm2]; exact ha2
          · apply coeff_eq_zero_of_degree_lt
            refine hdegPf.trans_le ?_
            exact_mod_cast (by omega : Fintype.card ι ≤ m)
        have hdegPg' : Pg.degree ≤ d := by
          apply degree_le_of_coeff_eq_zero
          intro m hm
          by_cases hm1 : m = d + 1
          · rw [hm1]; exact hb1
          by_cases hm2 : m = d + 2
          · rw [hm2]; exact hb2
          · apply coeff_eq_zero_of_degree_lt
            refine hdegPg.trans_le ?_
            exact_mod_cast (by omega : Fintype.card ι ≤ m)
        have hXg : X * Pg = Pg1 := by
          refine eq_of_eval_eq domain ?_ hdegPg1 ?_
          · refine (degree_mul_le (X : F[X]) Pg).trans_lt ?_
            have hle : (X : F[X]).degree + Pg.degree ≤ 1 + (d : WithBot ℕ) :=
              add_le_add degree_X_le hdegPg'
            refine hle.trans_lt ?_
            exact_mod_cast (by omega : 1 + d < Fintype.card ι)
          · intro i
            simp [hevPg i, hevPg1 i]
        have hcoeffd : Pg.coeff d = 0 := by
          have := congrArg (fun R : F[X] => R.coeff (d + 1)) hXg
          simp at this
          rw [this]
          exact hc1
        have hdegPg'' : Pg.degree < d := by
          apply degree_lt_of_coeff_eq_zero
          intro m hm
          by_cases hm0 : m = d
          · rw [hm0]; exact hcoeffd
          · have hle : Pg.degree ≤ d := hdegPg'
            apply coeff_eq_zero_of_degree_lt
            exact hle.trans_lt (by exact_mod_cast (by omega : d < m))
        refine ⟨∅, by simp, ?_⟩
        intro x _ P hP
        obtain ⟨hPdeg, hagree, hwit⟩ := hP
        apply hwit Pf Pg hdegPf' hdegPg''
        constructor
        · -- `P = Pf + (α + βX) Pg` by agreement on the whole domain.
          have hset : ReedSolomon.polynomialAgreementSet domain
              (ReedSolomon.combinedWord domain f g
                (ReedSolomon.affineMultiplier x.1 x.2)) P = Finset.univ := by
            apply Finset.eq_univ_of_card
            exact le_antisymm (by
              calc (ReedSolomon.polynomialAgreementSet domain
                      (ReedSolomon.combinedWord domain f g
                        (ReedSolomon.affineMultiplier x.1 x.2)) P).card
                  ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
                _ = Fintype.card ι := Finset.card_univ) hagree
          have hevP : ∀ i, P.eval (domain i) = f i + (x.1 + x.2 * domain i) * g i := by
            intro i
            have hi : i ∈ ReedSolomon.polynomialAgreementSet domain
                (ReedSolomon.combinedWord domain f g
                  (ReedSolomon.affineMultiplier x.1 x.2)) P := by
              rw [hset]; exact Finset.mem_univ i
            rw [ReedSolomon.mem_polynomialAgreementSet] at hi
            rw [hi]
            simp [ReedSolomon.combinedWord, ReedSolomon.affineMultiplier]
          apply eq_of_eval_eq domain
          · exact hPdeg.trans_lt (by exact_mod_cast (by omega : d < Fintype.card ι))
          · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
            · exact hdegPf'.trans_lt (by exact_mod_cast (by omega : d < Fintype.card ι))
            · have h2 : Pg.degree < d := hdegPg''
              have hmul : (ReedSolomon.affineMultiplier x.1 x.2 * Pg).degree ≤ d := by
                apply degree_le_of_coeff_eq_zero
                intro m hm
                have hm1 : m = (m - 1) + 1 := by omega
                have hcoeffm : Pg.coeff m = 0 :=
                  coeff_eq_zero_of_degree_lt (lt_trans hdegPg'' (by exact_mod_cast hm))
                have hcoeffm1 : Pg.coeff (m - 1) = 0 :=
                  coeff_eq_zero_of_degree_lt
                    (lt_of_lt_of_le hdegPg'' (by exact_mod_cast (by omega : d ≤ m - 1)))
                simp only [ReedSolomon.affineMultiplier, add_mul, coeff_add, coeff_C_mul,
                  mul_assoc]
                rw [hm1]
                simp only [coeff_X_mul, hcoeffm1, mul_zero, add_zero]
                rw [← hm1]
                simp [hcoeffm]
              exact hmul.trans_lt (by exact_mod_cast (by omega : d < Fintype.card ι))
          · intro i
            rw [hevP i]
            simp [ReedSolomon.affineMultiplier, hevPf i, hevPg i]
        · -- Loss is empty since the witnesses interpolate `f` and `g`.
          have hempty : ReedSolomon.agreementLoss domain f g
              (ReedSolomon.affineMultiplier x.1 x.2) P Pf Pg = ∅ := by
            ext i
            simp [ReedSolomon.agreementLoss, hevPf i, hevPg i]
          rw [hempty]
          simp
      · -- Some equation is nontrivial; its solution set contains every
        -- exceptional challenge and has at most `q` elements.
        push Not at htriv
        by_cases h1 : ¬(a (d + 1) = 0 ∧ b (d + 1) = 0 ∧ c (d + 1) = 0)
        · refine ⟨Finset.univ.filter (fun x : F × F => a (d + 1) + x.1 * b (d + 1) + x.2 * c (d + 1) = 0), ?_, ?_⟩
          · exact_mod_cast card_line_le h1
          · intro x hx P hP
            apply hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hexc_eq x.1 x.2 P hP (d + 1) (by omega)
        · have h2 : ¬(a (d + 2) = 0 ∧ b (d + 2) = 0 ∧ c (d + 2) = 0) := by
            rintro ⟨ha2, hb2, hc2⟩
            exact htriv (not_not.mp h1) ha2 hb2 hc2
          refine ⟨Finset.univ.filter (fun x : F × F => a (d + 2) + x.1 * b (d + 2) + x.2 * c (d + 2) = 0), ?_, ?_⟩
          · exact_mod_cast card_line_le h2
          · intro x hx P hP
            apply hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hexc_eq x.1 x.2 P hP (d + 2) (by omega)
  · -- Lower bound: `f = x ^ (d+1)`, `g = x ^ d` attains `q` exceptional
    -- challenges `(α, -1)`.
    have hle := ReedSolomon.le_affineMcaError (domain := domain) d (Fintype.card ι) 0
      (fun i => (domain i) ^ (d + 1)) (fun i => (domain i) ^ d)
    refine le_trans ?_ hle
    apply ENNReal.ofReal_le_ofReal
    have hcard : Fintype.card F ≤
        #{c : F × F | ∃ P, ReedSolomon.IsAffineExceptional domain
          (fun i => (domain i) ^ (d + 1)) (fun i => (domain i) ^ d)
          d (Fintype.card ι) 0 c.1 c.2 P} := by
      calc Fintype.card F = (Finset.univ.image (fun α : F => (α, (-1 : F)))).card := by
            rw [Finset.card_image_of_injective]
            · simp
            · intro α β h
              exact (Prod.mk.injEq ..).mp h |>.1
        _ ≤ _ := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
            obtain ⟨α, rfl⟩ := hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨C α * X ^ d, ?_, ?_, ?_⟩
            · exact degree_C_mul_X_pow_le d α
            · have hset : ReedSolomon.polynomialAgreementSet domain
                  (ReedSolomon.combinedWord domain (fun i => (domain i) ^ (d + 1))
                    (fun i => (domain i) ^ d) (ReedSolomon.affineMultiplier α (-1)))
                  (C α * X ^ d) = Finset.univ := by
                ext i
                simp [ReedSolomon.mem_polynomialAgreementSet,
                  ReedSolomon.combinedWord, ReedSolomon.affineMultiplier]
                ring
              rw [hset, Finset.card_univ]
            · intro F₀ G₀ hF₀ hG₀ hwit
              obtain ⟨hPeq, hloss⟩ := hwit
              have hempty : ReedSolomon.agreementLoss domain
                  (fun i => (domain i) ^ (d + 1)) (fun i => (domain i) ^ d)
                  (ReedSolomon.affineMultiplier α (-1)) (C α * X ^ d) F₀ G₀ = ∅ := by
                exact Finset.card_eq_zero.mp (Nat.le_zero.mp hloss)
              have hGev : ∀ i, G₀.eval (domain i) = (domain i) ^ d := by
                intro i
                by_contra hne
                have hi : i ∈ ReedSolomon.agreementLoss domain
                    (fun i => (domain i) ^ (d + 1)) (fun i => (domain i) ^ d)
                    (ReedSolomon.affineMultiplier α (-1)) (C α * X ^ d) F₀ G₀ := by
                  simp only [ReedSolomon.agreementLoss, Finset.mem_filter]
                  constructor
                  · simp [ReedSolomon.mem_polynomialAgreementSet,
                      ReedSolomon.combinedWord, ReedSolomon.affineMultiplier]
                    ring
                  · exact Or.inr hne
                rw [hempty] at hi
                simp at hi
              have hGeq : G₀ = X ^ d := by
                apply eq_of_eval_eq domain
                · exact hG₀.trans_le (by exact_mod_cast (by omega : d ≤ Fintype.card ι))
                · simp
                  exact_mod_cast (by omega : d < Fintype.card ι)
                · intro i
                  rw [hGev i]
                  simp
              rw [hGeq] at hG₀
              simp at hG₀
    have hcardR : (Fintype.card F : ℝ) ≤
        (#{c : F × F | ∃ P, ReedSolomon.IsAffineExceptional domain
          (fun i => (domain i) ^ (d + 1)) (fun i => (domain i) ^ d)
          d (Fintype.card ι) 0 c.1 c.2 P} : ℝ) := by exact_mod_cast hcard
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2)]
    calc 1 / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ 2
        = Fintype.card F := by field_simp
      _ ≤ _ := hcardR

end AffineExact
