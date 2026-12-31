import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Interleaved
import Mathlib.Tactic

open Finset Polynomial

namespace InterAffineExact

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

omit [Fintype F] [DecidableEq F] in
lemma interp_spec (domain : ι ↪ F) (w : ι → F) :
    (Lagrange.interpolate Finset.univ domain w).degree < Fintype.card ι ∧
      ∀ i, (Lagrange.interpolate Finset.univ domain w).eval (domain i) = w i := by
  have hinj : Set.InjOn domain ((Finset.univ : Finset ι) : Set ι) :=
    fun a _ b _ hab => domain.injective hab
  constructor
  · have h := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain) (r := w) hinj
    simpa using h
  · intro i
    exact Lagrange.eval_interpolate_at_node w hinj (Finset.mem_univ i)

omit [Fintype F] in
lemma coeff_eq_of_exceptional {t : ℕ} (domain : ι ↪ F) {f g : Fin t → ι → F} {d : ℕ}
    {α β : F} {P : Fin t → F[X]} (hn2 : d + 2 ≤ Fintype.card ι)
    (hP : ReedSolomon.IsInterleavedAffineExceptional domain f g d (Fintype.card ι) 0 α β P)
    (r : Fin t) {k : ℕ} (hk : d < k) :
    (Lagrange.interpolate Finset.univ domain (f r)).coeff k +
      α * (Lagrange.interpolate Finset.univ domain (g r)).coeff k +
      β * (Lagrange.interpolate Finset.univ domain (fun i => domain i * g r i)).coeff k = 0 := by
  obtain ⟨hPdeg, hagree, -⟩ := hP
  have hset : ReedSolomon.interleavedAgreementSet domain f g α β P = Finset.univ := by
    apply Finset.eq_univ_of_card
    exact le_antisymm (by
      calc (ReedSolomon.interleavedAgreementSet domain f g α β P).card
          ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card ι := Finset.card_univ) hagree
  have hevP : ∀ i, (P r).eval (domain i) = f r i + (α + β * domain i) * g r i := by
    intro i
    have hi : i ∈ ReedSolomon.interleavedAgreementSet domain f g α β P := by
      rw [hset]; exact Finset.mem_univ i
    rw [ReedSolomon.mem_interleavedAgreementSet] at hi
    exact hi r
  set Pf := Lagrange.interpolate Finset.univ domain (f r) with hPf
  set Pg := Lagrange.interpolate Finset.univ domain (g r) with hPg
  set Pg1 := Lagrange.interpolate Finset.univ domain (fun i => domain i * g r i) with hPg1
  obtain ⟨hdegPf0, hevPf0⟩ := interp_spec domain (f r)
  obtain ⟨hdegPg0, hevPg0⟩ := interp_spec domain (g r)
  obtain ⟨hdegPg10, hevPg10⟩ := interp_spec domain (fun i => domain i * g r i)
  have hdegPf : Pf.degree < Fintype.card ι := by rw [hPf]; exact hdegPf0
  have hdegPg : Pg.degree < Fintype.card ι := by rw [hPg]; exact hdegPg0
  have hdegPg1 : Pg1.degree < Fintype.card ι := by rw [hPg1]; exact hdegPg10
  have hevPf : ∀ i, Pf.eval (domain i) = f r i := by intro i; rw [hPf]; exact hevPf0 i
  have hevPg : ∀ i, Pg.eval (domain i) = g r i := by intro i; rw [hPg]; exact hevPg0 i
  have hevPg1 : ∀ i, Pg1.eval (domain i) = domain i * g r i := by
    intro i; rw [hPg1]; exact hevPg10 i
  set Q : F[X] := Pf + C α * Pg + C β * Pg1 with hQ
  have hdegQ : Q.degree < Fintype.card ι := by
    rw [hQ]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (degree_add_le _ _).trans_lt (max_lt hdegPf ?_)
      exact ((degree_mul_le _ _).trans (add_le_add_left degree_C_le _)).trans_lt
        (by simpa using hdegPg)
    · exact ((degree_mul_le _ _).trans (add_le_add_left degree_C_le _)).trans_lt
        (by simpa using hdegPg1)
  have hn : d < Fintype.card ι := by omega
  have hdegP : (P r).degree < Fintype.card ι :=
    (hPdeg r).trans_lt (by exact_mod_cast hn)
  have hPQ : P r = Q := by
    apply eq_of_eval_eq domain hdegP hdegQ
    intro i
    rw [hevP i]
    simp only [hQ, eval_add, eval_mul, eval_C, hevPf i, hevPg i, hevPg1 i]
    ring
  have hcoeff : (P r).coeff k = 0 :=
    coeff_eq_zero_of_degree_lt ((hPdeg r).trans_lt (by exact_mod_cast hk))
  rw [hPQ] at hcoeff
  simp only [hQ, coeff_add, coeff_C_mul] at hcoeff
  linear_combination hcoeff

/-- Exact interleaved affine MCA error at full agreement, domain sizes
`d + 2` and `d + 3`, every `t ≥ 1`, is `1 / q`. -/
theorem result (domain : ι ↪ F) (t d : ℕ) (ht : 1 ≤ t)
    (hn : Fintype.card ι = d + 2 ∨ Fintype.card ι = d + 3) :
    ReedSolomon.interleavedAffineMcaError domain t d (Fintype.card ι) 0 =
      ENNReal.ofReal (1 / (Fintype.card F : ℝ)) := by
  classical
  have hn2 : d + 2 ≤ Fintype.card ι := by rcases hn with h | h <;> omega
  have hn3 : Fintype.card ι ≤ d + 3 := by rcases hn with h | h <;> omega
  apply le_antisymm
  · have hupper := ReedSolomon.interleavedAffineMcaError_le_of_forall_exists
      (domain := domain) (t := t) (d := d) (A := Fintype.card ι) (s := 0)
      (B := (Fintype.card F : ℝ)) ?_
    · refine hupper.trans_eq ?_
      congr 1
      field_simp
    · intro f g
      set Pf : Fin t → F[X] := fun r => Lagrange.interpolate Finset.univ domain (f r)
      set Pg : Fin t → F[X] := fun r => Lagrange.interpolate Finset.univ domain (g r)
      set Pg1 : Fin t → F[X] :=
        fun r => Lagrange.interpolate Finset.univ domain (fun i => domain i * g r i)
      have hspec : ∀ r, (Pf r).degree < Fintype.card ι ∧ (Pg r).degree < Fintype.card ι ∧
          (Pg1 r).degree < Fintype.card ι ∧ (∀ i, (Pf r).eval (domain i) = f r i) ∧
          (∀ i, (Pg r).eval (domain i) = g r i) ∧
          (∀ i, (Pg1 r).eval (domain i) = domain i * g r i) := by
        intro r
        obtain ⟨a1, a2⟩ := interp_spec domain (f r)
        obtain ⟨b1, b2⟩ := interp_spec domain (g r)
        obtain ⟨c1, c2⟩ := interp_spec domain (fun i => domain i * g r i)
        exact ⟨a1, b1, c1, a2, b2, c2⟩
      set a : Fin t → ℕ → F := fun r k => (Pf r).coeff k
      set b : Fin t → ℕ → F := fun r k => (Pg r).coeff k
      set c : Fin t → ℕ → F := fun r k => (Pg1 r).coeff k
      have hexc : ∀ (α β : F) (P : Fin t → F[X]),
          ReedSolomon.IsInterleavedAffineExceptional domain f g d (Fintype.card ι) 0 α β P →
          ∀ r k, d < k → a r k + α * b r k + β * c r k = 0 :=
        fun α β P hP r k hk => coeff_eq_of_exceptional domain hn2 hP r hk
      by_cases htriv : ∀ r, (a r (d + 1) = 0 ∧ b r (d + 1) = 0 ∧ c r (d + 1) = 0) ∧
          (a r (d + 2) = 0 ∧ b r (d + 2) = 0 ∧ c r (d + 2) = 0)
      · -- Interpolants are a loss-zero witness in every row.
        have hdegPf : ∀ r, (Pf r).degree ≤ d := by
          intro r
          apply degree_le_of_coeff_eq_zero
          intro m hm
          by_cases hm1 : m = d + 1
          · rw [hm1]; exact (htriv r).1.1
          by_cases hm2 : m = d + 2
          · rw [hm2]; exact (htriv r).2.1
          · exact coeff_eq_zero_of_degree_lt ((hspec r).1.trans_le
              (by exact_mod_cast (by omega : Fintype.card ι ≤ m)))
        have hdegPg : ∀ r, (Pg r).degree ≤ d := by
          intro r
          apply degree_le_of_coeff_eq_zero
          intro m hm
          by_cases hm1 : m = d + 1
          · rw [hm1]; exact (htriv r).1.2.1
          by_cases hm2 : m = d + 2
          · rw [hm2]; exact (htriv r).2.2.1
          · exact coeff_eq_zero_of_degree_lt ((hspec r).2.1.trans_le
              (by exact_mod_cast (by omega : Fintype.card ι ≤ m)))
        have hdegPg' : ∀ r, (Pg r).degree < d := by
          intro r
          have hXg : X * Pg r = Pg1 r := by
            refine eq_of_eval_eq domain ?_ (hspec r).2.2.1 ?_
            · refine (degree_mul_le (X : F[X]) (Pg r)).trans_lt ?_
              have hle : (X : F[X]).degree + (Pg r).degree ≤ 1 + (d : WithBot ℕ) :=
                add_le_add degree_X_le (hdegPg r)
              exact hle.trans_lt (by exact_mod_cast (by omega : 1 + d < Fintype.card ι))
            · intro i
              simp [(hspec r).2.2.2.2.1 i, (hspec r).2.2.2.2.2 i]
          have hcoeffd : (Pg r).coeff d = 0 := by
            have h := congrArg (fun R : F[X] => R.coeff (d + 1)) hXg
            simp at h
            rw [h]
            exact (htriv r).1.2.2
          apply degree_lt_of_coeff_eq_zero
          intro m hm
          by_cases hm0 : m = d
          · rw [hm0]; exact hcoeffd
          · exact coeff_eq_zero_of_degree_lt
              ((hdegPg r).trans_lt (by exact_mod_cast (by omega : d < m)))
        refine ⟨∅, by simp, ?_⟩
        intro x _ P hP
        obtain ⟨hPdeg, hagree, hwit⟩ := hP
        apply hwit Pf Pg hdegPf hdegPg'
        constructor
        · intro r
          have hset : ReedSolomon.interleavedAgreementSet domain f g x.1 x.2 P =
              Finset.univ := by
            apply Finset.eq_univ_of_card
            exact le_antisymm (by
              calc (ReedSolomon.interleavedAgreementSet domain f g x.1 x.2 P).card
                  ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
                _ = Fintype.card ι := Finset.card_univ) hagree
          have hevP : ∀ i, (P r).eval (domain i) = f r i + (x.1 + x.2 * domain i) * g r i := by
            intro i
            have hi : i ∈ ReedSolomon.interleavedAgreementSet domain f g x.1 x.2 P := by
              rw [hset]; exact Finset.mem_univ i
            rw [ReedSolomon.mem_interleavedAgreementSet] at hi
            exact hi r
          apply eq_of_eval_eq domain
          · exact (hPdeg r).trans_lt (by exact_mod_cast (by omega : d < Fintype.card ι))
          · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
            · exact (hdegPf r).trans_lt (by exact_mod_cast (by omega : d < Fintype.card ι))
            · have hmul : (ReedSolomon.affineMultiplier x.1 x.2 * Pg r).degree ≤ d := by
                apply degree_le_of_coeff_eq_zero
                intro m hm
                have hm1 : m = (m - 1) + 1 := by omega
                have hcoeffm : (Pg r).coeff m = 0 :=
                  coeff_eq_zero_of_degree_lt ((hdegPg' r).trans (by exact_mod_cast hm))
                have hcoeffm1 : (Pg r).coeff (m - 1) = 0 :=
                  coeff_eq_zero_of_degree_lt
                    ((hdegPg' r).trans_le (by exact_mod_cast (by omega : d ≤ m - 1)))
                simp only [ReedSolomon.affineMultiplier, add_mul, coeff_add, coeff_C_mul,
                  mul_assoc]
                rw [hm1]
                simp only [coeff_X_mul, hcoeffm1, mul_zero, add_zero]
                rw [← hm1]
                simp [hcoeffm]
              exact hmul.trans_lt (by exact_mod_cast (by omega : d < Fintype.card ι))
          · intro i
            rw [hevP i]
            simp [ReedSolomon.affineMultiplier, (hspec r).2.2.2.1 i, (hspec r).2.2.2.2.1 i]
        · have hempty : ReedSolomon.interleavedAgreementLoss domain f g x.1 x.2 P Pf Pg = ∅ := by
            ext i
            simp [ReedSolomon.interleavedAgreementLoss, (hspec · |>.2.2.2.1 i),
              (hspec · |>.2.2.2.2.1 i)]
          rw [hempty]
          simp
      · obtain ⟨r, hr⟩ := not_forall.mp htriv
        by_cases h1 : ¬(a r (d + 1) = 0 ∧ b r (d + 1) = 0 ∧ c r (d + 1) = 0)
        · refine ⟨Finset.univ.filter
              (fun x : F × F => a r (d + 1) + x.1 * b r (d + 1) + x.2 * c r (d + 1) = 0),
            ?_, ?_⟩
          · exact_mod_cast card_line_le h1
          · intro x hx P hP
            apply hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hexc x.1 x.2 P hP r (d + 1) (by omega)
        · have h2 : ¬(a r (d + 2) = 0 ∧ b r (d + 2) = 0 ∧ c r (d + 2) = 0) := by
            intro h2
            exact hr ⟨not_not.mp h1, h2⟩
          refine ⟨Finset.univ.filter
              (fun x : F × F => a r (d + 2) + x.1 * b r (d + 2) + x.2 * c r (d + 2) = 0),
            ?_, ?_⟩
          · exact_mod_cast card_line_le h2
          · intro x hx P hP
            apply hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hexc x.1 x.2 P hP r (d + 2) (by omega)
  · -- Attainment in row zero.
    set r0 : Fin t := ⟨0, ht⟩
    set f : Fin t → ι → F := fun r i => if r = r0 then (domain i) ^ (d + 1) else 0
    set g : Fin t → ι → F := fun r i => if r = r0 then (domain i) ^ d else 0
    have hle := ReedSolomon.le_interleavedAffineMcaError (domain := domain) (t := t)
      d (Fintype.card ι) 0 f g
    refine le_trans ?_ hle
    apply ENNReal.ofReal_le_ofReal
    have hcard : Fintype.card F ≤
        #{c : F × F | ∃ P, ReedSolomon.IsInterleavedAffineExceptional domain f g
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
            refine ⟨fun r => if r = r0 then C α * X ^ d else 0, ?_, ?_, ?_⟩
            · intro r
              by_cases hr : r = r0
              · subst hr; dsimp only; simp only [ite_true]; exact degree_C_mul_X_pow_le d α
              · dsimp only; simp [hr]
            · have hset : ReedSolomon.interleavedAgreementSet domain f g α (-1)
                  (fun r => if r = r0 then C α * X ^ d else 0) = Finset.univ := by
                ext i
                simp only [ReedSolomon.mem_interleavedAgreementSet, Finset.mem_univ, iff_true]
                intro r
                by_cases hr : r = r0
                · simp [f, g, hr]; ring
                · simp [f, g, hr]
              rw [hset, Finset.card_univ]
            · intro F₀ G₀ hF₀ hG₀ hwit
              obtain ⟨-, hloss⟩ := hwit
              have hempty : ReedSolomon.interleavedAgreementLoss domain f g α (-1)
                  (fun r => if r = r0 then C α * X ^ d else 0) F₀ G₀ = ∅ :=
                Finset.card_eq_zero.mp (Nat.le_zero.mp hloss)
              have hGev : ∀ i, (G₀ r0).eval (domain i) = (domain i) ^ d := by
                intro i
                by_contra hne
                have hi : i ∈ ReedSolomon.interleavedAgreementLoss domain f g α (-1)
                    (fun r => if r = r0 then C α * X ^ d else 0) F₀ G₀ := by
                  rw [ReedSolomon.mem_interleavedAgreementLoss]
                  constructor
                  · rw [ReedSolomon.mem_interleavedAgreementSet]
                    intro r
                    by_cases hr : r = r0
                    · simp [f, g, hr]; ring
                    · simp [f, g, hr]
                  · exact ⟨r0, Or.inr (by simpa [g] using hne)⟩
                rw [hempty] at hi
                simp at hi
              have hGeq : G₀ r0 = X ^ d := by
                apply eq_of_eval_eq domain
                · exact (hG₀ r0).trans_le (by exact_mod_cast (by omega : d ≤ Fintype.card ι))
                · simp
                  exact_mod_cast (by omega : d < Fintype.card ι)
                · intro i
                  rw [hGev i]
                  simp
              have hlt := hG₀ r0
              rw [hGeq] at hlt
              simp at hlt
    have hcardR : (Fintype.card F : ℝ) ≤
        (#{c : F × F | ∃ P, ReedSolomon.IsInterleavedAffineExceptional domain f g
          d (Fintype.card ι) 0 c.1 c.2 P} : ℝ) := by exact_mod_cast hcard
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Fintype.card F : ℝ) ^ 2)]
    calc 1 / (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ 2
        = Fintype.card F := by field_simp
      _ ≤ _ := hcardR

end InterAffineExact
