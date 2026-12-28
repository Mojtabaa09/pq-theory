import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
import Mathlib.Tactic
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-! Candidate 1 certain parts. Conic infrastructure adapted from credited #4105
(FoldCol, CC0-1.0 OR MIT OR Apache-2.0); dependency to be cited. §4 interface isolated. -/

open Polynomial Finset

namespace FoldD1

variable {F : Type*} [Field F]

/-- The value at local coordinates `(p, p')` of the two-round fold of a constant table `E`. -/
def gv (t1 t2 : F) (E : Fin 4 → F) (p p' : F) : F :=
  p' * p * E 0 + p' * (1 + t1 * p) * E 1 + (1 + t2 * p') * p * E 2 +
    (1 + t2 * p') * (1 + t1 * p) * E 3

theorem foldWords_two [DecidableEq F] {ι : Type*} (domain : ι ↪ F) (c : Fin 2 → F × F × F)
    (f : Fin (2 ^ 2) → ι → F) (i : ι) :
    ReedSolomon.foldWords domain 2 c f i =
      gv (c 0).1 (c 1).1 (fun k => f k i) ((c 0).2.1 + (c 0).2.2 * domain i)
        ((c 1).2.1 + (c 1).2.2 * domain i) := by
  delta ReedSolomon.foldWords ReedSolomon.foldRoundWords
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero]
  simp [ReedSolomon.equalDegreeWord, Fin.evens, Fin.odds, Fin.tail, gv]
  ring

theorem eval_foldPolynomials_two (c : Fin 2 → F × F × F) (W : Fin (2 ^ 2) → F[X]) (x : F) :
    (ReedSolomon.foldPolynomials 2 c W).eval x =
      gv (c 0).1 (c 1).1 (fun k => (W k).eval x) ((c 0).2.1 + (c 0).2.2 * x)
        ((c 1).2.1 + (c 1).2.2 * x) := by
  delta ReedSolomon.foldPolynomials
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero]
  simp [ReedSolomon.foldRoundPolynomials, ReedSolomon.affineMultiplier, Fin.evens, Fin.odds,
    Fin.tail, gv]
  ring

theorem natDegree_foldPolynomials_const (c : Fin 2 → F × F × F) (w : Fin (2 ^ 2) → F) :
    (ReedSolomon.foldPolynomials 2 c (fun k => C (w k))).natDegree ≤ 2 := by
  delta ReedSolomon.foldPolynomials
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero,
    ReedSolomon.foldRoundPolynomials, ReedSolomon.affineMultiplier, Fin.evens, Fin.odds, Fin.tail]
  compute_degree

theorem three_roots {c0 c1 c2 x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : c0 + c1 * x + c2 * x ^ 2 = 0) (hy : c0 + c1 * y + c2 * y ^ 2 = 0)
    (hz : c0 + c1 * z + c2 * z ^ 2 = 0) : c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  have h1 : c1 + c2 * (x + y) = 0 := by
    have : (x - y) * (c1 + c2 * (x + y)) = 0 := by linear_combination hx - hy
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxy)
  have h2 : c1 + c2 * (x + z) = 0 := by
    have : (x - z) * (c1 + c2 * (x + z)) = 0 := by linear_combination hx - hz
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hxz)
  have h3 : c2 = 0 := by
    have : (y - z) * c2 = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hyz)
  have h4 : c1 = 0 := by linear_combination h1 - (x + y) * h3
  exact ⟨h3, h4, by linear_combination hx - x * h4 - x ^ 2 * h3⟩

variable [Fintype F] [DecidableEq F]

/-- The zero set of `k + m p + n p' + r p p'`. -/
def Q (k m n r : F) : Finset (F × F) :=
  univ.filter fun P => k + m * P.1 + n * P.2 + r * P.1 * P.2 = 0

theorem mem_Q {k m n r : F} {P : F × F} :
    P ∈ Q k m n r ↔ k + m * P.1 + n * P.2 + r * P.1 * P.2 = 0 := by
  simp [Q]

theorem Q_hyp {k m n r : F} (hr : r ≠ 0) (hD : k * r - m * n ≠ 0) :
    #(Q k m n r) = Fintype.card F - 1 := by
  have key : Q k m n r = (univ.erase (-n / r)).image fun p => (p, -(k + m * p) / (n + r * p)) := by
    ext ⟨p, p'⟩
    simp only [mem_Q, mem_image, mem_erase, mem_univ, and_true, Prod.mk.injEq]
    constructor
    · intro h
      have hn : n + r * p ≠ 0 := fun h0 => hD (by linear_combination r * h - (m + r * p') * h0)
      refine ⟨p, fun hp => hn ?_, rfl, ?_⟩
      · rw [hp]; field_simp; ring
      · rw [div_eq_iff hn]; linear_combination -h
    · rintro ⟨p0, hp0, rfl, rfl⟩
      have hn : n + r * p0 ≠ 0 := fun h0 => hp0 (by field_simp; linear_combination h0)
      have := mul_div_cancel₀ (-(k + m * p0)) hn
      linear_combination this
  rw [key, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_erase_of_mem (mem_univ _),
    card_univ]

theorem Q_line {k m n : F} (hn : n ≠ 0) : #(Q k m n 0) = Fintype.card F := by
  have key : Q k m n 0 = univ.image fun p => (p, -(k + m * p) / n) := by
    ext ⟨p, p'⟩
    simp only [mem_Q, mem_image, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨p, rfl, by rw [div_eq_iff hn]; linear_combination -h⟩
    · rintro ⟨p0, rfl, rfl⟩
      have := mul_div_cancel₀ (-(k + m * p0)) hn
      linear_combination this
  rw [key, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ]

theorem Q_swap (k m n r : F) : #(Q k m n r) = #(Q k n m r) := by
  refine card_equiv (Equiv.prodComm F F) fun P => ?_
  simp only [mem_Q, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  constructor <;> intro h <;> linear_combination h

theorem Q_pair {k m n r : F} (hr : r ≠ 0) (hD : k * r - m * n = 0) :
    2 * Fintype.card F - 1 ≤ #(Q k m n r) := by
  have h1 : (univ ×ˢ {-m / r} : Finset (F × F)) ∪ ({-n / r} ×ˢ univ) ⊆ Q k m n r := by
    intro P hP
    rw [mem_Q]
    rcases mem_union.mp hP with h | h
    · rw [mem_singleton.mp (mem_product.mp h).2]; field_simp; linear_combination hD
    · rw [mem_singleton.mp (mem_product.mp h).1]; field_simp; linear_combination hD
  have h2 : #((univ ×ˢ {-m / r} : Finset (F × F)) ∩ ({-n / r} ×ˢ univ)) ≤ 1 := by
    refine card_le_one.mpr fun a ha b hb => ?_
    simp only [mem_inter, mem_product, mem_singleton, mem_univ, true_and, and_true] at ha hb
    exact Prod.ext (ha.2.trans hb.2.symm) (ha.1.trans hb.1.symm)
  have h3 := card_union_add_card_inter (univ ×ˢ {-m / r} : Finset (F × F)) ({-n / r} ×ˢ univ)
  simp only [card_product, card_singleton, card_univ, mul_one, one_mul] at h3
  have := card_le_card h1
  omega

/-- On a hyperbola (`r ≠ 0`, `kr ≠ mn`) a line through three points at distinct parameters is
constant. -/
theorem hyp_line {k m n r a1 b1 a2 b2 x y z : F} (hr : r ≠ 0) (hD : k * r - m * n ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : (a1 + b1 * x, a2 + b2 * x) ∈ Q k m n r) (hy : (a1 + b1 * y, a2 + b2 * y) ∈ Q k m n r)
    (hz : (a1 + b1 * z, a2 + b2 * z) ∈ Q k m n r) : b1 = 0 ∧ b2 = 0 := by
  rw [mem_Q] at hx hy hz
  obtain ⟨h2, h1, h0⟩ := three_roots (c0 := k + m * a1 + n * a2 + r * a1 * a2)
    (c1 := m * b1 + n * b2 + r * (a1 * b2 + a2 * b1)) (c2 := r * b1 * b2) hxy hxz hyz
    (by linear_combination hx) (by linear_combination hy) (by linear_combination hz)
  have hb : b1 * b2 = 0 := by
    have : r * (b1 * b2) = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left hr
  rcases mul_eq_zero.mp hb with hb1 | hb2
  · refine ⟨hb1, by_contra fun hb2 => hD ?_⟩
    have : b2 * (n + r * a1) = 0 := by rw [hb1] at h1; linear_combination h1
    have h' := (mul_eq_zero.mp this).resolve_left hb2
    linear_combination r * h0 - (m + r * a2) * h'
  · refine ⟨by_contra fun hb1 => hD ?_, hb2⟩
    have : b1 * (m + r * a2) = 0 := by rw [hb2] at h1; linear_combination h1
    have h' := (mul_eq_zero.mp this).resolve_left hb1
    linear_combination r * h0 - (n + r * a1) * h'

theorem Q_fst_inj {k m n r : F} (hD : k * r - m * n ≠ 0) {P P' : F × F} (hP : P ∈ Q k m n r)
    (hP' : P' ∈ Q k m n r) (h : P.1 = P'.1) : P = P' := by
  rw [mem_Q] at hP hP'
  have hn : n + r * P.1 ≠ 0 := fun h0 => hD (by linear_combination r * hP - (m + r * P.2) * h0)
  refine Prod.ext h ?_
  have : (n + r * P.1) * (P.2 - P'.2) = 0 := by rw [← h] at hP'; linear_combination hP - hP'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hn)

/-- Base locus: a nondegenerate conic and a form not proportional to it share at most two
points. -/
theorem BL {k m n r k' m' n' r' : F} (hD : k * r - m * n ≠ 0)
    (hind : ¬ ∃ t : F, k' = t * k ∧ m' = t * m ∧ n' = t * n ∧ r' = t * r) :
    #(Q k m n r ∩ Q k' m' n' r') ≤ 2 := by
  by_contra hc
  obtain ⟨P1, h1, P2, h2, P3, h3, h12, h13, h23⟩ := two_lt_card.mp (not_le.mp hc)
  have poly : ∀ P ∈ Q k m n r ∩ Q k' m' n' r', (k' * n - n' * k) +
      (k' * r + m' * n - n' * m - r' * k) * P.1 + (m' * r - r' * m) * P.1 ^ 2 = 0 := by
    intro P hP
    obtain ⟨hP, hP'⟩ := mem_inter.mp hP
    rw [mem_Q] at hP hP'
    linear_combination (n + r * P.1) * hP' - (n' + r' * P.1) * hP
  have ne : ∀ P ∈ Q k m n r ∩ Q k' m' n' r', ∀ P' ∈ Q k m n r ∩ Q k' m' n' r', P ≠ P' →
      P.1 ≠ P'.1 := fun P hP P' hP' hne h =>
    hne (Q_fst_inj hD (mem_inter.mp hP).1 (mem_inter.mp hP').1 h)
  obtain ⟨c2, c1, c0⟩ := three_roots (ne _ h1 _ h2 h12) (ne _ h1 _ h3 h13) (ne _ h2 _ h3 h23)
    (poly _ h1) (poly _ h2) (poly _ h3)
  refine hind ⟨(k' * r - m' * n) / (k * r - m * n), ?_, ?_, ?_, ?_⟩ <;>
    rw [div_mul_eq_mul_div, eq_div_iff hD] <;> apply mul_left_cancel₀ hD
  · linear_combination m ^ 2 * n * c0 - k * m * n * c1 + k ^ 2 * n * c2
  · linear_combination m ^ 2 * r * c0 - k * m * r * c1 + k ^ 2 * r * c2
  · linear_combination -r * (k * r - 2 * m * n) * c0 - m * n ^ 2 * c1 + k * n ^ 2 * c2
  · linear_combination m * r ^ 2 * c0 - k * r ^ 2 * c1 + n * (2 * k * r - m * n) * c2

/-- The point at parameter `x` of the line `((α₁, β₁), (α₂, β₂))`. -/
def pt (ℓ : (F × F) × (F × F)) (x : F) : F × F := (ℓ.1.1 + ℓ.1.2 * x, ℓ.2.1 + ℓ.2.2 * x)

/-- A line is determined by its points at two distinct parameters. -/
def lineEquiv {y z : F} (h : y ≠ z) : ((F × F) × (F × F)) ≃ ((F × F) × (F × F)) where
  toFun ℓ := (pt ℓ y, pt ℓ z)
  invFun P := (((z * P.1.1 - y * P.2.1) / (z - y), (P.2.1 - P.1.1) / (z - y)),
    ((z * P.1.2 - y * P.2.2) / (z - y), (P.2.2 - P.1.2) / (z - y)))
  left_inv ℓ := by
    have : z - y ≠ 0 := sub_ne_zero.mpr h.symm
    obtain ⟨⟨a, b⟩, c, d⟩ := ℓ
    simp only [pt, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring
  right_inv P := by
    have : z - y ≠ 0 := sub_ne_zero.mpr h.symm
    obtain ⟨⟨a, b⟩, c, d⟩ := P
    simp only [pt, Prod.mk.injEq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp <;> ring

theorem card_line {y z : F} (h : y ≠ z) (U : Finset ((F × F) × (F × F))) :
    #(univ.filter fun ℓ => (pt ℓ y, pt ℓ z) ∈ U) = #U :=
  card_equiv (lineEquiv h) fun ℓ => by simp [lineEquiv]

theorem card_line_prod {y z : F} (h : y ≠ z) (S T : Finset (F × F)) :
    #(univ.filter fun ℓ => pt ℓ y ∈ S ∧ pt ℓ z ∈ T) = #S * #T := by
  rw [← card_product, ← card_line h (S ×ˢ T)]; simp [mem_product]

theorem card_line_le {y z : F} (h : y ≠ z) (U : Finset ((F × F) × (F × F)))
    (s : Finset ((F × F) × (F × F))) (hs : ∀ ℓ ∈ s, (pt ℓ y, pt ℓ z) ∈ U) : #s ≤ #U := by
  calc #s ≤ #(univ.filter fun ℓ => (pt ℓ y, pt ℓ z) ∈ U) :=
        card_le_card fun ℓ hℓ => mem_filter.mpr ⟨mem_univ _, hs ℓ hℓ⟩
    _ = #U := card_line h U

theorem ie3 {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #(A ∪ B ∪ C) + #(A ∩ B) + #(A ∩ C) + #(B ∩ C) = #A + #B + #C + #(A ∩ B ∩ C) := by
  have h1 := card_union_add_card_inter (A ∪ B) C
  have h2 := card_union_add_card_inter A B
  have h3 := card_union_add_card_inter (A ∩ C) (B ∩ C)
  rw [union_inter_distrib_right] at h1
  rw [show A ∩ C ∩ (B ∩ C) = A ∩ B ∩ C by ext; simp only [mem_inter]; tauto] at h3
  omega

section PerTheta

variable (x0 x1 x2 : F) (Za Zb Zc : Finset (F × F))

/-- The three witness events at a fixed `θ`: the fold of row `w` matches at the other points. -/
def A0 : Finset ((F × F) × (F × F)) := univ.filter fun ℓ => pt ℓ x1 ∈ Za ∧ pt ℓ x2 ∈ Zb
def A1 : Finset ((F × F) × (F × F)) := univ.filter fun ℓ => pt ℓ x0 ∈ Za ∧ pt ℓ x2 ∈ Zc
def A2 : Finset ((F × F) × (F × F)) := univ.filter fun ℓ => pt ℓ x0 ∈ Zb ∧ pt ℓ x1 ∈ Zc

/-- `Z` contains no line through three points at the parameters `x0, x1, x2` except constants. -/
def Rigid (Z : Finset (F × F)) : Prop :=
  ∀ ℓ, pt ℓ x0 ∈ Z → pt ℓ x1 ∈ Z → pt ℓ x2 ∈ Z → pt ℓ x0 = pt ℓ x1 ∧ pt ℓ x2 = pt ℓ x1

variable {x0 x1 x2}

theorem rigid_Q {k m n r : F} (hr : r ≠ 0) (hD : k * r - m * n ≠ 0) (h01 : x0 ≠ x1)
    (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) : Rigid x0 x1 x2 (Q k m n r) := by
  intro ℓ h0 h1 h2
  obtain ⟨hb1, hb2⟩ := hyp_line hr hD h01 h02 h12 h0 h1 h2
  simp [pt, hb1, hb2]

variable {Za Zb Zc}

theorem inter01_le (h02 : x0 ≠ x2) : #(A0 x1 x2 Za Zb ∩ A1 x0 x2 Za Zc) ≤ #(Zb ∩ Zc) * #Za := by
  rw [← card_product]
  refine card_line_le h02.symm _ _ fun ℓ hℓ => ?_
  simp only [A0, A1, mem_inter, mem_filter, mem_univ, true_and] at hℓ
  simp [hℓ]

theorem inter02_le (h01 : x0 ≠ x1) : #(A0 x1 x2 Za Zb ∩ A2 x0 x1 Zb Zc) ≤ #(Za ∩ Zc) * #Zb := by
  rw [← card_product]
  refine card_line_le h01.symm _ _ fun ℓ hℓ => ?_
  simp only [A0, A2, mem_inter, mem_filter, mem_univ, true_and] at hℓ
  simp [hℓ]

theorem inter12_le (h01 : x0 ≠ x1) : #(A1 x0 x2 Za Zc ∩ A2 x0 x1 Zb Zc) ≤ #(Za ∩ Zb) * #Zc := by
  rw [← card_product]
  refine card_line_le h01 _ _ fun ℓ hℓ => ?_
  simp only [A1, A2, mem_inter, mem_filter, mem_univ, true_and] at hℓ
  simp [hℓ]

theorem diag_le {Y : Finset (F × F)} {y z : F} (h : y ≠ z) (s : Finset ((F × F) × (F × F)))
    (hs : ∀ ℓ ∈ s, pt ℓ y ∈ Y ∧ pt ℓ z = pt ℓ y) : #s ≤ #Y := by
  refine (card_line_le h (Y.image fun P => (P, P)) s fun ℓ hℓ => ?_).trans card_image_le
  exact mem_image.mpr ⟨_, (hs ℓ hℓ).1, by rw [(hs ℓ hℓ).2]⟩

theorem inter01_rigid (h02 : x0 ≠ x2) (hR : Rigid x0 x1 x2 Za) (hY : Zb ∩ Zc ⊆ Za) :
    #(A0 x1 x2 Za Zb ∩ A1 x0 x2 Za Zc) ≤ #(Zb ∩ Zc) := by
  refine diag_le h02.symm _ fun ℓ hℓ => ?_
  simp only [A0, A1, mem_inter, mem_filter, mem_univ, true_and] at hℓ
  have h2 : pt ℓ x2 ∈ Zb ∩ Zc := mem_inter.mpr ⟨hℓ.1.2, hℓ.2.2⟩
  obtain ⟨e1, e2⟩ := hR ℓ hℓ.2.1 hℓ.1.1 (hY h2)
  exact ⟨h2, e1.trans e2.symm⟩

theorem inter02_rigid (h01 : x0 ≠ x1) (hR : Rigid x0 x1 x2 Zb) (hY : Za ∩ Zc ⊆ Zb) :
    #(A0 x1 x2 Za Zb ∩ A2 x0 x1 Zb Zc) ≤ #(Za ∩ Zc) := by
  refine diag_le h01.symm _ fun ℓ hℓ => ?_
  simp only [A0, A2, mem_inter, mem_filter, mem_univ, true_and] at hℓ
  have h1 : pt ℓ x1 ∈ Za ∩ Zc := mem_inter.mpr ⟨hℓ.1.1, hℓ.2.2⟩
  obtain ⟨e1, -⟩ := hR ℓ hℓ.2.1 (hY h1) hℓ.1.2
  exact ⟨h1, e1⟩

theorem inter12_rigid (h01 : x0 ≠ x1) (hR : Rigid x0 x1 x2 Zc) (hY : Za ∩ Zb ⊆ Zc) :
    #(A1 x0 x2 Za Zc ∩ A2 x0 x1 Zb Zc) ≤ #(Za ∩ Zb) := by
  refine diag_le h01 _ fun ℓ hℓ => ?_
  simp only [A1, A2, mem_inter, mem_filter, mem_univ, true_and] at hℓ
  have h0 : pt ℓ x0 ∈ Za ∩ Zb := mem_inter.mpr ⟨hℓ.1.1, hℓ.2.1⟩
  obtain ⟨e1, -⟩ := hR ℓ (hY h0) hℓ.2.2 hℓ.1.2
  exact ⟨h0, e1.symm⟩

end PerTheta

section Edge

variable {t1 t2 : F} {E E' : Fin 4 → F}

/-- `ρ`: the `p p'` coefficient of the fold of `E` at `θ = (t1, t2)`. -/
def rr (t1 t2 : F) (E : Fin 4 → F) : F := E 0 + t1 * E 1 + t2 * E 2 + t1 * t2 * E 3

/-- The determinant of the table `E`. -/
def dt (E : Fin 4 → F) : F := E 0 * E 3 - E 1 * E 2

/-- The zero set, at `θ = (t1, t2)`, of the fold of the constant table `E`. -/
def Zs (t1 t2 : F) (E : Fin 4 → F) : Finset (F × F) :=
  Q (E 3) (E 2 + t1 * E 3) (E 1 + t2 * E 3) (rr t1 t2 E)

/-- `E` folds to a nonzero constant at `θ`. -/
def Emp (t1 t2 : F) (E : Fin 4 → F) : Prop :=
  E 2 + t1 * E 3 = 0 ∧ E 1 + t2 * E 3 = 0 ∧ rr t1 t2 E = 0

theorem mem_Zs {P : F × F} : P ∈ Zs t1 t2 E ↔ gv t1 t2 E P.1 P.2 = 0 := by
  rw [Zs, mem_Q]; unfold gv rr; constructor <;> intro h <;> linear_combination h

theorem dt_eq (t1 t2 : F) (E : Fin 4 → F) :
    E 3 * rr t1 t2 E - (E 2 + t1 * E 3) * (E 1 + t2 * E 3) = dt E := by
  unfold rr dt; ring

theorem Zs_congr (h : ∀ p p', gv t1 t2 E p p' = 0 ↔ gv t1 t2 E' p p' = 0) :
    Zs t1 t2 E = Zs t1 t2 E' := by
  ext P; rw [mem_Zs, mem_Zs, h]

theorem Zs_smul {s : F} (hs : s ≠ 0) : Zs t1 t2 (s • E) = Zs t1 t2 E :=
  Zs_congr fun p p' => by
    rw [show gv t1 t2 (s • E) p p' = s * gv t1 t2 E p p' by unfold gv; simp; ring]
    exact mul_eq_zero_iff_left hs

theorem Zs_zero : Zs t1 t2 (0 : Fin 4 → F) = univ := by
  ext P; simp [mem_Zs, gv]

theorem gv_sub (A B : Fin 4 → F) (p p' : F) :
    gv t1 t2 (A - B) p p' = gv t1 t2 A p p' - gv t1 t2 B p p' := by
  unfold gv; simp only [Pi.sub_apply]; ring

/-- Cocycle: the fold is linear in the table. -/
theorem Zs_lin (A B C : Fin 4 → F) (s t : F) (h : ∀ i, C i = s * A i + t * B i) :
    Zs t1 t2 A ∩ Zs t1 t2 B ⊆ Zs t1 t2 C := by
  intro P hP
  rw [mem_inter, mem_Zs, mem_Zs] at hP
  rw [mem_Zs, show gv t1 t2 C P.1 P.2 = s * gv t1 t2 A P.1 P.2 + t * gv t1 t2 B P.1 P.2 by
    unfold gv; rw [h 0, h 1, h 2, h 3]; ring, hP.1, hP.2]
  ring

theorem Zs_hyp (hr : rr t1 t2 E ≠ 0) (hd : dt E ≠ 0) : #(Zs t1 t2 E) = Fintype.card F - 1 :=
  Q_hyp hr (by rwa [dt_eq])

theorem rigid_Zs {x0 x1 x2 : F} (hr : rr t1 t2 E ≠ 0) (hd : dt E ≠ 0) (h01 : x0 ≠ x1)
    (h02 : x0 ≠ x2) (h12 : x1 ≠ x2) : Rigid x0 x1 x2 (Zs t1 t2 E) :=
  rigid_Q hr (by rwa [dt_eq]) h01 h02 h12

theorem Zs_pair (hr : rr t1 t2 E ≠ 0) (hd : dt E = 0) : 2 * Fintype.card F - 1 ≤ #(Zs t1 t2 E) :=
  Q_pair hr (by rwa [dt_eq])

theorem Zs_line (hr : rr t1 t2 E = 0) (hmn : E 2 + t1 * E 3 ≠ 0 ∨ E 1 + t2 * E 3 ≠ 0) :
    #(Zs t1 t2 E) = Fintype.card F := by
  rw [Zs, hr]
  rcases hmn with h | h
  · rw [Q_swap]; exact Q_line h
  · exact Q_line h

theorem emp_dt (h : Emp t1 t2 E) : dt E = 0 := by
  rw [← dt_eq t1 t2 E, h.1, h.2.1, h.2.2]; ring

/-- Edge types at a fixed `θ`. -/
theorem edge_type (t1 t2 : F) (E : Fin 4 → F) :
    (rr t1 t2 E ≠ 0 ∧ dt E ≠ 0) ∨ Fintype.card F ≤ #(Zs t1 t2 E) ∨ Emp t1 t2 E := by
  by_cases hr : rr t1 t2 E = 0
  · by_cases hmn : E 2 + t1 * E 3 ≠ 0 ∨ E 1 + t2 * E 3 ≠ 0
    · exact Or.inr (Or.inl (Zs_line hr hmn).ge)
    · push Not at hmn; exact Or.inr (Or.inr ⟨hmn.1, hmn.2, hr⟩)
  · by_cases hd : dt E = 0
    · have := Zs_pair hr hd
      have : 1 ≤ Fintype.card F := Fintype.card_pos
      exact Or.inr (Or.inl (by omega))
    · exact Or.inl ⟨hr, hd⟩

/-- A table of rank two has at least `q - 1` zeros at every `θ`. -/
theorem Zs_rank2 (hd : dt E ≠ 0) (t1 t2 : F) : Fintype.card F - 1 ≤ #(Zs t1 t2 E) := by
  rcases edge_type t1 t2 E with h | h | h
  · exact (Zs_hyp h.1 h.2).ge
  · omega
  · exact absurd (emp_dt h) hd

/-- Away from empty `θ`, a nonzero table has at least `q - 1` zeros. -/
theorem Zs_nonemp (h : ¬ Emp t1 t2 E) : Fintype.card F - 1 ≤ #(Zs t1 t2 E) := by
  rcases edge_type t1 t2 E with h' | h' | h'
  · exact (Zs_hyp h'.1 h'.2).ge
  · omega
  · exact absurd h' h

theorem forms_eq {s : F} (h3 : E' 3 = s * E 3) (h2 : E' 2 + t1 * E' 3 = s * (E 2 + t1 * E 3))
    (h1 : E' 1 + t2 * E' 3 = s * (E 1 + t2 * E 3)) (h0 : rr t1 t2 E' = s * rr t1 t2 E) :
    E' = s • E := by
  unfold rr at h0
  funext i; fin_cases i <;> simp
  · linear_combination h0 - t1 * h1 - t2 * h2 + t1 * t2 * h3
  · linear_combination h1 - t2 * h3
  · linear_combination h2 - t1 * h3
  · linear_combination h3

/-- Two non-proportional tables, one of rank two, have at most two common zeros at any `θ`. -/
theorem Zs_BL (hd : dt E ≠ 0) (hind : ∀ s : F, E' ≠ s • E) (t1 t2 : F) :
    #(Zs t1 t2 E ∩ Zs t1 t2 E') ≤ 2 :=
  BL (by rwa [dt_eq]) fun ⟨s, h3, h2, h1, h0⟩ => hind s (forms_eq h3 h2 h1 h0)

end Edge

section ThetaCount

/-- `ρ` vanishes on at most `2q` values of `θ` for a nonzero table, `q` for rank two. -/
theorem card_rr_zero (E : Fin 4 → F) (hE : E ≠ 0) :
    #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) ≤
      Fintype.card F + (if dt E = 0 then Fintype.card F else 0) := by
  set bad := univ.filter fun t : F => E 2 + t * E 3 = 0 ∧ E 0 + t * E 1 = 0
  have hbad : #bad ≤ if dt E = 0 then 1 else 0 := by
    split_ifs with hd
    · refine card_le_one.mpr fun a ha b hb => by_contra fun hab => hE ?_
      simp only [bad, mem_filter, mem_univ, true_and] at ha hb
      have e3 : E 3 = 0 := (mul_eq_zero.mp (show (a - b) * E 3 = 0 by
        linear_combination ha.1 - hb.1)).resolve_left (sub_ne_zero.mpr hab)
      have e1 : E 1 = 0 := (mul_eq_zero.mp (show (a - b) * E 1 = 0 by
        linear_combination ha.2 - hb.2)).resolve_left (sub_ne_zero.mpr hab)
      funext i; fin_cases i <;> simp
      · linear_combination ha.2 - a * e1
      · exact e1
      · linear_combination ha.1 - a * e3
      · exact e3
    · refine Nat.le_zero.mpr (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun a _ h => hd ?_))
      unfold dt; linear_combination E 3 * h.2 - E 1 * h.1
  have hsub : (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) ⊆
      univ.image (fun t => (t, -(E 0 + t * E 1) / (E 2 + t * E 3))) ∪ bad ×ˢ (univ : Finset F) := by
    rintro ⟨a, b⟩ h
    replace h : E 0 + a * E 1 + b * E 2 + a * b * E 3 = 0 := (mem_filter.mp h).2
    by_cases ha : E 2 + a * E 3 = 0
    · refine mem_union_right _ (mem_product.mpr ⟨?_, mem_univ _⟩)
      simp only [bad, mem_filter, mem_univ, true_and]
      exact ⟨ha, by linear_combination h - b * ha⟩
    · refine mem_union_left _ (mem_image.mpr ⟨a, mem_univ _, ?_⟩)
      simp only [Prod.mk.injEq, true_and]
      rw [div_eq_iff ha]; linear_combination -h
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_product, card_univ]
  refine add_le_add card_image_le ?_
  split_ifs at hbad ⊢ <;> nlinarith

open Classical in
/-- A nonzero table folds to a nonzero constant for at most one `θ`. -/
theorem card_emp (E : Fin 4 → F) (hE : E ≠ 0) :
    #(univ.filter fun θ : F × F => Emp θ.1 θ.2 E) ≤ 1 := by
  refine card_le_one.mpr fun θ hθ θ' hθ' => ?_
  have ha : Emp θ.1 θ.2 E := (mem_filter.mp hθ).2
  have hc : Emp θ'.1 θ'.2 E := (mem_filter.mp hθ').2
  unfold Emp rr at ha hc
  by_cases e3 : E 3 = 0
  · refine absurd ?_ hE
    have e2 : E 2 = 0 := by linear_combination ha.1 - θ.1 * e3
    have e1 : E 1 = 0 := by linear_combination ha.2.1 - θ.2 * e3
    funext i; fin_cases i <;> simp
    · linear_combination ha.2.2 - θ.1 * e1 - θ.2 * e2 - θ.1 * θ.2 * e3
    · exact e1
    · exact e2
    · exact e3
  · have h1 : (θ.1 - θ'.1) * E 3 = 0 := by linear_combination ha.1 - hc.1
    have h2 : (θ.2 - θ'.2) * E 3 = 0 := by linear_combination ha.2.1 - hc.2.1
    exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right e3))
      (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right e3))

/-- Sum over `θ` of a count that is at least `B` off a set of at most `s` values. -/
theorem sum_helper (f : F × F → ℕ) (S : Finset (F × F)) (s B L : ℤ) (hS : (#S : ℤ) ≤ s)
    (hLB : L ≤ B) (h1 : ∀ θ ∉ S, B ≤ f θ) (h2 : ∀ θ ∈ S, L ≤ f θ) :
    ((Fintype.card F : ℤ) ^ 2 - s) * B + s * L ≤ ∑ θ, (f θ : ℤ) := by
  rw [← sum_add_sum_compl S]
  have e1 : (#S : ℤ) * L ≤ ∑ θ ∈ S, (f θ : ℤ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h2
  have e2 : (#Sᶜ : ℤ) * B ≤ ∑ θ ∈ Sᶜ, (f θ : ℤ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun θ h => h1 θ (mem_compl.mp h)
  have e3 : (#Sᶜ : ℤ) = (Fintype.card F : ℤ) ^ 2 - #S := by
    have := card_le_univ S
    rw [card_compl, Nat.cast_sub this, Fintype.card_prod]; push_cast; ring
  rw [e3] at e2
  nlinarith

end ThetaCount
section Bridge

/-- Challenges for two rounds as a `θ` and a line. -/
def chEquiv : (Fin 2 → F × F × F) ≃ (F × F) × ((F × F) × (F × F)) where
  toFun c := (((c 0).1, (c 1).1), (((c 0).2.1, (c 0).2.2), ((c 1).2.1, (c 1).2.2)))
  invFun p := ![(p.1.1, p.2.1.1, p.2.1.2), (p.1.2, p.2.2.1, p.2.2.2)]
  left_inv c := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem card_sigma_filter {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (T : A → Finset B) :
    #(univ.filter fun p : A × B => p.2 ∈ T p.1) = ∑ a, #(T a) := by
  rw [card_filter, Fintype.sum_prod_type]
  simp

theorem card_challenges : Fintype.card (Fin 2 → F × F × F) =
    Fintype.card F ^ 6 := by
  simp [Fintype.card_prod]; ring

theorem foldWords_eq {ι : Type*} (domain : ι ↪ F) (c : Fin 2 → F × F × F)
    (f : Fin (2 ^ 2) → ι → F) (i : ι) :
    ReedSolomon.foldWords domain 2 c f i =
      gv (chEquiv c).1.1 (chEquiv c).1.2 (fun k => f k i) (pt (chEquiv c).2 (domain i)).1
        (pt (chEquiv c).2 (domain i)).2 :=
  foldWords_two domain c f i

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rows of a family at the point `e j`, as a constant table. -/
def rowT (f : Fin (2 ^ 2) → ι → F) (i : ι) : Fin 4 → F := fun k => f k i

section PartIII

/-- The table `(0, 1, 1, 0)`. -/
def B0 : Fin 4 → F := ![0, 1, 1, 0]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The lower-bound family: rows `0, x^(d+1), x^(d+1), 0`. -/
def famB (domain : ι ↪ F) (d : ℕ) : Fin (2 ^ 2) → ι → F := fun k i => B0 k * domain i ^ (d + 1)

theorem gv_B0 (t1 t2 p p' : F) : gv t1 t2 B0 p p' = p + p' + (t1 + t2) * p * p' := by
  simp [gv, B0]; ring

/-- Part III: with at most one zero of the fold among the points, the family is exceptional. -/
theorem exc_B (domain : ι ↪ F) (d : ℕ) (hn : Fintype.card ι = d + 3) (c : Fin 2 → F × F × F)
    (h : #(univ.filter fun i => pt (chEquiv c).2 (domain i) ∈
      Zs (chEquiv c).1.1 (chEquiv c).1.2 B0) ≤ 1) :
    ReedSolomon.IsFoldingExceptional domain d (d + 1) 2 c (famB domain d) := by
  set θ := (chEquiv c).1
  set ℓ := (chEquiv c).2
  have hfw : ∀ i, ReedSolomon.foldWords domain 2 c (famB domain d) i =
      domain i ^ (d + 1) * gv θ.1 θ.2 B0 (pt ℓ (domain i)).1 (pt ℓ (domain i)).2 := fun i => by
    rw [foldWords_eq]; simp only [gv, famB]; ring
  have inj : Set.InjOn domain ↑(univ : Finset ι) := domain.injective.injOn
  set P := Lagrange.interpolate univ domain fun i => ReedSolomon.foldWords domain 2 c (famB domain d) i
  have hPe : ∀ i, P.eval (domain i) = ReedSolomon.foldWords domain 2 c (famB domain d) i :=
    fun i => Lagrange.eval_interpolate_at_node _ inj (mem_univ i)
  refine ⟨P, ?_, univ, fun i _ => hPe i, by rw [card_univ, hn], ?_⟩
  · have := Lagrange.degree_interpolate_lt
      (fun i => ReedSolomon.foldWords domain 2 c (famB domain d) i) inj
    rw [card_univ, hn] at this
    exact Order.le_of_lt_succ this
  rintro ⟨W, hWdeg, hWP, hloss⟩
  set K := univ.filter fun i => ∀ k, (W k).eval (domain i) = famB domain d k i
  have hK : d + 1 ≤ #K := by
    have h1 : #K + #(univ.filter fun i => ¬ ∀ k, (W k).eval (domain i) = famB domain d k i) =
        #(univ : Finset ι) := card_filter_add_card_filter_not _
    have h2 : #(univ.filter fun i => ¬ ∀ k, (W k).eval (domain i) = famB domain d k i) =
        #(univ.filter fun i => ∃ k, (W k).eval (domain i) ≠ famB domain d k i) := by
      simp only [not_forall]
    rw [card_univ, hn] at h1
    omega
  have hz : ∀ p : F[X], p.degree ≤ d → (∀ i ∈ K, p.eval (domain i) = 0) → p = 0 :=
    fun p hp h => eq_zero_of_degree_lt_of_eval_finset_eq_zero (K.map domain)
      (lt_of_le_of_lt hp (by rw [card_map]; exact_mod_cast (by omega : d < #K)))
      fun y hy => by obtain ⟨i, hi, rfl⟩ := mem_map.mp hy; exact h i hi
  have hKv : ∀ i ∈ K, ∀ k, (W k).eval (domain i) = famB domain d k i :=
    fun i hi => (mem_filter.mp hi).2
  have hW0 : W 0 = 0 := hz _ (hWdeg 0) fun i hi => by rw [hKv i hi 0]; simp [famB, B0]
  have hW3 : W 3 = 0 := hz _ (hWdeg 3) fun i hi => by rw [hKv i hi 3]; simp [famB, B0]
  have hW2 : W 2 = W 1 := sub_eq_zero.mp (hz _ ((degree_sub_le _ _).trans
    (max_le (hWdeg 2) (hWdeg 1))) fun i hi => by
      rw [eval_sub, hKv i hi 2, hKv i hi 1]; simp [famB, B0])
  have hroot : ∀ i, pt ℓ (domain i) ∉ Zs θ.1 θ.2 B0 →
      (W 1 - X ^ (d + 1)).eval (domain i) = 0 := fun i hi => by
    rw [mem_Zs] at hi
    have e1 := hPe i
    rw [← hWP, eval_foldPolynomials_two, hfw] at e1
    have e2 : gv (c 0).1 (c 1).1 (fun k => (W k).eval (domain i)) ((c 0).2.1 + (c 0).2.2 * domain i)
        ((c 1).2.1 + (c 1).2.2 * domain i) =
        (W 1).eval (domain i) * gv θ.1 θ.2 B0 (pt ℓ (domain i)).1 (pt ℓ (domain i)).2 := by
      simp only [gv, B0, hW0, hW3, hW2, eval_zero]; simp [θ, ℓ, chEquiv, pt]; ring
    rw [e2] at e1
    rw [eval_sub, eval_pow, eval_X, sub_eq_zero]
    exact mul_right_cancel₀ hi e1
  set T := univ.filter fun i => pt ℓ (domain i) ∉ Zs θ.1 θ.2 B0
  have hT : d + 2 ≤ #T := by
    have h1 : #(univ.filter fun i => pt ℓ (domain i) ∈ Zs θ.1 θ.2 B0) + #T = #(univ : Finset ι) :=
      card_filter_add_card_filter_not _
    rw [card_univ, hn] at h1
    omega
  have hR : W 1 - X ^ (d + 1) = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero (T.map domain)
    (by
      rw [card_map]
      refine lt_of_le_of_lt ((degree_sub_le _ _).trans (max_le ((hWdeg 1).trans ?_)
        (degree_X_pow_le _))) ?_
      · exact_mod_cast (by omega : d ≤ d + 1)
      · exact_mod_cast (by omega : d + 1 < #T))
    fun y hy => by obtain ⟨i, hi, rfl⟩ := mem_map.mp hy; exact hroot i (mem_filter.mp hi).2
  have hd := hWdeg 1
  rw [sub_eq_zero.mp hR, degree_X_pow] at hd
  have : d + 1 ≤ d := by exact_mod_cast hd
  omega

end PartIII

section CountIII

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (domain : ι ↪ F)

/-- Lines through at least two zeros of the fold of `B0` at `θ`. -/
def Tb (θ : F × F) : Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => 1 < #(univ.filter fun i => pt ℓ (domain i) ∈ Zs θ.1 θ.2 B0)

theorem pt_ne (ℓ : (F × F) × (F × F)) {x y : F} (hxy : x ≠ y) (hnc : ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)) :
    pt ℓ x ≠ pt ℓ y := by
  intro h
  simp only [pt, Prod.mk.injEq] at h
  refine hnc ⟨?_, ?_⟩
  · have : ℓ.1.2 * (x - y) = 0 := by linear_combination h.1
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hxy)
  · have : ℓ.2.2 * (x - y) = 0 := by linear_combination h.2
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hxy)

theorem Tb_hyp (θ : F × F) (hr : θ.1 + θ.2 ≠ 0) :
    #(Tb domain θ) ≤ (Fintype.card F - 1) + (Fintype.card ι).choose 2 *
      ((Fintype.card F - 1) * (Fintype.card F - 1) - (Fintype.card F - 1)) := by
  set Z := Zs θ.1 θ.2 B0
  have hZ : #Z = Fintype.card F - 1 :=
    Zs_hyp (by simpa [rr, B0] using hr) (by simp [dt, B0])
  have hsub : Tb domain θ ⊆ Z.image (fun P => ((P.1, 0), (P.2, 0))) ∪
      (powersetCard 2 univ).biUnion fun s => univ.filter fun ℓ : (F × F) × (F × F) =>
        ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0) ∧ ∀ i ∈ s, pt ℓ (domain i) ∈ Z := by
    intro ℓ hℓ
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (mem_filter.mp hℓ).2
    simp only [mem_filter, mem_univ, true_and] at hi hj
    by_cases hc : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
    · refine mem_union_left _ (mem_image.mpr ⟨pt ℓ (domain i), hi, ?_⟩)
      obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
      obtain ⟨h1, h2⟩ := hc
      simp only at h1 h2
      subst h1 h2
      simp [pt]
    · refine mem_union_right _ (mem_biUnion.mpr ⟨{i, j},
        mem_powersetCard.mpr ⟨subset_univ _, card_pair hij⟩, mem_filter.mpr ⟨mem_univ _, hc, ?_⟩⟩)
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact hi
      · rw [mem_singleton.mp hk]; exact hj
  refine (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (card_image_le.trans hZ.le) (card_biUnion_le.trans ?_)))
  calc ∑ s ∈ powersetCard 2 univ, #(univ.filter fun ℓ : (F × F) × (F × F) =>
          ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0) ∧ ∀ i ∈ s, pt ℓ (domain i) ∈ Z)
      ≤ ∑ s ∈ powersetCard 2 (univ : Finset ι), #Z.offDiag := sum_le_sum fun s hs => by
        obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hs).2
        refine card_line_le (domain.injective.ne hij) _ _ fun ℓ hℓ => ?_
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
          forall_eq] at hℓ
        exact mem_offDiag.mpr ⟨hℓ.2.1, hℓ.2.2, pt_ne ℓ (domain.injective.ne hij) hℓ.1⟩
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, smul_eq_mul, offDiag_card, hZ]

theorem Tb_zero (θ : F × F) (hr : θ.1 + θ.2 = 0) :
    #(Tb domain θ) ≤ Fintype.card F * Fintype.card F := by
  have hsub : Tb domain θ ⊆ univ.image fun P : F × F => ((P.1, P.2), (-P.1, -P.2)) := by
    intro ℓ hℓ
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (mem_filter.mp hℓ).2
    simp only [mem_filter, mem_univ, true_and, mem_Zs, gv_B0, pt] at hi hj
    have hx : domain i - domain j ≠ 0 := sub_ne_zero.mpr (domain.injective.ne hij)
    have hb : ℓ.1.2 + ℓ.2.2 = 0 := by
      have : (ℓ.1.2 + ℓ.2.2) * (domain i - domain j) = 0 := by
        have e : ∀ u v : F, (θ.1 + θ.2) * u * v = 0 := fun u v => by rw [hr]; ring
        linear_combination hi - hj - e (ℓ.1.1 + ℓ.1.2 * domain i) (ℓ.2.1 + ℓ.2.2 * domain i) +
          e (ℓ.1.1 + ℓ.1.2 * domain j) (ℓ.2.1 + ℓ.2.2 * domain j)
      exact (mul_eq_zero.mp this).resolve_right hx
    have ha : ℓ.1.1 + ℓ.2.1 = 0 := by
      have e : (θ.1 + θ.2) * (ℓ.1.1 + ℓ.1.2 * domain i) * (ℓ.2.1 + ℓ.2.2 * domain i) = 0 := by
        rw [hr]; ring
      linear_combination hi - e - domain i * hb
    refine mem_image.mpr ⟨ℓ.1, mem_univ _, ?_⟩
    obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
    simp only [Prod.mk.injEq, true_and] at ha hb ⊢
    exact ⟨by linear_combination -ha, by linear_combination -hb⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_prod]

theorem card_S0 : #(univ.filter fun θ : F × F => θ.1 + θ.2 = 0) = Fintype.card F := by
  rw [show (univ.filter fun θ : F × F => θ.1 + θ.2 = 0) = univ.image fun t => (t, -t) by
    ext θ
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨θ.1, Prod.ext rfl (by simp only; linear_combination -h)⟩
    · rintro ⟨t, rfl⟩; simp]
  rw [card_image_of_injective _ fun a b h => (Prod.mk.inj h).1, card_univ]

theorem sum_upper (g : F × F → ℕ) (S : Finset (F × F)) (hS : #S = Fintype.card F) (M L : ℕ)
    (h1 : ∀ θ ∉ S, g θ ≤ M) (h2 : ∀ θ ∈ S, g θ ≤ L) :
    ∑ θ, g θ ≤ (Fintype.card F * Fintype.card F - Fintype.card F) * M + Fintype.card F * L := by
  rw [← sum_add_sum_compl S]
  have e1 : ∑ θ ∈ S, g θ ≤ #S * L := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum h2
  have e2 : ∑ θ ∈ Sᶜ, g θ ≤ #Sᶜ * M := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun θ h => h1 θ (mem_compl.mp h)
  rw [card_compl, Fintype.card_prod, hS] at e2
  rw [hS] at e1
  omega

open Classical in
/-- Part III count: at most `G` challenges are not exceptional. -/
theorem card_not_excB (d : ℕ) (hn : Fintype.card ι = d + 3) :
    #{c : Fin 2 → F × F × F | ¬ ReedSolomon.IsFoldingExceptional domain d (d + 1) 2 c
      (famB domain d)} ≤
      (Fintype.card F * Fintype.card F - Fintype.card F) * ((Fintype.card F - 1) +
        (Fintype.card ι).choose 2 * ((Fintype.card F - 1) * (Fintype.card F - 1) -
          (Fintype.card F - 1))) + Fintype.card F * (Fintype.card F * Fintype.card F) := by
  refine (card_le_card (t := univ.filter fun c : Fin 2 → F × F × F =>
    (chEquiv c).2 ∈ Tb domain (chEquiv c).1) fun c hc => ?_).trans ?_
  · simp only [mem_filter, mem_univ, true_and] at hc ⊢
    by_contra hb
    exact hc (exc_B domain d hn c (by simpa [Tb] using hb))
  · rw [card_equiv chEquiv (t := univ.filter fun p : (F × F) × ((F × F) × (F × F)) =>
      p.2 ∈ Tb domain p.1) fun c => by simp, card_sigma_filter]
    exact sum_upper _ _ card_S0 _ _ (fun θ h => Tb_hyp domain θ (by simpa using h))
      fun θ h => Tb_zero domain θ (by simpa using h)

end CountIII
section Final
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ι : Type*} [Fintype ι]
theorem lower (domain : ι ↪ F) (d : ℕ) (hn : Fintype.card ι = d + 3) :
    ENNReal.ofReal (1 - ((Fintype.card F : ℝ) ^ 3 +
      (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 +
      (Fintype.card F : ℝ) * ((d + 3).choose 2 : ℕ) * ((Fintype.card F : ℝ) - 1) ^ 2 *
        ((Fintype.card F : ℝ) - 2)) / (Fintype.card F : ℝ) ^ 6) ≤
      ReedSolomon.foldingMcaError domain 2 d (d + 1) := by
  classical
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hnot := card_not_excB domain d hn
  have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 → F × F × F)))
    fun c => ReedSolomon.IsFoldingExceptional domain d (d + 1) 2 c (famB domain d)
  rw [card_univ, card_challenges] at htot
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (ReedSolomon.le_foldingMcaError domain 2 d (d + 1) (famB domain d))
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 6 := by positivity
  rw [show 3 * 2 = 6 from rfl, le_div_iff₀ hq0, sub_mul, div_mul_cancel₀ _ hq0.ne', one_mul]
  rw [hn] at hnot
  have e1 : Fintype.card F ≤ Fintype.card F * Fintype.card F := Nat.le_mul_self _
  have e2 : Fintype.card F - 1 ≤ (Fintype.card F - 1) * (Fintype.card F - 1) := Nat.le_mul_self _
  have hnot' := (Nat.cast_le (α := ℝ)).mpr hnot
  have htot' := congrArg (Nat.cast (R := ℝ)) htot
  push_cast [Nat.cast_sub e1, Nat.cast_sub e2, Nat.cast_sub hq1] at hnot' htot'
  nlinarith
end Final

end Bridge

section GvLinear

theorem gv_add (t1 t2 : F) (A B : Fin 4 → F) (p p' : F) :
    gv t1 t2 (A + B) p p' = gv t1 t2 A p p' + gv t1 t2 B p p' := by
  unfold gv; simp only [Pi.add_apply]; ring

theorem gv_smul (t1 t2 : F) (s : F) (A : Fin 4 → F) (p p' : F) :
    gv t1 t2 (s • A) p p' = s * gv t1 t2 A p p' := by
  unfold gv; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem gv_zero (t1 t2 : F) (p p' : F) : gv t1 t2 (0 : Fin 4 → F) p p' = 0 := by
  unfold gv; simp

/-- Degree bound: folding linear witnesses twice gives degree at most three. -/
theorem natDegree_foldPolynomials_le (c : Fin 2 → F × F × F) (W : Fin (2 ^ 2) → F[X])
    (hW : ∀ k, (W k).natDegree ≤ 1) :
    (ReedSolomon.foldPolynomials 2 c W).natDegree ≤ 3 := by
  have hround : ∀ (x : F × F × F) {m : ℕ} (U : Fin (2 ^ (m + 1)) → F[X]) (d : ℕ)
      (hU : ∀ k, (U k).natDegree ≤ d) (i : Fin (2 ^ m)),
      (ReedSolomon.foldRoundPolynomials x U i).natDegree ≤ d + 1 := by
    intro x m U d hU i
    unfold ReedSolomon.foldRoundPolynomials
    refine (natDegree_add_le _ _).trans (max_le ((hU _).trans (by omega)) ?_)
    refine natDegree_mul_le.trans ?_
    have h1 := ReedSolomon.natDegree_affineMultiplier_le x.2.1 x.2.2
    have h2 : (Fin.evens U i + C x.1 * Fin.odds U i).natDegree ≤ d :=
      (natDegree_add_le _ _).trans (max_le (hU _)
        (natDegree_mul_le.trans (by simp only [natDegree_C, zero_add]; exact hU _)))
    omega
  have hform : ReedSolomon.foldPolynomials 2 c W =
      ReedSolomon.foldRoundPolynomials (c 1)
        (ReedSolomon.foldRoundPolynomials (c 0) W) 0 := by
    delta ReedSolomon.foldPolynomials
    simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero, Fin.tail]
    rfl
  rw [hform]
  exact hround _ _ 2 (fun k => hround _ _ 1 hW k) 0

theorem foldPolynomials_add (c : Fin 2 → F × F × F) (W Q : Fin (2 ^ 2) → F[X]) :
    ReedSolomon.foldPolynomials 2 c (W + Q) =
      ReedSolomon.foldPolynomials 2 c W + ReedSolomon.foldPolynomials 2 c Q := by
  delta ReedSolomon.foldPolynomials
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero,
    ReedSolomon.foldRoundPolynomials, Fin.evens, Fin.odds, Fin.tail, Pi.add_apply]
  ring

theorem foldPolynomials_smul (c : Fin 2 → F × F × F) (s : F) (W : Fin (2 ^ 2) → F[X]) :
    ReedSolomon.foldPolynomials 2 c (fun k => C s * W k) =
      C s * ReedSolomon.foldPolynomials 2 c W := by
  delta ReedSolomon.foldPolynomials
  simp only [ReedSolomon.foldRows_succ, ReedSolomon.foldRows_zero,
    ReedSolomon.foldRoundPolynomials, Fin.evens, Fin.odds, Fin.tail]
  ring

end GvLinear

section Invariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- Adding degree-≤1 codewords to the rows preserves exceptionality (r=2,d=1,A=2). -/
theorem foldPolynomials_neg (c : Fin 2 → F × F × F) (Q : Fin (2 ^ 2) → F[X]) :
    ReedSolomon.foldPolynomials 2 c (-Q) = -ReedSolomon.foldPolynomials 2 c Q := by
  have h1 : (-Q) = fun k => C (-1) * Q k := by
    funext k; simp
  rw [h1, foldPolynomials_smul]
  simp

theorem exc_add_codeword (domain : ι ↪ F) (c : Fin 2 → F × F × F)
    (f : Fin (2 ^ 2) → ι → F) (Q : Fin (2 ^ 2) → F[X]) (hQ : ∀ k, (Q k).degree ≤ 1) :
    ReedSolomon.IsFoldingExceptional domain 1 2 2 c
        (fun k i => f k i + (Q k).eval (domain i)) ↔
      ReedSolomon.IsFoldingExceptional domain 1 2 2 c f := by
  have hdegQ : ∀ k, (Q k).natDegree ≤ 1 := fun k =>
    natDegree_le_of_degree_le (by exact_mod_cast hQ k)
  have hfoldQ : (ReedSolomon.foldPolynomials 2 c Q).degree ≤ 3 :=
    degree_le_of_natDegree_le (natDegree_foldPolynomials_le c Q hdegQ)
  have hwords : ∀ i, ReedSolomon.foldWords domain 2 c
        (fun k i => f k i + (Q k).eval (domain i)) i =
      ReedSolomon.foldWords domain 2 c f i +
        (ReedSolomon.foldPolynomials 2 c Q).eval (domain i) := by
    intro i
    rw [foldWords_two, foldWords_two, eval_foldPolynomials_two]
    unfold gv; ring
  constructor
  · rintro ⟨P, hP, S, hS, hA, hno⟩
    refine ⟨P - ReedSolomon.foldPolynomials 2 c Q,
      (degree_sub_le _ _).trans (max_le hP (by exact_mod_cast hfoldQ)), S, fun i hi => ?_,
      hA, ?_⟩
    · rw [eval_sub, hS i hi, hwords i]; ring
    · rintro ⟨W, hW, hfold, hloss⟩
      refine hno ⟨W + Q, fun k => (degree_add_le _ _).trans (max_le (hW k) (hQ k)), ?_, ?_⟩
      · rw [foldPolynomials_add, hfold]; ring
      · refine le_trans (Finset.card_le_card ?_) hloss
        intro i hi
        obtain ⟨hiS, k, hk⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hiS, k, ?_⟩
        simp only [Pi.add_apply, eval_add] at hk ⊢
        intro h; apply hk; rw [h]
  · rintro ⟨P, hP, S, hS, hA, hno⟩
    refine ⟨P + ReedSolomon.foldPolynomials 2 c Q,
      (degree_add_le _ _).trans (max_le hP (by exact_mod_cast hfoldQ)), S, fun i hi => ?_,
      hA, ?_⟩
    · rw [eval_add, hS i hi, hwords i]
    · rintro ⟨W, hW, hfold, hloss⟩
      refine hno ⟨W - Q, fun k => (degree_sub_le _ _).trans (max_le (hW k) (hQ k)), ?_, ?_⟩
      · have : ReedSolomon.foldPolynomials 2 c (W - Q) =
            ReedSolomon.foldPolynomials 2 c W - ReedSolomon.foldPolynomials 2 c Q := by
          rw [show W - Q = W + (-Q) from sub_eq_add_neg W Q, foldPolynomials_add,
            foldPolynomials_neg, sub_eq_add_neg]
        rw [this, hfold]; ring
      · refine le_trans (Finset.card_le_card ?_) hloss
        intro i hi
        obtain ⟨hiS, k, hk⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hiS, k, ?_⟩
        simp only [Pi.sub_apply, eval_sub] at hk ⊢
        intro h; apply hk; linear_combination h

/-- Global nonzero scaling of the rows preserves exceptionality (r=2,d=1,A=2). -/
theorem exc_smul (domain : ι ↪ F) (c : Fin 2 → F × F × F)
    (f : Fin (2 ^ 2) → ι → F) {s : F} (hs : s ≠ 0) :
    ReedSolomon.IsFoldingExceptional domain 1 2 2 c (fun k i => s * f k i) ↔
      ReedSolomon.IsFoldingExceptional domain 1 2 2 c f := by
  have hwords : ∀ i, ReedSolomon.foldWords domain 2 c (fun k i => s * f k i) i =
      s * ReedSolomon.foldWords domain 2 c f i := by
    intro i
    rw [foldWords_two, foldWords_two]
    unfold gv; ring
  constructor
  · rintro ⟨P, hP, S, hS, hA, hno⟩
    refine ⟨C s⁻¹ * P, (degree_mul_le _ _).trans ?_, S, fun i hi => ?_, hA, ?_⟩
    · calc (C s⁻¹).degree + P.degree ≤ 0 + 3 := add_le_add degree_C_le (by exact_mod_cast hP)
        _ = 3 := by simp
    · rw [eval_mul, eval_C, hS i hi, hwords i, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
    · rintro ⟨W, hW, hfold, hloss⟩
      refine hno ⟨fun k => C s * W k, fun k => (degree_mul_le _ _).trans ?_, ?_, ?_⟩
      · calc (C s).degree + (W k).degree ≤ 0 + 1 := add_le_add degree_C_le (hW k)
          _ = 1 := by simp
      · rw [foldPolynomials_smul, hfold, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hs, C_1,
          one_mul]
      · refine le_trans (Finset.card_le_card ?_) hloss
        intro i hi
        obtain ⟨hiS, k, hk⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hiS, k, ?_⟩
        simp only [eval_mul, eval_C] at hk ⊢
        intro h; apply hk; rw [h]
  · rintro ⟨P, hP, S, hS, hA, hno⟩
    refine ⟨C s * P, (degree_mul_le _ _).trans ?_, S, fun i hi => ?_, hA, ?_⟩
    · calc (C s).degree + P.degree ≤ 0 + 3 := add_le_add degree_C_le (by exact_mod_cast hP)
        _ = 3 := by simp
    · rw [eval_mul, eval_C, hS i hi, hwords i]
    · rintro ⟨W, hW, hfold, hloss⟩
      refine hno ⟨fun k => C s⁻¹ * W k, fun k => (degree_mul_le _ _).trans ?_, ?_, ?_⟩
      · calc (C s⁻¹).degree + (W k).degree ≤ 0 + 1 := add_le_add degree_C_le (hW k)
          _ = 1 := by simp
      · rw [foldPolynomials_smul, hfold, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1,
          one_mul]
      · refine le_trans (Finset.card_le_card ?_) hloss
        intro i hi
        obtain ⟨hiS, k, hk⟩ := Finset.mem_filter.mp hi
        refine Finset.mem_filter.mpr ⟨hiS, k, ?_⟩
        simp only [eval_mul, eval_C] at hk ⊢
        intro h; apply hk
        have h2 := congrArg (s * ·) h
        have h3 : (W k).eval (domain i) = s * f k i := by
          simpa [mul_assoc, hs] using h2
        rw [h3, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]

end Invariance

section Normalise

theorem fin4_eq_or_of_ne {t i j m n : Fin 4} (hti : t ≠ i) (htj : t ≠ j)
    (hij : i ≠ j) (him : i ≠ m) (hin : i ≠ n) (hjm : j ≠ m) (hjn : j ≠ n)
    (hmn : m ≠ n) : t = m ∨ t = n := by
  revert t i j m n; decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F]

/-- α/β normalisation: every family is linear codewords plus `α x² + β x³` on the domain. -/
theorem exists_alpha_beta (domain : ι ↪ F) (e : Fin 4 ≃ ι)
    (f : Fin (2 ^ 2) → ι → F) :
    ∃ u v α β : Fin 4 → F, ∀ (k : Fin 4) (j : Fin 4),
      f k (e j) = u k + v k * domain (e j) + α k * domain (e j) ^ 2 +
        β k * domain (e j) ^ 3 := by
  classical
  have hcard : Fintype.card ι = 4 := by
    rw [← Fintype.card_fin 4]; exact Fintype.card_congr e.symm
  set P : Fin 4 → F[X] := fun k => Lagrange.interpolate Finset.univ domain (fun i => f k i)
  have hPdeg : ∀ k, (P k).degree < 4 := fun k => by
    have h := Lagrange.degree_interpolate_lt (s := Finset.univ) (v := domain)
      (r := fun i => f k i) (fun a _ b _ h => domain.injective h)
    rwa [Finset.card_univ, hcard] at h
  have hPeval : ∀ (k : Fin 4) (j : Fin 4), (P k).eval (domain (e j)) = f k (e j) :=
    fun k j => Lagrange.eval_interpolate_at_node (s := Finset.univ) (v := domain)
      (r := fun i => f k i) (fun a _ b _ h => domain.injective h) (Finset.mem_univ (e j))
  refine ⟨fun k => (P k).coeff 0, fun k => (P k).coeff 1, fun k => (P k).coeff 2,
    fun k => (P k).coeff 3, fun k j => ?_⟩
  have hnat : (P k).natDegree ≤ 3 := by
    by_cases hP0 : P k = 0
    · simp [hP0]
    · have hlt : (P k).natDegree < 4 := (natDegree_lt_iff_degree_lt hP0).mpr (hPdeg k); omega
  have hev := hPeval k j
  rw [← hev, Polynomial.eval_eq_sum_range' (by omega : (P k).natDegree < 4)]
  simp [Finset.sum_range_succ]

/-- Pair event: agreement pair `{i,j}`, complement points `m,n` in the conic of the
error table `α + (x_m + x_i + x_j) β` resp. `α + (x_n + x_i + x_j) β`. -/
def pairGood (x : Fin 4 → F) (α β : Fin 4 → F) (θ : F × F)
    (ℓ : (F × F) × (F × F)) (i j m n : Fin 4) : Prop :=
  pt ℓ (x m) ∈ Zs θ.1 θ.2 (α + (x m + x i + x j) • β) ∧
    pt ℓ (x n) ∈ Zs θ.1 θ.2 (α + (x n + x i + x j) • β)

attribute [local instance] Classical.propDecidable
/-- The union of the six pair events, as a finset of lines at fixed `θ`. -/
noncomputable def goodUnion (x : Fin 4 → F) (α β : Fin 4 → F) (θ : F × F) :
    Finset ((F × F) × (F × F)) :=
  Finset.univ.filter fun ℓ => ∃ i j m n : Fin 4,
    i ≠ j ∧ i ≠ m ∧ i ≠ n ∧ j ≠ m ∧ j ≠ n ∧ m ≠ n ∧ pairGood x α β θ ℓ i j m n

/-- Pair-event reduction: a line in a pair event is not exceptional.
Only this direction is needed for the upper bound. -/
theorem not_exc_of_pairGood (domain : ι ↪ F) (e : Fin 4 ≃ ι)
    (f : Fin (2 ^ 2) → ι → F) {u v α β : Fin 4 → F}
    (hf : ∀ (k : Fin 4) (j : Fin 4), f k (e j) =
      u k + v k * domain (e j) + α k * domain (e j) ^ 2 + β k * domain (e j) ^ 3)
    (c : Fin 2 → F × F × F) {i j m n : Fin 4}
    (hij : i ≠ j) (him : i ≠ m) (hin : i ≠ n) (hjm : j ≠ m) (hjn : j ≠ n) (hmn : m ≠ n)
    (hgood : pairGood (fun t => domain (e t)) α β (chEquiv c).1 (chEquiv c).2 i j m n) :
    ¬ ReedSolomon.IsFoldingExceptional domain 1 2 2 c f := by
  classical
  set x : Fin 4 → F := fun t => domain (e t) with hx
  have hxne : ∀ a b : Fin 4, a ≠ b → x a ≠ x b := fun a b h h' =>
    h (e.injective (domain.injective h'))
  -- Linear interpolant of each row at the agreement pair.
  set W : Fin (2 ^ 2) → F[X] := fun k => C (f k (e i)) +
    C ((f k (e j) - f k (e i)) / (x j - x i)) * (X - C (x i)) with hW
  have hWdeg : ∀ k, (W k).degree ≤ 1 := by
    intro k
    refine (degree_add_le _ _).trans (max_le (degree_C_le.trans (by norm_num)) ?_)
    refine (degree_mul_le _ _).trans ?_
    have h1 : (X - C (x i) : F[X]).degree ≤ 1 :=
      (degree_sub_le _ _).trans (max_le degree_X_le (degree_C_le.trans (by norm_num)))
    calc (C ((f k (e j) - f k (e i)) / (x j - x i))).degree +
          (X - C (x i)).degree ≤ 0 + 1 := add_le_add degree_C_le h1
      _ = 1 := by simp
  have hWeval : ∀ (k : Fin 4) (t : Fin 4), (W k).eval (x t) =
      f k (e i) + (f k (e j) - f k (e i)) / (x j - x i) * (x t - x i) := by
    intro k t; simp [hW]
  have hWij : ∀ (k : Fin 4) (t : Fin 4), t = i ∨ t = j → (W k).eval (x t) = f k (e t) := by
    intro k t ht
    have hji : j ≠ i := Ne.symm hij
    rw [hWeval]
    rcases ht with rfl | rfl
    · simp
    · rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hxne t i hji))]
      simp
  -- Error table at a complement point.
  have herr : ∀ (k : Fin 4) (t : Fin 4),
      f k (e t) - (W k).eval (x t) =
        (x t - x i) * (x t - x j) * (α k + (x t + x i + x j) * β k) := by
    intro k t
    rw [hWeval, hf k t, hf k i, hf k j]
    field_simp [sub_ne_zero.mpr (hxne j i (Ne.symm hij))]
    ring
  rintro ⟨P, hP, S, hS, hA, hno⟩
  have hcard : Fintype.card ι = 4 := by
    rw [← Fintype.card_fin 4]; exact Fintype.card_congr e.symm
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by
    have h1 := Finset.card_le_univ S; omega)
  subst hSu
  refine hno ⟨W, hWdeg, ?_, ?_⟩
  · -- Fold of W equals P: agree at all four domain points, both degree ≤ 3.
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (Finset.univ.map domain) ?_ ?_
    · rw [Finset.card_map, Finset.card_univ, hcard]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (degree_le_of_natDegree_le
          (natDegree_foldPolynomials_le c W
            (fun k => natDegree_le_of_degree_le (by exact_mod_cast hWdeg k))))
          (by exact_mod_cast (by norm_num : 3 < 4))
      · exact lt_of_le_of_lt hP (by exact_mod_cast (by norm_num : 1 + 2 < 4))
    · intro y hy
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨t, rfl⟩ := e.surjective i'
      rw [hS (e t) (Finset.mem_univ _), foldWords_eq, eval_foldPolynomials_two]
      -- gv of f-table minus gv of W-table is gv of error table, which vanishes.
      have hdiff : gv (chEquiv c).1.1 (chEquiv c).1.2 (fun k => f k (e t))
            (pt (chEquiv c).2 (x t)).1 (pt (chEquiv c).2 (x t)).2 -
          gv (chEquiv c).1.1 (chEquiv c).1.2 (fun k => (W k).eval (x t))
            (pt (chEquiv c).2 (x t)).1 (pt (chEquiv c).2 (x t)).2 = 0 := by
        rw [← gv_sub]
        by_cases ht : t = i ∨ t = j
        · convert gv_zero (chEquiv c).1.1 (chEquiv c).1.2
              (pt (chEquiv c).2 (x t)).1 (pt (chEquiv c).2 (x t)).2 using 2
          funext k
          simp [hWij k t ht]
        · push Not at ht
          have ht' : t = m ∨ t = n :=
            fin4_eq_or_of_ne ht.1 ht.2 hij him hin hjm hjn hmn
          have htab : (fun k => f k (e t)) - (fun k => (W k).eval (x t)) =
              ((x t - x i) * (x t - x j)) • (α + (x t + x i + x j) • β) := by
            funext k
            simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
            rw [herr k t]
          have hgv : gv (chEquiv c).1.1 (chEquiv c).1.2
                ((fun k => f k (e t)) - (fun k => (W k).eval (x t)))
                (pt (chEquiv c).2 (x t)).1 (pt (chEquiv c).2 (x t)).2 =
              ((x t - x i) * (x t - x j)) * gv (chEquiv c).1.1 (chEquiv c).1.2
                (α + (x t + x i + x j) • β)
                (pt (chEquiv c).2 (x t)).1 (pt (chEquiv c).2 (x t)).2 := by
            rw [htab, gv_smul]
          refine hgv.trans ?_
          rcases ht' with rfl | rfl
          · simp [mem_Zs.mp hgood.1]
          · simp [mem_Zs.mp hgood.2]
      exact (sub_eq_zero.mp hdiff).symm
  · -- Loss set is contained in the two complement points.
    refine (Finset.card_le_card (t := {e m, e n}) fun i' hi' => ?_).trans ?_
    · obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp hi'
      obtain ⟨t, rfl⟩ := e.surjective i'
      by_cases ht : t = i ∨ t = j
      · exact absurd (hWij k t ht) hk
      · push Not at ht
        have ht' : t = m ∨ t = n :=
          fin4_eq_or_of_ne ht.1 ht.2 hij him hin hjm hjn hmn
        rcases ht' with rfl | rfl <;> simp
    · rw [Finset.card_pair (fun h => hmn (e.injective h))]

end Normalise

section Sandwich

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F] [Fintype F]

/-- `G` as a natural number (meaningful for `q ≥ 4`). -/
def Gq (q : ℕ) : ℕ := q ^ 3 + q * (q - 1) ^ 2 + 6 * q * (q - 1) ^ 2 * (q - 2)

attribute [local instance] Classical.propDecidable in
/-- Counting bridge: exceptional challenges plus good-union lines fit in `q⁶`. -/
theorem card_exc_add_good_le (domain : ι ↪ F) (e : Fin 4 ≃ ι)
    (f : Fin (2 ^ 2) → ι → F) {u v α β : Fin 4 → F}
    (hf : ∀ (k : Fin 4) (j : Fin 4), f k (e j) =
      u k + v k * domain (e j) + α k * domain (e j) ^ 2 + β k * domain (e j) ^ 3) :
    #{c : Fin 2 → F × F × F | ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} +
      ∑ θ : F × F, #(goodUnion (fun t => domain (e t)) α β θ) ≤ Fintype.card F ^ 6 := by
  classical
  set T : F × F → Finset ((F × F) × (F × F)) :=
    fun θ => goodUnion (fun t => domain (e t)) α β θ
  have hgood : #(Finset.univ.filter fun c : Fin 2 → F × F × F =>
        (chEquiv c).2 ∈ T (chEquiv c).1) = ∑ θ, #(T θ) := by
    rw [← card_sigma_filter]
    exact Finset.card_equiv chEquiv fun c => by simp
  have hdisj : #{c : Fin 2 → F × F × F |
        ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} +
      #(Finset.univ.filter fun c : Fin 2 → F × F × F =>
        (chEquiv c).2 ∈ T (chEquiv c).1) ≤ Fintype.card F ^ 6 := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun c _ h h' => ?_),
      ← card_challenges]
    · exact Finset.card_le_univ _
    · have h'2 : (chEquiv c).2 ∈ goodUnion (fun t => domain (e t)) α β (chEquiv c).1 := h'
      simp only [goodUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h'2
      obtain ⟨i, j, m, n, hij, him, hin, hjm, hjn, hmn, hpair⟩ := h'2
      exact not_exc_of_pairGood domain e f hf c hij him hin hjm hjn hmn hpair h
  rwa [hgood] at hdisj

/-- Upper bound from a good-union count for every family. -/
theorem upper_of_good_count (domain : ι ↪ F) (hn : Fintype.card ι = 4)
    (hq : 4 ≤ Fintype.card F)
    (hgood : ∀ (e : Fin 4 ≃ ι) (f : Fin (2 ^ 2) → ι → F) (u v α β : Fin 4 → F),
      (∀ (k : Fin 4) (j : Fin 4), f k (e j) =
        u k + v k * domain (e j) + α k * domain (e j) ^ 2 + β k * domain (e j) ^ 3) →
      Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion (fun t => domain (e t)) α β θ)) :
    ReedSolomon.foldingMcaError domain 2 1 2 ≤
      ENNReal.ofReal (((Fintype.card F : ℝ) ^ 6 -
        ((Fintype.card F : ℝ) ^ 3 + (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 +
          6 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 *
            ((Fintype.card F : ℝ) - 2))) / (Fintype.card F : ℝ) ^ 6) := by
  classical
  unfold ReedSolomon.foldingMcaError
  refine iSup_le fun f => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨u, v, α, β, hf⟩ := exists_alpha_beta domain (Fintype.equivFinOfCardEq hn).symm f
  have hcount := card_exc_add_good_le domain (Fintype.equivFinOfCardEq hn).symm f hf
  have hg := hgood _ f u v α β hf
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) ^ 6 := by positivity
  rw [show 3 * 2 = 6 from rfl, div_le_div_iff_of_pos_right hq0]
  have h1 : (#{c : Fin 2 → F × F × F |
        ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} : ℝ) ≤
      (Fintype.card F : ℝ) ^ 6 - Gq (Fintype.card F) := by
    have h2 : (#{c : Fin 2 → F × F × F |
          ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} : ℝ) +
        Gq (Fintype.card F) ≤ (Fintype.card F : ℝ) ^ 6 := by
      exact_mod_cast le_trans (Nat.add_le_add_left hg _) hcount
    linarith
  refine h1.trans_eq ?_
  unfold Gq
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
    Nat.cast_sub (by omega : 2 ≤ Fintype.card F)]
  ring

end Sandwich

/-- **Candidate 1, conditional on the two counting interfaces.**
`hdep` is the dependent (single-table) case; `h4` is the §4 independent-case
intersection lemma interface. No submission until both are proven in full. -/
theorem result_of_interfaces
    (hdep : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : Fin 4 → F),
      Function.Injective x → 4 ≤ Fintype.card F →
      ∀ α β : Fin 4 → F, (∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨
        (α = 0 ∧ β = 0) →
      Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ))
    (h4 : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : Fin 4 → F),
      Function.Injective x → 4 ≤ Fintype.card F →
      ∀ α β : Fin 4 → F, ¬ ((∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨
        (α = 0 ∧ β = 0)) →
      Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ)) :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι : Type) [Fintype ι]
      (domain : ι ↪ F), Fintype.card ι = 4 → 4 ≤ Fintype.card F →
      ReedSolomon.foldingMcaError domain 2 1 2 =
        ENNReal.ofReal (((Fintype.card F : ℝ) ^ 6 -
          ((Fintype.card F : ℝ) ^ 3 + (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 +
            6 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 *
              ((Fintype.card F : ℝ) - 2))) / (Fintype.card F : ℝ) ^ 6) := by
  intro F _ _ _ ι _ domain hn hq
  classical
  refine le_antisymm (upper_of_good_count domain hn hq fun e f u v α β _ => ?_) ?_
  · by_cases hdep' : (∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨
        (α = 0 ∧ β = 0)
    · exact hdep F _ (fun a b h => by
        have := domain.injective h; exact e.injective this) hq α β hdep'
    · exact h4 F _ (fun a b h => by
        have := domain.injective h; exact e.injective this) hq α β hdep'
  · -- Attainment: #4105 lower bound at d = 1 (choose 4 2 = 6).
    have h := lower domain 1 (by rw [hn])
    refine le_trans (le_of_eq ?_) h
    congr 1
    have hq0 : (Fintype.card F : ℝ) ≠ 0 := by
      exact_mod_cast (by omega : Fintype.card F ≠ 0)
    norm_num [Nat.choose]
    field_simp [hq0]

theorem emp_e3 {t1 t2 : F} {E : Fin 4 → F} (h : Emp t1 t2 E) (e3 : E 3 = 0) : E = 0 := by
  unfold Emp rr at h
  have e2 : E 2 = 0 := by linear_combination h.1 - t1 * e3
  have e1 : E 1 = 0 := by linear_combination h.2.1 - t2 * e3
  funext i; fin_cases i <;> simp
  · linear_combination h.2.2 - t1 * e1 - t2 * e2 - t1 * t2 * e3
  · exact e1
  · exact e2
  · exact e3

section Dependent

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {x : Fin 4 → F} {E : Fin 4 → F} {θ : F × F}

/-- Pair event: lines whose points at parameters `a` and `b` both lie in `Z`. -/
def PairEv (Z : Finset (F × F)) (a b : F) : Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => pt ℓ a ∈ Z ∧ pt ℓ b ∈ Z

/-- Constant lines with value in `Z`. -/
def constLines (Z : Finset (F × F)) : Finset ((F × F) × (F × F)) :=
  Z.image fun P => ((P.1, 0), (P.2, 0))

/-- Triple event: lines whose points at `a`, `b`, `c` all lie in `Z`. -/
def TripleEv (Z : Finset (F × F)) (a b c : F) : Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => pt ℓ a ∈ Z ∧ pt ℓ b ∈ Z ∧ pt ℓ c ∈ Z

/-- The six index pairs `i < j` in `Fin 4`. -/
def pairs4 : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2

/-- Good lines at `θ` for the single table `E`: at least two of the four
points `pt ℓ (x i)` lie in `Zs θ.1 θ.2 E`. -/
def Good (x : Fin 4 → F) (E : Fin 4 → F) (θ : F × F) :
    Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ =>
    2 ≤ #(univ.filter fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E)

theorem card_pairs4 : #pairs4 = 6 := by decide

theorem card_pairEv {Z : Finset (F × F)} {a b : F} (h : a ≠ b) :
    #(PairEv Z a b) = #Z * #Z :=
  card_line_prod h Z Z

theorem card_constLines {Z : Finset (F × F)} : #(constLines Z) = #Z := by
  refine card_image_of_injective _ fun P Q h => ?_
  have h1 := congrArg (fun ℓ : (F × F) × (F × F) => ℓ.1.1) h
  have h2 := congrArg (fun ℓ : (F × F) × (F × F) => ℓ.2.1) h
  change P.1 = Q.1 at h1
  change P.2 = Q.2 at h2
  exact Prod.ext h1 h2

theorem constLines_subset_pairEv {Z : Finset (F × F)} {a b : F} :
    constLines Z ⊆ PairEv Z a b := by
  intro ℓ hℓ
  obtain ⟨P, hP, rfl⟩ := mem_image.mp hℓ
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  simp only [pt, zero_mul, add_zero]
  exact ⟨hP, hP⟩

/-- A pair event at two distinct domain indices is contained in `Good`. -/
theorem pairEv_subset_good (hx : Function.Injective x) {i j : Fin 4} (hij : i ≠ j) :
    PairEv (Zs θ.1 θ.2 E) (x i) (x j) ⊆ Good x E θ := by
  intro ℓ hℓ
  simp only [PairEv, mem_filter, mem_univ, true_and] at hℓ
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hsub : ({i, j} : Finset (Fin 4)) ⊆
      univ.filter (fun k : Fin 4 => pt ℓ (x k) ∈ Zs θ.1 θ.2 E) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hℓ.1⟩
    · exact mem_filter.mpr ⟨mem_univ _, hℓ.2⟩
  have hcard := card_le_card hsub
  rwa [card_pair hij] at hcard

/-- `Good` is the union of the six pair events. -/
theorem good_eq_biUnion (hx : Function.Injective x) :
    Good x E θ = pairs4.biUnion
      (fun p => PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2)) := by
  ext ℓ
  constructor
  · intro hℓ
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (mem_filter.mp hℓ).2
    simp only [mem_filter, mem_univ, true_and] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · refine mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩
      · simp only [pairs4, mem_filter, mem_univ, true_and]; exact h
      · simp only [PairEv, mem_filter, mem_univ, true_and]; exact ⟨hi, hj⟩
    · refine mem_biUnion.mpr ⟨(j, i), ?_, ?_⟩
      · simp only [pairs4, mem_filter, mem_univ, true_and]; exact h
      · simp only [PairEv, mem_filter, mem_univ, true_and]; exact ⟨hj, hi⟩
  · intro hℓ
    obtain ⟨p, hp, hℓp⟩ := mem_biUnion.mp hℓ
    have hp_lt : p.1 < p.2 := by
      simpa only [pairs4, mem_filter, mem_univ, true_and] using hp
    exact pairEv_subset_good hx (ne_of_lt hp_lt) hℓp

/-- Disjointification: a union of sets pairwise meeting exactly in `C`
(and each containing `C`) has card `#C + ∑ (#(A i) - #C)`. -/
theorem card_biUnion_common {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {A : ι → Finset α} {C : Finset α} (hs : s.Nonempty)
    (hC : ∀ i ∈ s, C ⊆ A i)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i ∩ A j = C) :
    #(s.biUnion A) = #C + ∑ i ∈ s, (#(A i) - #C) := by
  have hEq : s.biUnion A = C ∪ s.biUnion (fun i => A i \ C) := by
    ext ℓ
    simp only [mem_biUnion, mem_union, mem_sdiff]
    constructor
    · rintro ⟨i, hi, hℓ⟩
      by_cases hℓC : ℓ ∈ C
      · exact Or.inl hℓC
      · exact Or.inr ⟨i, hi, hℓ, hℓC⟩
    · rintro (hℓC | ⟨i, hi, hℓ, -⟩)
      · obtain ⟨i0, hi0⟩ := hs
        exact ⟨i0, hi0, hC i0 hi0 hℓC⟩
      · exact ⟨i, hi, hℓ⟩
  have hdisj : Disjoint C (s.biUnion fun i => A i \ C) := by
    rw [disjoint_left]
    intro ℓ hℓC hℓ
    obtain ⟨i, -, hℓ'⟩ := mem_biUnion.mp hℓ
    exact (mem_sdiff.mp hℓ').2 hℓC
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (A i \ C) (A j \ C) := by
    intro i hi j hj hij
    rw [disjoint_left]
    intro ℓ hℓi hℓj
    have hℓ : ℓ ∈ A i ∩ A j :=
      mem_inter.mpr ⟨(mem_sdiff.mp hℓi).1, (mem_sdiff.mp hℓj).1⟩
    rw [hinter i hi j hj hij] at hℓ
    exact (mem_sdiff.mp hℓi).2 hℓ
  rw [hEq, card_union_of_disjoint hdisj, card_biUnion hpair]
  congr 1
  exact sum_congr rfl fun i hi => card_sdiff_of_subset (hC i hi)

/-- A line taking the same value at two distinct parameters is constant. -/
theorem eq_const_of_pt_eq {ℓ : (F × F) × (F × F)} {a b : F} (hab : a ≠ b)
    (h : pt ℓ a = pt ℓ b) : ℓ = (((pt ℓ a).1, 0), ((pt ℓ a).2, 0)) := by
  obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
  simp only [pt, Prod.mk.injEq] at h ⊢
  have hb1 : b1 = 0 := by
    have h' : b1 * (a - b) = 0 := by linear_combination h.1
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab)
  have hb2 : b2 = 0 := by
    have h' : b2 * (a - b) = 0 := by linear_combination h.2
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab)
  exact ⟨⟨by rw [hb1]; ring, hb1⟩, by rw [hb2]; ring, hb2⟩

/-- Rigid case: a line with ≥ 3 hits in a hyperbola `Zs θ E` is a
constant line with value in `Zs θ E`. -/
theorem const_of_three_hits (hx : Function.Injective x)
    (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E ≠ 0) {ℓ : (F × F) × (F × F)}
    (h : 3 ≤ #(univ.filter fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E)) :
    ℓ ∈ constLines (Zs θ.1 θ.2 E) := by
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :=
    two_lt_card.mp (by omega : 2 < #(univ.filter
      fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E))
  simp only [mem_filter, mem_univ, true_and] at ha hb hc
  obtain ⟨h1, -⟩ := rigid_Zs hr hd (hx.ne hab) (hx.ne hac) (hx.ne hbc) ℓ ha hb hc
  refine mem_image.mpr ⟨pt ℓ (x a), ha, ?_⟩
  exact (eq_const_of_pt_eq (hx.ne hab) h1).symm

/-- Rigid case: two distinct pair events meet exactly in the constant lines.
(The two pairs are distinct 2-subsets of `Fin 4`, so together they force
≥ 3 hits.) -/
theorem inter_pairEv_eq_const (hx : Function.Injective x)
    (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E ≠ 0) {p q : Fin 4 × Fin 4}
    (hp : p ∈ pairs4) (hq : q ∈ pairs4) (hpq : p ≠ q) :
    PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2) ∩
        PairEv (Zs θ.1 θ.2 E) (x q.1) (x q.2)
      = constLines (Zs θ.1 θ.2 E) := by
  have hp_lt : p.1 < p.2 := by
    simpa only [pairs4, mem_filter, mem_univ, true_and] using hp
  have hq_lt : q.1 < q.2 := by
    simpa only [pairs4, mem_filter, mem_univ, true_and] using hq
  apply Subset.antisymm
  · intro ℓ hℓ
    obtain ⟨hℓp, hℓq⟩ := mem_inter.mp hℓ
    simp only [PairEv, mem_filter, mem_univ, true_and] at hℓp hℓq
    apply const_of_three_hits hx hr hd
    -- Some endpoint of `q` is different from both endpoints of `p`.
    have hthird : q.1 ∉ ({p.1, p.2} : Finset (Fin 4)) ∨
        q.2 ∉ ({p.1, p.2} : Finset (Fin 4)) := by
      by_contra h
      push_neg at h
      simp only [mem_insert, mem_singleton] at h
      rcases h.1 with h1 | h1 <;> rcases h.2 with h2 | h2
      · omega
      · exact hpq (Prod.ext h1.symm h2.symm)
      · omega
      · omega
    -- Hence the hit set contains three distinct indices.
    obtain ⟨r, hr_hit, hr1, hr2⟩ :
        ∃ r : Fin 4, pt ℓ (x r) ∈ Zs θ.1 θ.2 E ∧ r ≠ p.1 ∧ r ≠ p.2 := by
      rcases hthird with h | h <;>
        simp only [mem_insert, mem_singleton, not_or] at h
      · exact ⟨q.1, hℓq.1, h.1, h.2⟩
      · exact ⟨q.2, hℓq.2, h.1, h.2⟩
    have hsub : ({p.1, p.2, r} : Finset (Fin 4)) ⊆
        univ.filter (fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hℓp.1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hℓp.2⟩
      · exact mem_filter.mpr ⟨mem_univ _, hr_hit⟩
    have hcard : #({p.1, p.2, r} : Finset (Fin 4)) = 3 := by
      rw [card_insert_of_notMem (by simp [ne_of_lt hp_lt, hr1.symm]),
        card_insert_of_notMem (by simp [hr2.symm]), card_singleton]
    have := card_le_card hsub
    omega
  · intro ℓ hℓ
    exact mem_inter.mpr ⟨constLines_subset_pairEv hℓ,
      constLines_subset_pairEv hℓ⟩

/-- Exact per-`θ` count, rigid case: `6(q-1)^2 - 5(q-1)`. -/
theorem good_card_hyp (hx : Function.Injective x) (hq : 4 ≤ Fintype.card F)
    (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E ≠ 0) :
    #(Good x E θ) = 6 * (Fintype.card F - 1) ^ 2 - 5 * (Fintype.card F - 1) := by
  have hZ : #(Zs θ.1 θ.2 E) = Fintype.card F - 1 := Zs_hyp hr hd
  rw [good_eq_biUnion hx,
    card_biUnion_common (s := pairs4)
      (A := fun p => PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2))
      (C := constLines (Zs θ.1 θ.2 E))
      ⟨(0, 1), mem_filter.mpr ⟨mem_univ _, by decide⟩⟩
      (fun p _ => constLines_subset_pairEv)
      (fun p hp q hq hpq => inter_pairEv_eq_const hx hr hd hp hq hpq)]
  have hsum : (∑ p ∈ pairs4,
        (#(PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2)) -
          #(constLines (Zs θ.1 θ.2 E))))
      = 6 * ((Fintype.card F - 1) * (Fintype.card F - 1) -
          (Fintype.card F - 1)) := by
    calc (∑ p ∈ pairs4,
            (#(PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2)) -
              #(constLines (Zs θ.1 θ.2 E))))
        = ∑ _p ∈ pairs4,
            ((Fintype.card F - 1) * (Fintype.card F - 1) -
              (Fintype.card F - 1)) := by
          refine sum_congr rfl fun p hp => ?_
          have hp_lt : p.1 < p.2 := by
            simpa only [pairs4, mem_filter, mem_univ, true_and] using hp
          rw [card_pairEv (hx.ne (ne_of_lt hp_lt)), hZ, card_constLines, hZ]
      _ = 6 * ((Fintype.card F - 1) * (Fintype.card F - 1) -
            (Fintype.card F - 1)) := by
          rw [sum_const, card_pairs4, smul_eq_mul]
  rw [hsum, card_constLines, hZ, pow_two]
  have hle : Fintype.card F - 1 ≤ (Fintype.card F - 1) * (Fintype.card F - 1) :=
    Nat.le_mul_self _
  omega

/-- Affine case: if `rr = 0` then `Zs` is cut out by an affine equation in
the parameter, so two hits force a hit everywhere. (Also true in the
`Emp` case, where there are no hits at all unless `E = 0`.) -/
theorem mem_Zs_of_two_of_rr_zero {t1 t2 : F} {ℓ : (F × F) × (F × F)}
    {a b c : F} (hr : rr t1 t2 E = 0) (hab : a ≠ b)
    (ha : pt ℓ a ∈ Zs t1 t2 E) (hb : pt ℓ b ∈ Zs t1 t2 E) :
    pt ℓ c ∈ Zs t1 t2 E := by
  simp only [Zs, mem_Q, pt, hr, zero_mul, add_zero] at ha hb ⊢
  have ha' : (E 3 + (E 2 + t1 * E 3) * ℓ.1.1 + (E 1 + t2 * E 3) * ℓ.2.1) +
      ((E 2 + t1 * E 3) * ℓ.1.2 + (E 1 + t2 * E 3) * ℓ.2.2) * a = 0 := by
    linear_combination ha
  have hb' : (E 3 + (E 2 + t1 * E 3) * ℓ.1.1 + (E 1 + t2 * E 3) * ℓ.2.1) +
      ((E 2 + t1 * E 3) * ℓ.1.2 + (E 1 + t2 * E 3) * ℓ.2.2) * b = 0 := by
    linear_combination hb
  have hB : (E 2 + t1 * E 3) * ℓ.1.2 + (E 1 + t2 * E 3) * ℓ.2.2 = 0 := by
    have h' : ((E 2 + t1 * E 3) * ℓ.1.2 + (E 1 + t2 * E 3) * ℓ.2.2) *
        (a - b) = 0 := by linear_combination ha' - hb'
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab)
  have hK : E 3 + (E 2 + t1 * E 3) * ℓ.1.1 + (E 1 + t2 * E 3) * ℓ.2.1 = 0 := by
    linear_combination ha' - a * hB
  linear_combination hK + c * hB

/-- Affine case: `Good` is a single pair event. -/
theorem good_eq_pairEv_of_rr_zero (hx : Function.Injective x)
    (hr : rr θ.1 θ.2 E = 0) :
    Good x E θ = PairEv (Zs θ.1 θ.2 E) (x 0) (x 1) := by
  ext ℓ
  constructor
  · intro hℓ
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp (mem_filter.mp hℓ).2
    simp only [mem_filter, mem_univ, true_and] at hi hj
    simp only [PairEv, mem_filter, mem_univ, true_and]
    exact ⟨mem_Zs_of_two_of_rr_zero hr (hx.ne hij) hi hj,
      mem_Zs_of_two_of_rr_zero hr (hx.ne hij) hi hj⟩
  · intro hℓ
    exact pairEv_subset_good hx (by decide : (0 : Fin 4) ≠ 1) hℓ

/-- Exact per-`θ` count, affine non-empty case: `q^2`. -/
theorem good_card_rr_zero_of_nonemp (hx : Function.Injective x)
    (hr : rr θ.1 θ.2 E = 0) (hEmp : ¬ Emp θ.1 θ.2 E) :
    #(Good x E θ) = Fintype.card F * Fintype.card F := by
  have hmn : E 2 + θ.1 * E 3 ≠ 0 ∨ E 1 + θ.2 * E 3 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hEmp ⟨h.1, h.2, hr⟩
  rw [good_eq_pairEv_of_rr_zero hx hr,
    card_pairEv (hx.ne (by decide : (0 : Fin 4) ≠ 1)), Zs_line hr hmn]

/-- `Emp` case: no good lines (for nonzero `E`). -/
theorem good_card_emp (hE : E ≠ 0) (hEmp : Emp θ.1 θ.2 E) :
    #(Good x E θ) = 0 := by
  have hZ : Zs θ.1 θ.2 E = ∅ := by
    ext P
    simp only [notMem_empty, iff_false]
    intro hP
    rw [Zs, mem_Q, hEmp.1, hEmp.2.1, hEmp.2.2] at hP
    simp only [zero_mul, add_zero] at hP
    exact hE (emp_e3 hEmp hP)
  simp [Good, hZ]

/-- Per-`θ` count when `rr = 0`: `q^2`, or `0` in the `Emp` case. -/
theorem good_card_rr_zero_cases (hx : Function.Injective x) (hE : E ≠ 0)
    (hr : rr θ.1 θ.2 E = 0) :
    #(Good x E θ) = Fintype.card F * Fintype.card F ∨ #(Good x E θ) = 0 := by
  by_cases hEmp : Emp θ.1 θ.2 E
  · exact Or.inr (good_card_emp hE hEmp)
  · exact Or.inl (good_card_rr_zero_of_nonemp hx hr hEmp)

/-- Line-pair structure: if `dt E = 0` and `rr θ E ≠ 0` then
`Zs θ E = {p' = v} ∪ {p = u}` for some `u v`. (Strengthens #4105's
`Zs_pair`, which only gives the size bound `2q - 1 ≤ #Zs`.) -/
theorem Zs_eq_pair_union (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E = 0) :
    ∃ u v : F, Zs θ.1 θ.2 E = (univ ×ˢ {v}) ∪ ({u} ×ˢ univ) := by
  refine ⟨-(E 1 + θ.2 * E 3) / rr θ.1 θ.2 E,
    -(E 2 + θ.1 * E 3) / rr θ.1 θ.2 E, ?_⟩
  have hdt : E 3 * rr θ.1 θ.2 E -
      (E 2 + θ.1 * E 3) * (E 1 + θ.2 * E 3) = 0 := by
    have h := dt_eq θ.1 θ.2 E
    rwa [hd] at h
  ext ⟨p, p'⟩
  simp only [Zs, mem_Q, mem_union, mem_product, mem_univ, mem_singleton,
    true_and, and_true]
  have key : (rr θ.1 θ.2 E * p + (E 1 + θ.2 * E 3)) *
        (rr θ.1 θ.2 E * p' + (E 2 + θ.1 * E 3))
      = rr θ.1 θ.2 E * (E 3 + (E 2 + θ.1 * E 3) * p +
          (E 1 + θ.2 * E 3) * p' + rr θ.1 θ.2 E * p * p') := by
    linear_combination -hdt
  constructor
  · intro h
    have h0 : (rr θ.1 θ.2 E * p + (E 1 + θ.2 * E 3)) *
        (rr θ.1 θ.2 E * p' + (E 2 + θ.1 * E 3)) = 0 := by
      rw [key, h, mul_zero]
    rcases mul_eq_zero.mp h0 with h1 | h1
    · right
      rw [eq_div_iff hr]
      linear_combination h1
    · left
      rw [eq_div_iff hr]
      linear_combination h1
  · have hcancel : ∀ y : F, rr θ.1 θ.2 E * (y / rr θ.1 θ.2 E) = y :=
      fun y => by rw [mul_comm, div_mul_cancel₀ _ hr]
    rintro (h | h)
    · have h1 : rr θ.1 θ.2 E * p' + (E 2 + θ.1 * E 3) = 0 := by
        rw [h, hcancel]; ring
      have h0 : (rr θ.1 θ.2 E * p + (E 1 + θ.2 * E 3)) *
          (rr θ.1 θ.2 E * p' + (E 2 + θ.1 * E 3)) = 0 := by
        rw [h1, mul_zero]
      rw [key] at h0
      exact (mul_eq_zero.mp h0).resolve_left hr
    · have h1 : rr θ.1 θ.2 E * p + (E 1 + θ.2 * E 3) = 0 := by
        rw [h, hcancel]; ring
      have h0 : (rr θ.1 θ.2 E * p + (E 1 + θ.2 * E 3)) *
          (rr θ.1 θ.2 E * p' + (E 2 + θ.1 * E 3)) = 0 := by
        rw [h1, zero_mul]
      rw [key] at h0
      exact (mul_eq_zero.mp h0).resolve_left hr

/-- Lines with first coordinate constantly `u`, from two hits. -/
theorem mem_image_const_fst {ℓ : (F × F) × (F × F)} {u a b : F} (hab : a ≠ b)
    (ha : (pt ℓ a).1 = u) (hb : (pt ℓ b).1 = u) :
    ℓ ∈ univ.image (fun w : F × F => ((u, 0), w)) := by
  obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
  simp only [pt] at ha hb
  have hb1 : b1 = 0 := by
    have h' : b1 * (a - b) = 0 := by linear_combination ha - hb
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab)
  have ha1 : a1 = u := by linear_combination ha - a * hb1
  subst ha1
  subst hb1
  exact mem_image.mpr ⟨(a2, b2), mem_univ _, rfl⟩

/-- Lines with second coordinate constantly `v`, from two hits. -/
theorem mem_image_const_snd {ℓ : (F × F) × (F × F)} {v a b : F} (hab : a ≠ b)
    (ha : (pt ℓ a).2 = v) (hb : (pt ℓ b).2 = v) :
    ℓ ∈ univ.image (fun w : F × F => (w, (v, 0))) := by
  obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
  simp only [pt] at ha hb
  have hb2 : b2 = 0 := by
    have h' : b2 * (a - b) = 0 := by linear_combination ha - hb
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab)
  have ha2 : a2 = v := by linear_combination ha - a * hb2
  subst ha2
  subst hb2
  exact mem_image.mpr ⟨(a1, b1), mem_univ _, rfl⟩

/-- Triple-hit lines in a line pair: at most `2q^2` (first coordinate
identically `u`, or second identically `v`; among three hits, two share
a branch). -/
theorem card_tripleEv_le_of_pair_union {Z : Finset (F × F)} {u v a b c : F}
    (hZ : Z = (univ ×ˢ {v}) ∪ ({u} ×ˢ univ))
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    #(TripleEv Z a b c) ≤ 2 * Fintype.card F * Fintype.card F := by
  have hsub : TripleEv Z a b c ⊆
      univ.image (fun w : F × F => ((u, 0), w)) ∪
        univ.image (fun w : F × F => (w, (v, 0))) := by
    intro ℓ hℓ
    simp only [TripleEv, mem_filter, mem_univ, true_and] at hℓ
    have key : ∀ y : F, pt ℓ y ∈ Z → (pt ℓ y).1 = u ∨ (pt ℓ y).2 = v := by
      intro y hy
      rw [hZ] at hy
      rcases mem_union.mp hy with h | h
      · exact Or.inr (mem_singleton.mp (mem_product.mp h).2)
      · exact Or.inl (mem_singleton.mp (mem_product.mp h).1)
    have ha := key a hℓ.1
    have hb := key b hℓ.2.1
    have hc := key c hℓ.2.2
    by_cases hfst : ((pt ℓ a).1 = u ∧ (pt ℓ b).1 = u) ∨
        ((pt ℓ a).1 = u ∧ (pt ℓ c).1 = u) ∨
        ((pt ℓ b).1 = u ∧ (pt ℓ c).1 = u)
    · rcases hfst with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_union_left _ (mem_image_const_fst hab h1 h2)
      · exact mem_union_left _ (mem_image_const_fst hac h1 h2)
      · exact mem_union_left _ (mem_image_const_fst hbc h1 h2)
    · have hsnd : ((pt ℓ a).2 = v ∧ (pt ℓ b).2 = v) ∨
          ((pt ℓ a).2 = v ∧ (pt ℓ c).2 = v) ∨
          ((pt ℓ b).2 = v ∧ (pt ℓ c).2 = v) := by tauto
      rcases hsnd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact mem_union_right _ (mem_image_const_snd hab h1 h2)
      · exact mem_union_right _ (mem_image_const_snd hac h1 h2)
      · exact mem_union_right _ (mem_image_const_snd hbc h1 h2)
  refine (card_le_card hsub).trans ?_
  calc #(univ.image (fun w : F × F => ((u, 0), w)) ∪
          univ.image (fun w : F × F => (w, (v, 0))))
        ≤ #(univ.image (fun w : F × F => ((u, 0), w))) +
          #(univ.image (fun w : F × F => (w, (v, 0)))) :=
        card_union_le _ _
      _ ≤ Fintype.card F * Fintype.card F +
          Fintype.card F * Fintype.card F :=
        add_le_add
          (card_image_le.trans (by rw [card_univ, Fintype.card_prod]))
          (card_image_le.trans (by rw [card_univ, Fintype.card_prod]))
      _ = 2 * Fintype.card F * Fintype.card F := by ring

/-- Per-`θ` lower bound, `dt E = 0`, `rr θ E ≠ 0`: `8q^2 - 12q + 3`.
(Exact value is `14q^2 - 24q + 11`; this cheaper bound suffices.) -/
theorem good_lb_of_dt_zero_rr_ne (hx : Function.Injective x)
    (hq : 4 ≤ Fintype.card F) (hd : dt E = 0) (hr : rr θ.1 θ.2 E ≠ 0) :
    8 * (Fintype.card F : ℤ) ^ 2 - 12 * Fintype.card F + 3 ≤ #(Good x E θ) := by
  set Z := Zs θ.1 θ.2 E with hZdef
  set A := PairEv Z (x 0) (x 1) with hA
  set B := PairEv Z (x 0) (x 2) with hB
  set C := PairEv Z (x 1) (x 2) with hC
  set T := TripleEv Z (x 0) (x 1) (x 2) with hT
  have hsub : A ∪ B ∪ C ⊆ Good x E θ :=
    union_subset
      (union_subset (pairEv_subset_good hx (by decide : (0 : Fin 4) ≠ 1))
        (pairEv_subset_good hx (by decide : (0 : Fin 4) ≠ 2)))
      (pairEv_subset_good hx (by decide : (1 : Fin 4) ≠ 2))
  have hAB : A ∩ B = T := by
    ext ℓ
    simp only [hA, hB, hT, PairEv, TripleEv, mem_inter, mem_filter, mem_univ,
      true_and]
    tauto
  have hAC : A ∩ C = T := by
    ext ℓ
    simp only [hA, hC, hT, PairEv, TripleEv, mem_inter, mem_filter, mem_univ,
      true_and]
    tauto
  have hBC : B ∩ C = T := by
    ext ℓ
    simp only [hB, hC, hT, PairEv, TripleEv, mem_inter, mem_filter, mem_univ,
      true_and]
    tauto
  have hABC : A ∩ B ∩ C = T := by
    ext ℓ
    simp only [hA, hB, hC, hT, PairEv, TripleEv, mem_inter, mem_filter,
      mem_univ, true_and]
    tauto
  have hie := ie3 A B C
  rw [hABC, hAB, hAC, hBC] at hie
  have hcardA : #A = #Z * #Z := card_pairEv (hx.ne (by decide : (0 : Fin 4) ≠ 1))
  have hcardB : #B = #Z * #Z := card_pairEv (hx.ne (by decide : (0 : Fin 4) ≠ 2))
  have hcardC : #C = #Z * #Z := card_pairEv (hx.ne (by decide : (1 : Fin 4) ≠ 2))
  have hieN : #(A ∪ B ∪ C) + 2 * #T = 3 * (#Z * #Z) := by omega
  have hZlb : 2 * Fintype.card F - 1 ≤ #Z := Zs_pair hr hd
  obtain ⟨u, v, hZeq⟩ := Zs_eq_pair_union hr hd
  have hTle : #T ≤ 2 * Fintype.card F * Fintype.card F :=
    card_tripleEv_le_of_pair_union hZeq (hx.ne (by decide : (0 : Fin 4) ≠ 1))
      (hx.ne (by decide : (0 : Fin 4) ≠ 2)) (hx.ne (by decide : (1 : Fin 4) ≠ 2))
  have hGood : #(A ∪ B ∪ C) ≤ #(Good x E θ) := card_le_card hsub
  have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
  have hZ' : 2 * (Fintype.card F : ℤ) - 1 ≤ (#Z : ℤ) := by omega
  have hprod : (2 * (Fintype.card F : ℤ) - 1) * (2 * Fintype.card F - 1)
      ≤ (#Z : ℤ) * (#Z : ℤ) :=
    mul_le_mul hZ' hZ' (by linarith) (Nat.cast_nonneg _)
  have hieZ : (#(A ∪ B ∪ C) : ℤ) + 2 * (#T : ℤ) = 3 * ((#Z : ℤ) * (#Z : ℤ)) := by
    exact_mod_cast hieN
  have hTleZ : (#T : ℤ) ≤ 2 * (Fintype.card F : ℤ) * Fintype.card F := by
    exact_mod_cast hTle
  have hGoodZ : (#(A ∪ B ∪ C) : ℤ) ≤ (#(Good x E θ) : ℤ) := by
    exact_mod_cast hGood
  nlinarith [hieZ, hTleZ, hGoodZ, hprod, hq']

/-- Exact count of `θ` with `rr θ E = 0` when `dt E ≠ 0`:
`q` if `E 3 = 0`, else `q - 1`. (#4105's `card_rr_zero` is only `≤`.) -/
theorem card_rr_zero_exact (hd : dt E ≠ 0) :
    #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
      = if E 3 = 0 then Fintype.card F else Fintype.card F - 1 := by
  by_cases h3 : E 3 = 0
  · rw [if_pos h3]
    have h12 : E 1 ≠ 0 ∧ E 2 ≠ 0 := by
      have hprod : E 1 * E 2 ≠ 0 := by
        intro h
        apply hd
        simp [dt, h3, h]
      exact ⟨fun h => hprod (by rw [h, zero_mul]),
        fun h => hprod (by rw [h, mul_zero])⟩
    have hEq : (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
        = univ.image (fun t : F => (t, -(E 0 + t * E 1) / E 2)) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      constructor
      · intro h
        refine ⟨a, rfl, ?_⟩
        unfold rr at h
        rw [h3] at h
        rw [div_eq_iff h12.2]
        linear_combination -h
      · rintro ⟨t, rfl, rfl⟩
        unfold rr
        rw [h3, div_mul_cancel₀ _ h12.2]
        ring
    rw [hEq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      card_univ]
  · rw [if_neg h3]
    have hEq : (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
        = (univ.erase (-E 2 / E 3)).image
            (fun t : F => (t, -(E 0 + t * E 1) / (E 2 + t * E 3))) := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase,
        and_true, Prod.mk.injEq]
      constructor
      · intro h
        have hden : E 2 + a * E 3 ≠ 0 := by
          intro hden
          apply hd
          have hrr : E 0 + a * E 1 = 0 := by
            unfold rr at h
            linear_combination h - b * hden
          unfold dt
          linear_combination E 3 * hrr - E 1 * hden
        refine ⟨a, ?_, rfl, ?_⟩
        · intro ha
          apply hden
          rw [ha, div_mul_cancel₀ _ h3]
          ring
        · rw [div_eq_iff hden]
          unfold rr at h
          linear_combination -h
      · rintro ⟨t, ht, rfl, rfl⟩
        have hden : E 2 + t * E 3 ≠ 0 := by
          intro hden
          apply ht
          rw [eq_div_iff h3]
          linear_combination hden
        unfold rr
        field_simp [hden]
        ring
    rw [hEq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      card_erase_of_mem (mem_univ _), card_univ]

/-- `G` as a polynomial in `q` over `ℤ`. -/
theorem Gq_cast {q : ℕ} (hq : 4 ≤ q) :
    ((Gq q : ℕ) : ℤ) = 6 * (q : ℤ) ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q := by
  have h1 : (1 : ℕ) ≤ q := by omega
  have h2 : (2 : ℕ) ≤ q := by omega
  unfold Gq
  push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
  ring

theorem arith_R {q : ℤ} (hq : 4 ≤ q) :
    q ^ 2 ≤ 6 * (q - 1) ^ 2 - 5 * (q - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, q = t + 4 := ⟨q - 4, by ring⟩
  have ht : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht ht]

theorem arith_dt_ne {q : ℤ} :
    6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q
      ≤ (q ^ 2 - q) * (6 * (q - 1) ^ 2 - 5 * (q - 1)) + q * q ^ 2 :=
  le_of_eq (by ring)

theorem arith_dt_zero {q : ℤ} (hq : 4 ≤ q) :
    6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q
      ≤ (q ^ 2 - 2 * q) * (8 * q ^ 2 - 12 * q + 3) + 2 * q * 0 := by
  obtain ⟨t, rfl⟩ : ∃ t : ℤ, q = t + 4 := ⟨q - 4, by ring⟩
  have ht : 0 ≤ t := by linarith
  have h2 := mul_nonneg ht ht
  have h3 := mul_nonneg h2 ht
  have h4 := mul_nonneg h3 ht
  nlinarith [h2, h3, h4]

/-- Main dependent-case bound: every nonzero single table `E` has at
least `G` good challenges `(θ, ℓ)`, for `q ≥ 4`. -/
theorem dependent_total_ge (hx : Function.Injective x) (hE : E ≠ 0)
    (hq : 4 ≤ Fintype.card F) :
    Gq (Fintype.card F) ≤ ∑ θ, #(Good x E θ) := by
  have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
  suffices h : ((Gq (Fintype.card F) : ℕ) : ℤ)
      ≤ ∑ θ, ((#(Good x E θ) : ℕ) : ℤ) by exact_mod_cast h
  rw [Gq_cast hq]
  by_cases hd : dt E = 0
  · refine (arith_dt_zero hq').trans ?_
    refine sum_helper (fun θ => #(Good x E θ))
      (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
      (2 * Fintype.card F) (8 * (Fintype.card F : ℤ) ^ 2 - 12 * Fintype.card F + 3)
      0 ?_ ?_ ?_ ?_
    · have h := card_rr_zero E hE
      rw [if_pos hd] at h
      omega
    · nlinarith [hq', sq_nonneg ((Fintype.card F : ℤ) - 4)]
    · intro θ hθ
      have hr : rr θ.1 θ.2 E ≠ 0 := by simpa using hθ
      exact good_lb_of_dt_zero_rr_ne hx hq hd hr
    · intro θ _
      exact Nat.cast_nonneg _
  · refine (arith_dt_ne (q := (Fintype.card F : ℤ))).trans ?_
    refine sum_helper (fun θ => #(Good x E θ))
      (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
      (Fintype.card F) (6 * ((Fintype.card F : ℤ) - 1) ^ 2 -
        5 * ((Fintype.card F : ℤ) - 1))
      ((Fintype.card F : ℤ) ^ 2) ?_ (arith_R hq') ?_ ?_
    · have h := card_rr_zero E hE
      rw [if_neg hd, add_zero] at h
      omega
    · intro θ hθ
      have hr : rr θ.1 θ.2 E ≠ 0 := by simpa using hθ
      rw [good_card_hyp hx hq hr hd]
      have h1 : (1 : ℕ) ≤ Fintype.card F := by omega
      have hRle : 5 * (Fintype.card F - 1)
          ≤ 6 * (Fintype.card F - 1) ^ 2 := by
        rw [pow_two]
        have hle := Nat.le_mul_self (Fintype.card F - 1)
        omega
      push_cast [Nat.cast_sub h1, Nat.cast_sub hRle]
      ring_nf
      exact le_rfl
    · intro θ hθ
      have hr : rr θ.1 θ.2 E = 0 := by simpa using hθ
      have hEmp : ¬ Emp θ.1 θ.2 E := fun h => hd (emp_dt h)
      rw [good_card_rr_zero_of_nonemp hx hr hEmp]
      push_cast
      ring_nf
      exact le_rfl

/-- Exact total in the `dt E ≠ 0` case, in terms of
`N0 = #{θ | rr θ E = 0}`. -/
theorem dependent_total_eq_of_dt_ne (hx : Function.Injective x)
    (hq : 4 ≤ Fintype.card F) (hd : dt E ≠ 0) :
    ((∑ θ, #(Good x E θ) : ℕ) : ℤ)
      = ((Fintype.card F : ℤ) ^ 2 -
            #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)) *
          (6 * ((Fintype.card F : ℤ) - 1) ^ 2 - 5 * ((Fintype.card F : ℤ) - 1)) +
        #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) *
          (Fintype.card F : ℤ) ^ 2 := by
  set S := univ.filter (fun θ : F × F => rr θ.1 θ.2 E = 0) with hSdef
  have hS : ∀ θ ∈ S, #(Good x E θ) = Fintype.card F * Fintype.card F := by
    intro θ hθ
    have hr : rr θ.1 θ.2 E = 0 := by simpa [hSdef] using hθ
    have hEmp : ¬ Emp θ.1 θ.2 E := fun h => hd (emp_dt h)
    exact good_card_rr_zero_of_nonemp hx hr hEmp
  have hSc : ∀ θ ∈ Sᶜ, #(Good x E θ)
      = 6 * (Fintype.card F - 1) ^ 2 - 5 * (Fintype.card F - 1) := by
    intro θ hθ
    have hr : rr θ.1 θ.2 E ≠ 0 := by simpa [hSdef] using hθ
    exact good_card_hyp hx hq hr hd
  have hsum : (∑ θ, #(Good x E θ))
      = #Sᶜ * (6 * (Fintype.card F - 1) ^ 2 - 5 * (Fintype.card F - 1)) +
        #S * (Fintype.card F * Fintype.card F) := by
    rw [← sum_add_sum_compl S (fun θ => #(Good x E θ)),
      sum_congr rfl hS, sum_congr rfl hSc, sum_const, sum_const,
      smul_eq_mul, smul_eq_mul]
    ring
  have hcard : #Sᶜ = Fintype.card F * Fintype.card F - #S := by
    rw [card_compl, Fintype.card_prod]
  have hSle : #S ≤ Fintype.card F * Fintype.card F := by
    have h := card_le_univ S
    rwa [Fintype.card_prod] at h
  have h1 : (1 : ℕ) ≤ Fintype.card F := by omega
  have hRle : 5 * (Fintype.card F - 1) ≤ 6 * (Fintype.card F - 1) ^ 2 := by
    rw [pow_two]
    have hle := Nat.le_mul_self (Fintype.card F - 1)
    omega
  rw [hsum, hcard]
  push_cast [Nat.cast_sub hSle, Nat.cast_sub h1, Nat.cast_sub hRle]
  ring

/-- Equality case: for `dt E ≠ 0`, the total is exactly `G` iff `E 3 = 0`
(then `N0 = q`; otherwise `N0 = q - 1` and the total exceeds `G` by
`6(q-1)^2 - 5(q-1) - q^2 > 0`). -/
theorem dependent_total_eq_Gq_iff (hx : Function.Injective x)
    (hq : 4 ≤ Fintype.card F) (hd : dt E ≠ 0) :
    (∑ θ, #(Good x E θ)) = Gq (Fintype.card F) ↔ E 3 = 0 := by
  have htot := dependent_total_eq_of_dt_ne hx hq hd
  have hN := card_rr_zero_exact (E := E) hd
  have hG := Gq_cast hq
  have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
  constructor
  · intro hsum
    by_contra h3
    rw [if_neg h3] at hN
    have h1 : (1 : ℕ) ≤ Fintype.card F := by omega
    have hN' : ((#(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) : ℕ) : ℤ)
        = (Fintype.card F : ℤ) - 1 := by
      rw [hN, Nat.cast_sub h1, Nat.cast_one]
    have hsum' : ((∑ θ, #(Good x E θ) : ℕ) : ℤ)
        = ((Gq (Fintype.card F) : ℕ) : ℤ) := by exact_mod_cast hsum
    rw [htot, hG, hN'] at hsum'
    have hpos : 0 < 5 * (Fintype.card F : ℤ) ^ 2 - 17 * Fintype.card F + 11 := by
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (Fintype.card F : ℤ) - 4 by linarith)
        (show (0 : ℤ) ≤ (Fintype.card F : ℤ) - 4 by linarith), hq']
    nlinarith [hsum', hpos]
  · intro h3
    rw [if_pos h3] at hN
    have hcast : ((∑ θ, #(Good x E θ) : ℕ) : ℤ)
        = ((Gq (Fintype.card F) : ℕ) : ℤ) := by
      rw [htot, hG, hN]
      push_cast
      ring
    exact_mod_cast hcast


end Dependent

section DependentGlue

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem exists_complement_pair (m n : Fin 4) (h : m ≠ n) :
    ∃ i j : Fin 4, i ≠ j ∧ i ≠ m ∧ i ≠ n ∧ j ≠ m ∧ j ≠ n := by
  revert m n; decide

/-- Single-table good lines are contained in the pair-event union for dependent α, β. -/
theorem good_subset_goodUnion {x : Fin 4 → F} {E : Fin 4 → F} {a b : F} (θ : F × F) :
    Good x E θ ⊆ goodUnion x (a • E) (b • E) θ := by
  classical
  intro ℓ hℓ
  simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ
  obtain ⟨m, hm, n, hn, hmn⟩ := Finset.one_lt_card.mp (by omega : 1 <
    #(Finset.univ.filter fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm hn
  obtain ⟨i, j, hij, him, hin, hjm, hjn⟩ := exists_complement_pair m n hmn
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, i, j, m, n, hij, him, hin, hjm, hjn,
    hmn, ?_, ?_⟩
  · by_cases hc : a + (x m + x i + x j) * b = 0
    · have : a • E + (x m + x i + x j) • (b • E) = 0 := by
        rw [← mul_smul, ← add_smul, hc, zero_smul]
      rw [this, Zs_zero]; exact Finset.mem_univ _
    · have : a • E + (x m + x i + x j) • (b • E) =
          (a + (x m + x i + x j) * b) • E := by
        rw [← mul_smul, ← add_smul]
      rw [this, Zs_smul hc]; exact hm
  · by_cases hc : a + (x n + x i + x j) * b = 0
    · have : a • E + (x n + x i + x j) • (b • E) = 0 := by
        rw [← mul_smul, ← add_smul, hc, zero_smul]
      rw [this, Zs_zero]; exact Finset.mem_univ _
    · have : a • E + (x n + x i + x j) • (b • E) =
          (a + (x n + x i + x j) * b) • E := by
        rw [← mul_smul, ← add_smul]
      rw [this, Zs_smul hc]; exact hn

/-- The dependent interface `hdep`, proven. -/
theorem dependent_interface (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (x : Fin 4 → F) (hx : Function.Injective x) (hq : 4 ≤ Fintype.card F)
    (α β : Fin 4 → F)
    (hdep : (∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨
      (α = 0 ∧ β = 0)) :
    Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ) := by
  classical
  rcases hdep with ⟨E, a, b, hE, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact le_trans (dependent_total_ge hx hE hq)
      (Finset.sum_le_sum fun θ _ => Finset.card_le_card (good_subset_goodUnion θ))
  · have hunion : ∀ θ : F × F, goodUnion x 0 0 θ = Finset.univ := by
      intro θ
      apply Finset.eq_univ_of_forall
      intro ℓ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ, 0, 1, 2, 3, by decide, by decide,
        by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> simp [pairGood, Zs_zero]
    rw [Finset.sum_congr rfl (fun θ _ => congrArg Finset.card (hunion θ))]
    simp only [Finset.card_univ, Fintype.card_prod]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
    unfold Gq
    have hq' : (4 : ℤ) ≤ Fintype.card F := by exact_mod_cast hq
    have hcast : ((Fintype.card F ^ 3 + Fintype.card F * (Fintype.card F - 1) ^ 2 +
        6 * Fintype.card F * (Fintype.card F - 1) ^ 2 * (Fintype.card F - 2) : ℕ) : ℤ) ≤
        (Fintype.card F * Fintype.card F) * (Fintype.card F * Fintype.card F *
          (Fintype.card F * Fintype.card F)) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
        Nat.cast_sub (by omega : 2 ≤ Fintype.card F)]
      nlinarith [sq_nonneg ((Fintype.card F : ℤ) - 4), hq']
    exact_mod_cast hcast

end DependentGlue

/-- Candidate 1 conditional only on the §4 independent-case interface. -/
theorem result_of_h4
    (h4 : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : Fin 4 → F),
      Function.Injective x → 4 ≤ Fintype.card F →
      ∀ α β : Fin 4 → F, ¬ ((∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨
        (α = 0 ∧ β = 0)) →
      Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ)) :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι : Type) [Fintype ι]
      (domain : ι ↪ F), Fintype.card ι = 4 → 4 ≤ Fintype.card F →
      ReedSolomon.foldingMcaError domain 2 1 2 =
        ENNReal.ofReal (((Fintype.card F : ℝ) ^ 6 -
          ((Fintype.card F : ℝ) ^ 3 + (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 +
            6 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 *
              ((Fintype.card F : ℝ) - 2))) / (Fintype.card F : ℝ) ^ 6) :=
  result_of_interfaces (fun F _ _ _ x hx hq α β h => dependent_interface F x hx hq α β h) h4


section S4

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {x α β : Fin 4 → F} {θ : F × F}

/-- Linear independence of the pencil generators, in elementary form. -/
private def Ind (α β : Fin 4 → F) : Prop :=
  ∀ a b : F, a • α + b • β = 0 → a = 0 ∧ b = 0

/-- Error table `E_τ = α + τβ` with `τ = S - x_k`, `S = x₀+x₁+x₂+x₃`. -/
private def tab (x α β : Fin 4 → F) (k : Fin 4) : Fin 4 → F :=
  α + ((x 0 + x 1 + x 2 + x 3) - x k) • β

private def Ac (θ : F × F) (E : Fin 4 → F) : F := E 2 + θ.1 * E 3
private def Bc (θ : F × F) (E : Fin 4 → F) : F := E 1 + θ.2 * E 3

/-- Base locus `BL_θ = Z_θ(α) ∩ Z_θ(β)`. -/
private def BLs (θ : F × F) (α β : Fin 4 → F) : Finset (F × F) :=
  Zs θ.1 θ.2 α ∩ Zs θ.1 θ.2 β

/-- Pair event `{m,n}`: `y_m ∈ Z_θ(E_{τ_n})`, `y_n ∈ Z_θ(E_{τ_m})`. -/
private def Ev (x α β : Fin 4 → F) (θ : F × F) (m n : Fin 4) :
    Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∧
    pt ℓ (x n) ∈ Zs θ.1 θ.2 (tab x α β m)

private theorem mem_Ev {ℓ : (F × F) × (F × F)} {m n : Fin 4} :
    ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∧
      pt ℓ (x n) ∈ Zs θ.1 θ.2 (tab x α β m) := by
  simp [Ev]

private theorem Ev_symm (m n : Fin 4) : Ev x α β θ m n = Ev x α β θ n m := by
  ext ℓ; rw [mem_Ev, mem_Ev, and_comm]

private theorem Ind.ne_zero_left (h : Ind α β) : α ≠ 0 := by
  intro hα; exact one_ne_zero (h 1 0 (by simp [hα])).1
private theorem Ind.ne_zero_right (h : Ind α β) : β ≠ 0 := by
  intro hβ; exact one_ne_zero (h 0 1 (by simp [hβ])).2

/-- A nonzero linear combination of independent tables is nonzero. -/
private theorem Ind.combo_ne_zero (h : Ind α β) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    a • α + b • β ≠ 0 := by
  intro h0; rcases h a b h0 with ⟨rfl, rfl⟩; simp at hab

private theorem tab_ne_zero (h : Ind α β) (k : Fin 4) : tab x α β k ≠ 0 := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp]
  exact h.combo_ne_zero (Or.inl one_ne_zero)

private theorem tau_ne (hx : Function.Injective x) {k l : Fin 4} (hkl : k ≠ l) :
    (x 0 + x 1 + x 2 + x 3) - x k ≠ (x 0 + x 1 + x 2 + x 3) - x l := by
  intro h; exact hkl (hx (by linear_combination -h))

/-- Distinct tables are not proportional. -/
private theorem tab_not_prop (hx : Function.Injective x) (h : Ind α β)
    {k l : Fin 4} (hkl : k ≠ l) (s : F) : tab x α β l ≠ s • tab x α β k := by
  intro heq
  have h0 : (1 - s) • α + (((x 0 + x 1 + x 2 + x 3) - x l) -
      s * ((x 0 + x 1 + x 2 + x 3) - x k)) • β = 0 := by
    have hid : (1 - s) • α + (((x 0 + x 1 + x 2 + x 3) - x l) -
        s * ((x 0 + x 1 + x 2 + x 3) - x k)) • β =
        tab x α β l - s • tab x α β k := by rw [tab, tab]; module
    rw [hid, heq, sub_self]
  obtain ⟨h1, h2⟩ := h _ _ h0
  have hs : s = 1 := by linear_combination -h1
  rw [hs, one_mul] at h2
  exact tau_ne hx hkl (by linear_combination -h2)

/-- `gv` expansion: `rr·pp' + A·p + B·p' + E₃`. -/
private theorem gv_expand (θ : F × F) (E : Fin 4 → F) (p p' : F) :
    gv θ.1 θ.2 E p p' = rr θ.1 θ.2 E * p * p' + Ac θ E * p + Bc θ E * p' + E 3 := by
  unfold gv rr Ac Bc; ring

private theorem rr_combo (θ : F × F) (a b : F) :
    rr θ.1 θ.2 (a • α + b • β) = a * rr θ.1 θ.2 α + b * rr θ.1 θ.2 β := by
  unfold rr; simp; ring
private theorem Ac_combo (θ : F × F) (a b : F) :
    Ac θ (a • α + b • β) = a * Ac θ α + b * Ac θ β := by
  unfold Ac; simp; ring
private theorem Bc_combo (θ : F × F) (a b : F) :
    Bc θ (a • α + b • β) = a * Bc θ α + b * Bc θ β := by
  unfold Bc; simp; ring

private theorem rr_tab (θ : F × F) (k : Fin 4) :
    rr θ.1 θ.2 (tab x α β k) =
      rr θ.1 θ.2 α + ((x 0 + x 1 + x 2 + x 3) - x k) * rr θ.1 θ.2 β := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, rr_combo]; ring
private theorem Ac_tab (θ : F × F) (k : Fin 4) :
    Ac θ (tab x α β k) =
      Ac θ α + ((x 0 + x 1 + x 2 + x 3) - x k) * Ac θ β := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, Ac_combo]; ring
private theorem Bc_tab (θ : F × F) (k : Fin 4) :
    Bc θ (tab x α β k) =
      Bc θ α + ((x 0 + x 1 + x 2 + x 3) - x k) * Bc θ β := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, Bc_combo]; ring

/-- `dt(α + τβ)` is quadratic in `τ`. -/
private theorem dt_combo (a b : F) :
    dt (a • α + b • β) = a ^ 2 * dt α +
      a * b * (α 0 * β 3 + α 3 * β 0 - α 1 * β 2 - α 2 * β 1) + b ^ 2 * dt β := by
  unfold dt; simp; ring

private theorem mem_BLs {P : F × F} :
    P ∈ BLs θ α β ↔ gv θ.1 θ.2 α P.1 P.2 = 0 ∧ gv θ.1 θ.2 β P.1 P.2 = 0 := by
  simp [BLs, mem_Zs]

/-- Base points lie in every table conic. -/
private theorem BLs_subset_tab (k : Fin 4) :
    BLs θ α β ⊆ Zs θ.1 θ.2 (tab x α β k) := by
  intro P hP
  rw [mem_BLs] at hP
  rw [mem_Zs, tab, show gv θ.1 θ.2 (α + ((x 0 + x 1 + x 2 + x 3) - x k) • β) P.1 P.2 =
      gv θ.1 θ.2 α P.1 P.2 + ((x 0 + x 1 + x 2 + x 3) - x k) * gv θ.1 θ.2 β P.1 P.2 by
    unfold gv; simp; ring, hP.1, hP.2]; ring

/-- Two distinct table conics meet exactly in the base locus. -/
private theorem tab_inter_eq_BLs (hx : Function.Injective x) {k l : Fin 4}
    (hkl : k ≠ l) :
    Zs θ.1 θ.2 (tab x α β k) ∩ Zs θ.1 θ.2 (tab x α β l) = BLs θ α β := by
  apply Subset.antisymm _ (fun P hP => mem_inter.mpr
    ⟨BLs_subset_tab k hP, BLs_subset_tab l hP⟩)
  intro P hP
  obtain ⟨hk, hl⟩ := mem_inter.mp hP
  rw [mem_Zs] at hk hl
  rw [mem_BLs]
  have hτ : ((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k) ≠ 0 :=
    sub_ne_zero.mpr (tau_ne hx (Ne.symm hkl))
  have hgv : ∀ τ : F, gv θ.1 θ.2 (α + τ • β) P.1 P.2 =
      gv θ.1 θ.2 α P.1 P.2 + τ * gv θ.1 θ.2 β P.1 P.2 := fun τ => by
    unfold gv; simp; ring
  rw [tab, hgv] at hk
  rw [tab, hgv] at hl
  constructor
  · have : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        gv θ.1 θ.2 α P.1 P.2 = 0 := by
      linear_combination ((x 0 + x 1 + x 2 + x 3) - x l) * hk -
        ((x 0 + x 1 + x 2 + x 3) - x k) * hl
    exact (mul_eq_zero.mp this).resolve_left hτ
  · have : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        gv θ.1 θ.2 β P.1 P.2 = 0 := by linear_combination hl - hk
    exact (mul_eq_zero.mp this).resolve_left hτ

/-- `|BL_θ| ≤ 2` when some table has `dt ≠ 0`. -/
private theorem card_BLs_le (hx : Function.Injective x) (h : Ind α β)
    {k : Fin 4} (hk : dt (tab x α β k) ≠ 0) : #(BLs θ α β) ≤ 2 := by
  obtain ⟨l, hkl⟩ : ∃ l : Fin 4, k ≠ l := by
    by_cases h0 : k = 0
    · exact ⟨1, by rw [h0]; decide⟩
    · exact ⟨0, h0⟩
  rw [← tab_inter_eq_BLs hx hkl]
  exact Zs_BL hk (fun s => tab_not_prop hx h hkl s) θ.1 θ.2

/-- Event size is the product of the two table-conic sizes. -/
private theorem card_Ev (hx : Function.Injective x) {m n : Fin 4} (hmn : m ≠ n) :
    #(Ev x α β θ m n) = #(Zs θ.1 θ.2 (tab x α β n)) * #(Zs θ.1 θ.2 (tab x α β m)) := by
  rw [Ev]
  exact card_line_prod (hx.ne hmn) _ _

attribute [local instance] Classical.propDecidable in
/-- Table-conic size lower bounds (Lemma 1.1(i), lower-bound form). -/
private theorem Zs_tab_lb (h : Ind α β) (k : Fin 4) :
    (if Emp θ.1 θ.2 (tab x α β k) then 0
     else if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
       then 2 * Fintype.card F - 1
     else if rr θ.1 θ.2 (tab x α β k) = 0 then Fintype.card F
     else Fintype.card F - 1) ≤ #(Zs θ.1 θ.2 (tab x α β k)) := by
  by_cases hEmp : Emp θ.1 θ.2 (tab x α β k)
  · rw [if_pos hEmp]; exact Nat.zero_le _
  · rw [if_neg hEmp]
    by_cases hcross : dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
    · rw [if_pos hcross]; exact Zs_pair hcross.2 hcross.1
    · rw [if_neg hcross]
      by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
      · rw [if_pos hrr]
        have hmn : (tab x α β k) 2 + θ.1 * (tab x α β k) 3 ≠ 0 ∨
            (tab x α β k) 1 + θ.2 * (tab x α β k) 3 ≠ 0 := by
          by_contra hc; push Not at hc; exact hEmp ⟨hc.1, hc.2, hrr⟩
        exact (Zs_line hrr hmn).ge
      · rw [if_neg hrr]; exact Zs_nonemp hEmp

/-- Empty table conic has size `0`. -/
private theorem Zs_emp_card (h : Ind α β) {k : Fin 4}
    (hEmp : Emp θ.1 θ.2 (tab x α β k)) : #(Zs θ.1 θ.2 (tab x α β k)) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_Zs, gv_expand] at hP
  have hEmp' := hEmp
  obtain ⟨h1, h2, h3⟩ := hEmp
  rw [show Ac θ (tab x α β k) = 0 from h1, show Bc θ (tab x α β k) = 0 from h2, h3] at hP
  simp at hP
  exact tab_ne_zero h k (emp_e3 hEmp' hP)

/-- At most one table is empty at a given `θ`. -/
private theorem emp_unique (hx : Function.Injective x) (h : Ind α β)
    {k l : Fin 4} (hkl : k ≠ l)
    (hk : Emp θ.1 θ.2 (tab x α β k)) (hl : Emp θ.1 θ.2 (tab x α β l)) : False := by
  -- An empty table is a multiple of `(θ₁θ₂, -θ₂, -θ₁, 1)`.
  have hform : ∀ (E : Fin 4 → F), Emp θ.1 θ.2 E → E ≠ 0 →
      E = (E 3) • ![θ.1 * θ.2, -θ.2, -θ.1, 1] := by
    intro E hE hE0
    have hE' := hE
    obtain ⟨h1, h2, h3⟩ := hE
    have e3 : E 3 ≠ 0 := fun he => hE0 (emp_e3 hE' he)
    have e2 : E 2 = -θ.1 * E 3 := by linear_combination h1
    have e1 : E 1 = -θ.2 * E 3 := by linear_combination h2
    have e0 : E 0 = θ.1 * θ.2 * E 3 := by
      unfold rr at h3; linear_combination h3 - θ.1 * e1 - θ.2 * e2
    funext i; fin_cases i <;> simp [e0, e1, e2] <;> ring
  have hk3 : (tab x α β k) 3 ≠ 0 :=
    fun he => tab_ne_zero h k (emp_e3 hk he)
  have hprop : tab x α β l = ((tab x α β l) 3 / (tab x α β k) 3) • tab x α β k := by
    rw [hform _ hk (tab_ne_zero h k), hform _ hl (tab_ne_zero h l), smul_smul]
    congr 1; simp; field_simp
  exact tab_not_prop hx h hkl _ hprop

/-- `R0` values of `θ`: `rr_α = rr_β = 0`. -/
private def R0 (θ : F × F) (α β : Fin 4 → F) : Prop :=
  rr θ.1 θ.2 α = 0 ∧ rr θ.1 θ.2 β = 0

/-- Number of tables with `dt = 0`. -/
private def ndt0 (x α β : Fin 4 → F) : ℕ :=
  #(univ.filter fun k : Fin 4 => dt (tab x α β k) = 0)

private theorem sum_x_of_distinct {i j m n : Fin 4} (hij : i ≠ j) (him : i ≠ m)
    (hin : i ≠ n) (hjm : j ≠ m) (hjn : j ≠ n) (hmn : m ≠ n) :
    x i + x j + x m + x n = x 0 + x 1 + x 2 + x 3 := by
  have hcard : #({i, j, m, n} : Finset (Fin 4)) = 4 := by
    rw [card_insert_of_notMem (by simp [hij, him, hin]),
      card_insert_of_notMem (by simp [hjm, hjn]), card_pair hmn]
  have huniv : ({i, j, m, n} : Finset (Fin 4)) = univ :=
    eq_univ_of_card _ (by rw [hcard]; simp)
  have hsum := congrArg (fun s : Finset (Fin 4) => ∑ k ∈ s, x k) huniv
  rw [Fin.sum_univ_four] at hsum
  rw [sum_insert (by simp [hij, him, hin]), sum_insert (by simp [hjm, hjn]),
    sum_pair hmn] at hsum
  linear_combination hsum

/-- The good union is the union of the six pair events. -/
private theorem goodUnion_eq_biUnion :
  goodUnion x α β θ = pairs4.biUnion (fun p => Ev x α β θ p.1 p.2) := by
  classical
  ext (ℓ : (F × F) × (F × F))
  constructor
  · intro hℓ
    have hℓ2 := hℓ
    simp only [goodUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hℓ2
    obtain ⟨i, hℓ2⟩ := hℓ2
    obtain ⟨j, hℓ2⟩ := hℓ2
    obtain ⟨m, hℓ2⟩ := hℓ2
    obtain ⟨n, hℓ2⟩ := hℓ2
    have hij : i ≠ j := hℓ2.1
    have him : i ≠ m := hℓ2.2.1
    have hin : i ≠ n := hℓ2.2.2.1
    have hjm : j ≠ m := hℓ2.2.2.2.1
    have hjn : j ≠ n := hℓ2.2.2.2.2.1
    have hmn : m ≠ n := hℓ2.2.2.2.2.2.1
    have hpair : pairGood x α β θ ℓ i j m n := hℓ2.2.2.2.2.2.2
    have hsum := sum_x_of_distinct (x := x) hij him hin hjm hjn hmn
    have hEv : ℓ ∈ Ev x α β θ m n := by
      rw [mem_Ev]
      obtain ⟨h1, h2⟩ := hpair
      refine ⟨?_, ?_⟩
      · have htab : α + (x m + x i + x j) • β = tab x α β n := by
          rw [tab]; congr 1; congr 1; linear_combination hsum
        rwa [htab] at h1
      · have htab : α + (x n + x i + x j) • β = tab x α β m := by
          rw [tab]; congr 1; congr 1; linear_combination hsum
        rwa [htab] at h2
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(m, n),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, hEv⟩
    · rw [Ev_symm m n] at hEv
      exact Finset.mem_biUnion.mpr ⟨(n, m),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hEv⟩
  · intro hℓ
    obtain ⟨p, hp, hEv⟩ := Finset.mem_biUnion.mp hℓ
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hmn : p.1 ≠ p.2 := ne_of_lt hlt
    obtain ⟨i, j, hij, him, hin, hjm, hjn⟩ := exists_complement_pair p.1 p.2 hmn
    have hsum := sum_x_of_distinct (x := x) hij him hin hjm hjn hmn
    rw [mem_Ev] at hEv
    unfold goodUnion
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, j, p.1, p.2, hij, him,
      hin, hjm, hjn, hmn, ?_, ?_⟩
    · have htab : α + (x p.1 + x i + x j) • β = tab x α β p.2 := by
        rw [tab]; congr 1; congr 1; linear_combination hsum
      rw [htab]; exact hEv.1
    · have htab : α + (x p.2 + x i + x j) • β = tab x α β p.1 := by
        rw [tab]; congr 1; congr 1; linear_combination hsum
      rw [htab]; exact hEv.2

/-- Two distinct tables with `rr = 0` force `R0`. -/
private theorem R0_of_rr_tab (hx : Function.Injective x) {k l : Fin 4} (hkl : k ≠ l)
    (hk : rr θ.1 θ.2 (tab x α β k) = 0) (hl : rr θ.1 θ.2 (tab x α β l) = 0) :
    R0 θ α β := by
  rw [rr_tab θ] at hk hl
  have hτ : ((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k) ≠ 0 :=
    sub_ne_zero.mpr (tau_ne hx (Ne.symm hkl))
  constructor
  · have h1 : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        rr θ.1 θ.2 α = 0 := by
      linear_combination ((x 0 + x 1 + x 2 + x 3) - x l) * hk -
        ((x 0 + x 1 + x 2 + x 3) - x k) * hl
    exact (mul_eq_zero.mp h1).resolve_left hτ
  · have h1 : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
        rr θ.1 θ.2 β = 0 := by linear_combination hl - hk
    exact (mul_eq_zero.mp h1).resolve_left hτ

/-- Off `R0`, at most one table has `rr = 0`. -/
private theorem rr_tab_ne_of_ne (hx : Function.Injective x) (hR0 : ¬ R0 θ α β)
    {k l : Fin 4} (hkl : k ≠ l) (hk : rr θ.1 θ.2 (tab x α β k) = 0) :
    rr θ.1 θ.2 (tab x α β l) ≠ 0 :=
  fun hl => hR0 (R0_of_rr_tab hx hkl hk hl)

/-- Two `dt ≠ 0` tables exist when `ndt0 ≤ 2`. -/
private theorem exists_two_dt_ne (h : ndt0 x α β ≤ 2) :
    ∃ k l : Fin 4, k ≠ l ∧ dt (tab x α β k) ≠ 0 ∧ dt (tab x α β l) ≠ 0 := by
  classical
  have hcard : 2 ≤ #(univ.filter fun k : Fin 4 => ¬ dt (tab x α β k) = 0) := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (p := fun k : Fin 4 => dt (tab x α β k) = 0)
    simp only [card_univ, Fintype.card_fin] at h1
    unfold ndt0 at h
    omega
  obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp (show 1 < #(univ.filter fun k : Fin 4 => ¬ dt (tab x α β k) = 0) by omega)
  exact ⟨k, l, hkl, (Finset.mem_filter.mp hk).2, (Finset.mem_filter.mp hl).2⟩

/-- Off `R0`, some table has `dt ≠ 0` and `rr ≠ 0` (given two `dt ≠ 0` tables). -/
private theorem exists_dt_rr (hx : Function.Injective x) (hR0 : ¬ R0 θ α β)
    {k l : Fin 4} (hkl : k ≠ l) (hk : dt (tab x α β k) ≠ 0)
    (hl : dt (tab x α β l) ≠ 0) :
    ∃ m : Fin 4, dt (tab x α β m) ≠ 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 := by
  by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
  · exact ⟨l, hl, rr_tab_ne_of_ne hx hR0 hkl hrr⟩
  · exact ⟨k, hk, hrr⟩

/-- A nonzero quadratic has at most two roots. -/
private theorem card_quad_roots_le {c0 c1 c2 : F} (h : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0)) :
    #(univ.filter fun t : F => c0 + c1 * t + c2 * t ^ 2 = 0) ≤ 2 := by
  by_contra hc
  obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.mp (not_le.mp hc)
  simp only [mem_filter, mem_univ, true_and] at ha hb hc'
  obtain ⟨h2, h1, h0⟩ := three_roots hab hac hbc ha hb hc'
  exact h ⟨h0, h1, h2⟩

attribute [local instance] Classical.propDecidable in
/-- At most two `R0` values of `θ` (given a `dt ≠ 0` table). -/
private theorem card_R0_le (hx : Function.Injective x) (h : Ind α β)
    {k : Fin 4} (hk : dt (tab x α β k) ≠ 0) :
    #(univ.filter fun θ : F × F => R0 θ α β) ≤ 2 := by
  obtain ⟨l, hkl⟩ : ∃ l : Fin 4, k ≠ l := by
    by_cases h0 : k = 0
    · exact ⟨1, by rw [h0]; decide⟩
    · exact ⟨0, h0⟩
  set E := tab x α β k with hE
  set E' := tab x α β l with hE'
  -- Quadratic whose roots contain all `θ₁` at `R0` values.
  set c0 : F := E 0 * E' 2 - E 2 * E' 0 with hc0
  set c1 : F := E 0 * E' 3 + E 1 * E' 2 - E 2 * E' 1 - E 3 * E' 0 with hc1
  set c2 : F := E 1 * E' 3 - E 3 * E' 1 with hc2
  have hquad : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
    rintro ⟨h0, h1, h2⟩
    -- Then `E'` is proportional to `E`, contradicting independence.
    set s : F := E 3 * E' 0 - E 1 * E' 2 with hs
    simp only [hc0, hc1, hc2, hs] at h0 h1 h2
    have hentry : ∀ i : Fin 4, dt E * E' i = E i * s := by
      intro i
      fin_cases i
      · show dt E * E' 0 = E 0 * s
        unfold dt; rw [hs]; linear_combination E 1 * h0
      · show dt E * E' 1 = E 1 * s
        unfold dt; rw [hs]; linear_combination E 1 * h1 - E 0 * h2
      · show dt E * E' 2 = E 2 * s
        unfold dt; rw [hs]; linear_combination E 3 * h0
      · show dt E * E' 3 = E 3 * s
        unfold dt; rw [hs]; linear_combination E 3 * h1 - E 2 * h2
    have hprop : E' = (s / dt E) • E := by
      funext i
      have hi := hentry i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hk]
      linear_combination hi
    exact tab_not_prop hx h hkl (s / dt E) hprop
  refine (card_le_card_of_injOn Prod.fst ?_ ?_).trans (card_quad_roots_le hquad)
  · -- `θ₁` is a root of the quadratic at `R0` values.
    rintro ⟨t1, t2⟩ hθ
    have hθ := (Finset.mem_filter.mp hθ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    show c0 + c1 * t1 + c2 * t1 ^ 2 = 0
    have hrr : rr t1 t2 E = 0 := by
      rw [hE, rr_tab (t1, t2), hθ.1, hθ.2]; ring
    have hrr' : rr t1 t2 E' = 0 := by
      rw [hE', rr_tab (t1, t2), hθ.1, hθ.2]; ring
    unfold rr at hrr hrr'
    have hcross : (E 0 + t1 * E 1) * (E' 2 + t1 * E' 3) -
        (E 2 + t1 * E 3) * (E' 0 + t1 * E' 1) = 0 := by
      linear_combination (E' 2 + t1 * E' 3) * hrr - (E 2 + t1 * E 3) * hrr'
    linear_combination hcross
  · -- `θ₂` is determined by `θ₁` at `R0` values.
    rintro ⟨t1, t2⟩ hθ ⟨t1', t2'⟩ hθ' hfst
    have hθ := (Finset.mem_filter.mp hθ).2
    have hθ' := (Finset.mem_filter.mp hθ').2
    change t1 = t1' at hfst
    subst hfst
    have hrr : rr t1 t2 E = 0 := by
      rw [hE, rr_tab (t1, t2), hθ.1, hθ.2]; ring
    have hrr' : rr t1 t2' E = 0 := by
      rw [hE, rr_tab (t1, t2'), hθ'.1, hθ'.2]; ring
    unfold rr at hrr hrr'
    have hcoeff : E 2 + t1 * E 3 ≠ 0 := by
      intro hc
      apply hk
      have hconst : E 0 + t1 * E 1 = 0 := by linear_combination hrr - t2 * hc
      unfold dt
      linear_combination E 3 * hconst - E 1 * hc
    have h1 : (t2 - t2') * (E 2 + t1 * E 3) = 0 := by linear_combination hrr - hrr'
    have h2 : t2 = t2' :=
      sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcoeff)
    rw [h2]

attribute [local instance] Classical.propDecidable in
/-- Empty-`θ` count is at most `ndt0`. -/
private theorem card_emp_le (h : Ind α β) :
    #(univ.filter fun θ : F × F => ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)) ≤
      ndt0 x α β := by
  classical
  have hsub : (univ.filter fun θ : F × F => ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)) ⊆
      (univ.filter fun k : Fin 4 => dt (tab x α β k) = 0).biUnion
        (fun k => univ.filter fun θ : F × F => Emp θ.1 θ.2 (tab x α β k)) := by
    intro θ hθ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    obtain ⟨k, hk⟩ := hθ
    refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, emp_dt hk⟩,
      mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  unfold ndt0
  refine (sum_le_sum fun k _ => card_emp (tab x α β k) (tab_ne_zero h k)).trans ?_
  simp

/-- Coefficients of `t ↦ gv_θ(E, ℓ(t))` as a quadratic in `t`. -/
private def gvCoeff (θ : F × F) (E : Fin 4 → F) (ℓ : (F × F) × (F × F)) :
    F × F × F :=
  (gv θ.1 θ.2 E ℓ.1.1 ℓ.2.1,
   (rr θ.1 θ.2 E * ℓ.2.1 + Ac θ E) * ℓ.1.2 +
     (rr θ.1 θ.2 E * ℓ.1.1 + Bc θ E) * ℓ.2.2,
   rr θ.1 θ.2 E * ℓ.1.2 * ℓ.2.2)

private theorem gv_pt (θ : F × F) (E : Fin 4 → F) (ℓ : (F × F) × (F × F)) (t : F) :
    gv θ.1 θ.2 E (pt ℓ t).1 (pt ℓ t).2 =
      (gvCoeff θ E ℓ).1 + (gvCoeff θ E ℓ).2.1 * t + (gvCoeff θ E ℓ).2.2 * t ^ 2 := by
  unfold gvCoeff pt
  rw [gv_expand]
  unfold Ac Bc rr gv
  ring

/-- A nonconstant line takes distinct values at distinct parameters. -/
private theorem pt_inj_of_nonconst {ℓ : (F × F) × (F × F)} {a b : F} (hab : a ≠ b)
    (hnc : ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)) : pt ℓ a ≠ pt ℓ b := by
  intro h
  apply hnc
  have h1 : ℓ.1.2 * (a - b) = 0 := by
    have := congrArg Prod.fst h
    simp only [pt] at this
    linear_combination this
  have h2 : ℓ.2.2 * (a - b) = 0 := by
    have := congrArg Prod.snd h
    simp only [pt] at this
    linear_combination this
  exact ⟨(mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hab),
    (mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hab)⟩

/-- Star lemma: two adjacent events at a nonconstant line force the star
centred at the common vertex, and exclude all leaf events. -/
private theorem star_of_adjacent (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) {ℓ : (F × F) × (F × F)} {m n p r : Fin 4}
    (hmn : m ≠ n) (hmp : m ≠ p) (hmr : m ≠ r) (hnp : n ≠ p) (hnr : n ≠ r)
    (hpr : p ≠ r) (h1 : ℓ ∈ Ev x α β θ m n) (h2 : ℓ ∈ Ev x α β θ m p)
    (hnc : ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)) :
    ℓ ∈ Ev x α β θ m r ∧ pt ℓ (x m) ∈ BLs θ α β ∧
      (∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m)) ∧
      (∀ a b : Fin 4, a ≠ m → b ≠ m → a ≠ b → ℓ ∉ Ev x α β θ a b) := by
  rw [mem_Ev] at h1 h2
  have hmBL : pt ℓ (x m) ∈ BLs θ α β := by
    have hmem : pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∩ Zs θ.1 θ.2 (tab x α β p) :=
      Finset.mem_inter.mpr ⟨h1.1, h2.1⟩
    rwa [tab_inter_eq_BLs hx hnp] at hmem
  have hall : ∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m) := by
    intro j
    rw [mem_Zs, gv_pt]
    have hroot : ∀ t : F, t = x m ∨ t = x n ∨ t = x p →
        (gvCoeff θ (tab x α β m) ℓ).1 + (gvCoeff θ (tab x α β m) ℓ).2.1 * t +
          (gvCoeff θ (tab x α β m) ℓ).2.2 * t ^ 2 = 0 := by
      intro t ht
      rcases ht with rfl | rfl | rfl
      · rw [← gv_pt]
        exact (mem_Zs.mp (BLs_subset_tab m hmBL))
      · rw [← gv_pt]; exact mem_Zs.mp h1.2
      · rw [← gv_pt]; exact mem_Zs.mp h2.2
    obtain ⟨hc2, hc1, hc0⟩ := three_roots (hx.ne hmn) (hx.ne hmp) (hx.ne hnp)
      (hroot _ (Or.inl rfl)) (hroot _ (Or.inr (Or.inl rfl)))
      (hroot _ (Or.inr (Or.inr rfl)))
    rw [hc0, hc1, hc2]; ring
  refine ⟨?_, hmBL, hall, ?_⟩
  · rw [mem_Ev]
    exact ⟨BLs_subset_tab r hmBL, hall r⟩
  · intro a b ham hbm hab hleaf
    rw [mem_Ev] at hleaf
    have haBL : pt ℓ (x a) ∈ BLs θ α β := by
      have hmem : pt ℓ (x a) ∈ Zs θ.1 θ.2 (tab x α β m) ∩ Zs θ.1 θ.2 (tab x α β b) :=
        Finset.mem_inter.mpr ⟨hall a, hleaf.1⟩
      rwa [tab_inter_eq_BLs hx (Ne.symm hbm)] at hmem
    have hbBL : pt ℓ (x b) ∈ BLs θ α β := by
      have hmem : pt ℓ (x b) ∈ Zs θ.1 θ.2 (tab x α β m) ∩ Zs θ.1 θ.2 (tab x α β a) :=
        Finset.mem_inter.mpr ⟨hall b, hleaf.2⟩
      rwa [tab_inter_eq_BLs hx (Ne.symm ham)] at hmem
    have hsub : ({pt ℓ (x m), pt ℓ (x a), pt ℓ (x b)} : Finset (F × F)) ⊆ BLs θ α β := by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl
      · exact hmBL
      · exact haBL
      · exact hbBL
    have d1 : pt ℓ (x m) ≠ pt ℓ (x a) :=
      pt_inj_of_nonconst (hx.ne (Ne.symm ham)) hnc
    have d2 : pt ℓ (x m) ≠ pt ℓ (x b) :=
      pt_inj_of_nonconst (hx.ne (Ne.symm hbm)) hnc
    have d3 : pt ℓ (x a) ≠ pt ℓ (x b) :=
      pt_inj_of_nonconst (hx.ne hab) hnc
    have hcard : #({pt ℓ (x m), pt ℓ (x a), pt ℓ (x b)} : Finset (F × F)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [d1, d2]),
        Finset.card_insert_of_notMem (by simp [d3]), Finset.card_singleton]
    have := Finset.card_le_card hsub
    omega

/-- Multiplicity of a line: number of the six pair events containing it. -/
private def mult (x α β : Fin 4 → F) (θ : F × F) (ℓ : (F × F) × (F × F)) : ℕ :=
  ∑ p ∈ pairs4, if ℓ ∈ Ev x α β θ p.1 p.2 then 1 else 0

/-- Number of partition intersections containing a line. -/
private def matching (x α β : Fin 4 → F) (θ : F × F) (ℓ : (F × F) × (F × F)) : ℕ :=
  (if ℓ ∈ Ev x α β θ 0 1 ∧ ℓ ∈ Ev x α β θ 2 3 then 1 else 0) +
  (if ℓ ∈ Ev x α β θ 0 2 ∧ ℓ ∈ Ev x α β θ 1 3 then 1 else 0) +
  (if ℓ ∈ Ev x α β θ 0 3 ∧ ℓ ∈ Ev x α β θ 1 2 then 1 else 0)

private theorem mult_eq (ℓ : (F × F) × (F × F)) :
    mult x α β θ ℓ =
      (if ℓ ∈ Ev x α β θ 0 1 then 1 else 0) + (if ℓ ∈ Ev x α β θ 0 2 then 1 else 0) +
      (if ℓ ∈ Ev x α β θ 0 3 then 1 else 0) + (if ℓ ∈ Ev x α β θ 1 2 then 1 else 0) +
      (if ℓ ∈ Ev x α β θ 1 3 then 1 else 0) + (if ℓ ∈ Ev x α β θ 2 3 then 1 else 0) := by
  unfold mult
  rw [show pairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring


private theorem if_and_eq_mul {P Q : Prop} [Decidable P] [Decidable Q] :
    (if P ∧ Q then 1 else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

/-- Arithmetic form of a star constraint. -/
private theorem star_arith {P Q R S T U : Prop} [Decidable P] [Decidable Q]
    [Decidable R] [Decidable S] [Decidable T] [Decidable U]
    (h : P → Q → R ∧ ¬S ∧ ¬T ∧ ¬U) :
    (if P then 1 else 0) + (if Q then 1 else 0) ≤ 1 + (if R then 1 else 0) ∧
    (if P then 1 else 0) + (if Q then 1 else 0) + (if S then 1 else 0) ≤ 2 ∧
    (if P then 1 else 0) + (if Q then 1 else 0) + (if T then 1 else 0) ≤ 2 ∧
    (if P then 1 else 0) + (if Q then 1 else 0) + (if U then 1 else 0) ≤ 2 := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;>
    by_cases hT : T <;> by_cases hU : U <;> simp_all <;> omega

/-- Pointwise deficit identity (Lemma 2(iv) in pointwise form). -/
private theorem mult_classify (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) (ℓ : (F × F) × (F × F)) :
    (mult x α β θ ℓ : ℤ) - (if 1 ≤ mult x α β θ ℓ then 1 else 0) =
      matching x α β θ ℓ + 2 * (if mult x α β θ ℓ = 3 then 1 else 0) +
        2 * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0) := by
  by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
  · -- Constant line: every event is equivalent to the value lying in `BL`.
    have hEv : ∀ m n : Fin 4, m ≠ n →
        (ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x 0) ∈ BLs θ α β) := by
      intro m n hmn
      rw [mem_Ev]
      have hpt : ∀ t : F, pt ℓ t = pt ℓ (x 0) := by
        intro t
        simp only [pt, hconst.1, hconst.2, zero_mul, add_zero]
      rw [hpt (x m), hpt (x n)]
      constructor
      · intro h
        have hmem : pt ℓ (x 0) ∈ Zs θ.1 θ.2 (tab x α β n) ∩ Zs θ.1 θ.2 (tab x α β m) :=
          Finset.mem_inter.mpr ⟨h.1, h.2⟩
        rwa [tab_inter_eq_BLs hx (Ne.symm hmn)] at hmem
      · intro h
        exact ⟨BLs_subset_tab n h, BLs_subset_tab m h⟩
    have hcl : (ℓ ∈ constLines (BLs θ α β) ↔ pt ℓ (x 0) ∈ BLs θ α β) := by
      constructor
      · intro h
        obtain ⟨P, hP, hℓ⟩ := Finset.mem_image.mp h
        have : pt ℓ (x 0) = P := by
          rw [← hℓ]
          simp only [pt, zero_mul, add_zero, Prod.mk.eta]
        rwa [this]
      · intro h
        refine Finset.mem_image.mpr ⟨pt ℓ (x 0), h, ?_⟩
        obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
        have hb1 : b1 = 0 := hconst.1
        have hb2 : b2 = 0 := hconst.2
        simp only [pt, hb1, hb2, zero_mul, add_zero]
    by_cases hpt : pt ℓ (x 0) ∈ BLs θ α β
    · have h01 := (hEv 0 1 (by decide)).mpr hpt
      have h02 := (hEv 0 2 (by decide)).mpr hpt
      have h03 := (hEv 0 3 (by decide)).mpr hpt
      have h12 := (hEv 1 2 (by decide)).mpr hpt
      have h13 := (hEv 1 3 (by decide)).mpr hpt
      have h23 := (hEv 2 3 (by decide)).mpr hpt
      rw [mult_eq, matching]
      simp [h01, h02, h03, h12, h13, h23, hcl.mpr hpt]
    · have h01 : ℓ ∉ Ev x α β θ 0 1 := fun h => hpt ((hEv 0 1 (by decide)).mp h)
      have h02 : ℓ ∉ Ev x α β θ 0 2 := fun h => hpt ((hEv 0 2 (by decide)).mp h)
      have h03 : ℓ ∉ Ev x α β θ 0 3 := fun h => hpt ((hEv 0 3 (by decide)).mp h)
      have h12 : ℓ ∉ Ev x α β θ 1 2 := fun h => hpt ((hEv 1 2 (by decide)).mp h)
      have h13 : ℓ ∉ Ev x α β θ 1 3 := fun h => hpt ((hEv 1 3 (by decide)).mp h)
      have h23 : ℓ ∉ Ev x α β θ 2 3 := fun h => hpt ((hEv 2 3 (by decide)).mp h)
      have hcl' : ℓ ∉ constLines (BLs θ α β) := fun h => hpt (hcl.mp h)
      rw [mult_eq, matching]
      simp [h01, h02, h03, h12, h13, h23, hcl']
  · -- Nonconstant: adjacent events force a star; boolean case analysis.
    have hcl : ℓ ∉ constLines (BLs θ α β) := by
      intro h
      obtain ⟨P, -, hℓ⟩ := Finset.mem_image.mp h
      apply hconst
      rw [← hℓ]
      exact ⟨rfl, rfl⟩
    -- Star constraints at each centre, for each adjacent pair.
    have star : ∀ m n p r : Fin 4, m ≠ n → m ≠ p → m ≠ r → n ≠ p → n ≠ r → p ≠ r →
        ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ m p →
        ℓ ∈ Ev x α β θ m r ∧ ℓ ∉ Ev x α β θ n p ∧ ℓ ∉ Ev x α β θ n r ∧
          ℓ ∉ Ev x α β θ p r := by
      intro m n p r hmn hmp hmr hnp hnr hpr h1 h2
      obtain ⟨h3, -, -, hleaf⟩ :=
        star_of_adjacent hx hBL hmn hmp hmr hnp hnr hpr h1 h2 hconst
      exact ⟨h3, hleaf n p (Ne.symm hmn) (Ne.symm hmp) hnp,
        hleaf n r (Ne.symm hmn) (Ne.symm hmr) hnr,
        hleaf p r (Ne.symm hmp) (Ne.symm hmr) hpr⟩
    have c0a := star 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c0b := star 0 1 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c0c := star 0 2 3 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c1a := star 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c1b := star 1 0 3 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c1c := star 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c2a := star 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c2b := star 2 0 3 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c2c := star 2 1 3 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c3a := star 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c3b := star 3 0 2 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have c3c := star 3 1 2 0 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    -- Rewrite all events in the canonical orientation.
    simp only [Ev_symm 1 0, Ev_symm 2 0, Ev_symm 2 1, Ev_symm 3 0, Ev_symm 3 1,
      Ev_symm 3 2] at c0a c0b c0c c1a c1b c1c c2a c2b c2c c3a c3b c3c
    rw [mult_eq, matching, if_and_eq_mul, if_and_eq_mul, if_and_eq_mul, if_neg hcl]
    set a01 := if ℓ ∈ Ev x α β θ 0 1 then 1 else 0 with ha01
    set a02 := if ℓ ∈ Ev x α β θ 0 2 then 1 else 0 with ha02
    set a03 := if ℓ ∈ Ev x α β θ 0 3 then 1 else 0 with ha03
    set a12 := if ℓ ∈ Ev x α β θ 1 2 then 1 else 0 with ha12
    set a13 := if ℓ ∈ Ev x α β θ 1 3 then 1 else 0 with ha13
    set a23 := if ℓ ∈ Ev x α β θ 2 3 then 1 else 0 with ha23
    have k0a := star_arith c0a
    have k0b := star_arith c0b
    have k0c := star_arith c0c
    have k1a := star_arith c1a
    have k1b := star_arith c1b
    have k1c := star_arith c1c
    have k2a := star_arith c2a
    have k2b := star_arith c2b
    have k2c := star_arith c2c
    have k3a := star_arith c3a
    have k3b := star_arith c3b
    have k3c := star_arith c3c
    simp only [← ha01, ← ha02, ← ha03, ← ha12, ← ha13, ← ha23] at k0a k0b k0c k1a k1b k1c k2a k2b k2c k3a k3b k3c
    have v01 : a01 = 0 ∨ a01 = 1 := by rw [ha01]; split_ifs <;> simp
    have v02 : a02 = 0 ∨ a02 = 1 := by rw [ha02]; split_ifs <;> simp
    have v03 : a03 = 0 ∨ a03 = 1 := by rw [ha03]; split_ifs <;> simp
    have v12 : a12 = 0 ∨ a12 = 1 := by rw [ha12]; split_ifs <;> simp
    have v13 : a13 = 0 ∨ a13 = 1 := by rw [ha13]; split_ifs <;> simp
    have v23 : a23 = 0 ∨ a23 = 1 := by rw [ha23]; split_ifs <;> simp
    rcases v01 with h01 | h01 <;> rcases v02 with h02 | h02 <;>
      rcases v03 with h03 | h03 <;> rcases v12 with h12 | h12 <;>
      rcases v13 with h13 | h13 <;> rcases v23 with h23 | h23 <;>
      rw [h01, h02, h03, h12, h13, h23] at k0a k0b k0c k1a k1b k1c k2a k2b k2c k3a k3b k3c ⊢ <;> omega

/-- Sum of partition-intersection sizes. -/
private def Isum (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
  #(Ev x α β θ 0 1 ∩ Ev x α β θ 2 3) + #(Ev x α β θ 0 2 ∩ Ev x α β θ 1 3) +
    #(Ev x α β θ 0 3 ∩ Ev x α β θ 1 2)

/-- Star lines (multiplicity exactly `3`). -/
private def starSet (x α β : Fin 4 → F) (θ : F × F) :
    Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => mult x α β θ ℓ = 3

private theorem card_eq_sum_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (t : Finset α) : (#t : ℤ) = ∑ ℓ : α, if ℓ ∈ t then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Deficit identity: `Σ_events - U = Σ_π I_π + 2N₃ + 2|BL|` (Lemma 1.2(i)). -/
private theorem deficit_eq (hx : Function.Injective x) (hBL : #(BLs θ α β) ≤ 2) :
    (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) - #(goodUnion x α β θ) =
      Isum x α β θ + 2 * #(starSet x α β θ) + 2 * #(BLs θ α β) := by
  classical
  have hpoint : ∀ ℓ : (F × F) × (F × F),
      (mult x α β θ ℓ : ℤ) - (if 1 ≤ mult x α β θ ℓ then 1 else 0) =
        matching x α β θ ℓ + 2 * (if mult x α β θ ℓ = 3 then 1 else 0) +
          2 * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0) :=
    fun ℓ => mult_classify hx hBL ℓ
  have hsum : (∑ ℓ : (F × F) × (F × F),
        ((mult x α β θ ℓ : ℤ) - (if 1 ≤ mult x α β θ ℓ then 1 else 0))) =
      ∑ ℓ : (F × F) × (F × F), ((matching x α β θ ℓ : ℤ) +
        2 * (if mult x α β θ ℓ = 3 then 1 else 0) +
        2 * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0)) :=
    Finset.sum_congr rfl (fun ℓ _ => hpoint ℓ)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hmult : ∑ ℓ : (F × F) × (F × F), (mult x α β θ ℓ : ℤ) =
      ∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ) := by
    unfold mult
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact (card_eq_sum_indicator _).symm
  have hgood : ∑ ℓ : (F × F) × (F × F),
      (if 1 ≤ mult x α β θ ℓ then (1 : ℤ) else 0) = #(goodUnion x α β θ) := by
    rw [card_eq_sum_indicator]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have hiff : (1 ≤ mult x α β θ ℓ ↔ ℓ ∈ goodUnion x α β θ) := by
      rw [goodUnion_eq_biUnion]
      constructor
      · intro h
        unfold mult at h
        replace h : 0 < ∑ p ∈ pairs4, if ℓ ∈ Ev x α β θ p.1 p.2 then 1 else 0 := h
        rw [Finset.sum_pos_iff_of_nonneg (fun p _ => Nat.zero_le _)] at h
        obtain ⟨p, hp, hℓ⟩ := h
        refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
        by_contra hnot
        rw [if_neg hnot] at hℓ
        omega
      · intro h
        obtain ⟨p, hp, hℓ⟩ := Finset.mem_biUnion.mp h
        unfold mult
        refine (Finset.sum_pos_iff_of_nonneg (fun p _ => Nat.zero_le _)).mpr
          ⟨p, hp, ?_⟩
        simp [hℓ]
    by_cases h : 1 ≤ mult x α β θ ℓ
    · simp [h, hiff.mp h]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  have hmatch : ∑ ℓ : (F × F) × (F × F), (matching x α β θ ℓ : ℤ) =
      Isum x α β θ := by
    have key : ∀ A B : Finset ((F × F) × (F × F)),
        (∑ ℓ : (F × F) × (F × F),
          (if ℓ ∈ A ∧ ℓ ∈ B then (1 : ℤ) else 0)) = #(A ∩ B) := by
      intro A B
      rw [card_eq_sum_indicator]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : ℓ ∈ A ∧ ℓ ∈ B <;> simp [h, Finset.mem_inter]
    unfold matching Isum
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · exact key _ _
      · exact key _ _
    · exact key _ _
  have hstar : ∑ ℓ : (F × F) × (F × F),
      (if mult x α β θ ℓ = 3 then (1 : ℤ) else 0) = #(starSet x α β θ) := by
    rw [card_eq_sum_indicator]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    by_cases h : mult x α β θ ℓ = 3 <;> simp [h, starSet]
  have hconst : ∑ ℓ : (F × F) × (F × F),
      (if ℓ ∈ constLines (BLs θ α β) then (1 : ℤ) else 0) = #(BLs θ α β) := by
    rw [← card_constLines, card_eq_sum_indicator]
  rw [hmult, hgood, hmatch] at hsum
  have hstar' : ∑ ℓ : (F × F) × (F × F),
      (2 : ℤ) * (if mult x α β θ ℓ = 3 then 1 else 0) = 2 * #(starSet x α β θ) := by
    rw [← Finset.mul_sum, hstar]
  have hconst' : ∑ ℓ : (F × F) × (F × F),
      (2 : ℤ) * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0) =
        2 * #(BLs θ α β) := by
    rw [← Finset.mul_sum, hconst]
  rw [hstar', hconst'] at hsum
  linarith

/-- Centre-`m` star lines. -/
private def centre (x α β : Fin 4 → F) (θ : F × F) (m : Fin 4) :
    Finset ((F × F) × (F × F)) :=
  univ.filter fun ℓ => pt ℓ (x m) ∈ BLs θ α β ∧
    (∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m)) ∧
    ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)

private theorem exists_two_ne (m : Fin 4) :
    ∃ n p : Fin 4, n ≠ m ∧ p ≠ m ∧ n ≠ p := by
  fin_cases m
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

attribute [local instance] Classical.propDecidable in
/-- Centre count bound: cross centre `≤ 2|BL|(q-1)`, line centre
`≤ |BL|(q-1)`, hyperbola/empty centre `0` (Lemma 1.2(iii), crude form). -/
private theorem card_centre_le (hx : Function.Injective x) (h : Ind α β)
    (m : Fin 4) :
    #(centre x α β θ m) ≤
      (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then 2
       else if rr θ.1 θ.2 (tab x α β m) = 0 ∧ ¬ Emp θ.1 θ.2 (tab x α β m)
         then 1 else 0) * #(BLs θ α β) * (Fintype.card F - 1) := by
  classical
  by_cases hcross : dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
  · rw [if_pos hcross]
    -- Inject into `BL × {axis directions}`.
    set V : Finset (F × F) :=
      univ.filter fun v => v ≠ 0 ∧ (v.1 = 0 ∨ v.2 = 0) with hV
    have hVcard : #V ≤ 2 * (Fintype.card F - 1) := by
      have hsub : V ⊆ (univ.filter fun v : F × F => v ≠ 0 ∧ v.1 = 0) ∪
          (univ.filter fun v : F × F => v ≠ 0 ∧ v.2 = 0) := by
        intro v hv
        have hv := (Finset.mem_filter.mp hv).2
        rcases hv.2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hv.1, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hv.1, h2⟩)
      refine (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans ?_)
      have h1 : #(univ.filter fun v : F × F => v ≠ 0 ∧ v.1 = 0) ≤
          Fintype.card F - 1 := by
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.snd ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hv2
          exact hv.1 (Prod.ext hv.2 hv2)
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          exact Prod.ext (hv.2.trans hw.2.symm) hvw
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      have h2 : #(univ.filter fun v : F × F => v ≠ 0 ∧ v.2 = 0) ≤
          Fintype.card F - 1 := by
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.fst ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hv1
          exact hv.1 (Prod.ext hv1 hv.2)
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          exact Prod.ext hvw (hv.2.trans hw.2.symm)
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      omega
    refine (Finset.card_le_card_of_injOn (t := BLs θ α β ×ˢ V)
      (fun ℓ => (pt ℓ (x m), (ℓ.1.2, ℓ.2.2))) ?_ ?_).trans ?_
    · intro ℓ hℓ
      have hℓ := (Finset.mem_filter.mp hℓ).2
      refine Finset.mem_product.mpr ⟨hℓ.1, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨fun hv => hℓ.2.2 ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩, ?_⟩
      -- `rr·v₁v₂ = 0` from three roots of the quadratic.
      obtain ⟨n, p, hnm, hpm, hnp⟩ := exists_two_ne m
      have hroot : ∀ t : F, t = x m ∨ t = x n ∨ t = x p →
          (gvCoeff θ (tab x α β m) ℓ).1 + (gvCoeff θ (tab x α β m) ℓ).2.1 * t +
            (gvCoeff θ (tab x α β m) ℓ).2.2 * t ^ 2 = 0 := by
        intro t ht
        rcases ht with rfl | rfl | rfl <;> rw [← gv_pt] <;>
          exact mem_Zs.mp (hℓ.2.1 _)
      obtain ⟨hc2, -, -⟩ := three_roots (hx.ne (Ne.symm hnm)) (hx.ne (Ne.symm hpm))
        (hx.ne hnp) (hroot _ (Or.inl rfl)) (hroot _ (Or.inr (Or.inl rfl)))
        (hroot _ (Or.inr (Or.inr rfl)))
      have hv : ℓ.1.2 * ℓ.2.2 = 0 := by
        have : rr θ.1 θ.2 (tab x α β m) * (ℓ.1.2 * ℓ.2.2) = 0 := by
          unfold gvCoeff at hc2
          linear_combination hc2
        exact (mul_eq_zero.mp this).resolve_left hcross.2
      rcases mul_eq_zero.mp hv with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    · intro ℓ hℓ ℓ' hℓ' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
      obtain ⟨⟨a1', b1'⟩, a2', b2'⟩ := ℓ'
      simp only [pt, Prod.mk.injEq] at heq
      obtain ⟨⟨h1, h2⟩, hb1, hb2⟩ := heq
      have ha1 : a1 = a1' := by linear_combination h1 - x m * hb1
      have ha2 : a2 = a2' := by linear_combination h2 - x m * hb2
      rw [ha1, ha2, hb1, hb2]
    · rw [Finset.card_product]
      calc #(BLs θ α β) * #V ≤ #(BLs θ α β) * (2 * (Fintype.card F - 1)) :=
            Nat.mul_le_mul_left _ hVcard
        _ = 2 * #(BLs θ α β) * (Fintype.card F - 1) := by ring
  · rw [if_neg hcross]
    by_cases hline : rr θ.1 θ.2 (tab x α β m) = 0 ∧
        ¬ Emp θ.1 θ.2 (tab x α β m)
    · rw [if_pos hline]
      set V : Finset (F × F) :=
        univ.filter fun v => v ≠ 0 ∧
          Ac θ (tab x α β m) * v.1 + Bc θ (tab x α β m) * v.2 = 0 with hV
      have hAB : Ac θ (tab x α β m) ≠ 0 ∨ Bc θ (tab x α β m) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hline.2 ⟨hc.1, hc.2, hline.1⟩
      have hVcard : #V ≤ Fintype.card F - 1 := by
        rcases hAB with hA | hB
        · refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.snd ?_ ?_).trans ?_
          · intro v hv
            have hv := (Finset.mem_filter.mp hv).2
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hv2
            apply hv.1
            have hv1 : v.1 = 0 := by
              have : Ac θ (tab x α β m) * v.1 = 0 := by
                linear_combination hv.2 - Bc θ (tab x α β m) * hv2
              exact (mul_eq_zero.mp this).resolve_left hA
            exact Prod.ext hv1 hv2
          · intro v hv w hw hvw
            have hv := (Finset.mem_filter.mp hv).2
            have hw := (Finset.mem_filter.mp hw).2
            refine Prod.ext ?_ hvw
            have : Ac θ (tab x α β m) * (v.1 - w.1) = 0 := by
              linear_combination hv.2 - hw.2 - Bc θ (tab x α β m) * hvw
            have := (mul_eq_zero.mp this).resolve_left hA
            linear_combination this
          · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
        · refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F)) Prod.fst ?_ ?_).trans ?_
          · intro v hv
            have hv := (Finset.mem_filter.mp hv).2
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro hv1
            apply hv.1
            have hv2 : v.2 = 0 := by
              have : Bc θ (tab x α β m) * v.2 = 0 := by
                linear_combination hv.2 - Ac θ (tab x α β m) * hv1
              exact (mul_eq_zero.mp this).resolve_left hB
            exact Prod.ext hv1 hv2
          · intro v hv w hw hvw
            have hv := (Finset.mem_filter.mp hv).2
            have hw := (Finset.mem_filter.mp hw).2
            refine Prod.ext hvw ?_
            have : Bc θ (tab x α β m) * (v.2 - w.2) = 0 := by
              linear_combination hv.2 - hw.2 - Ac θ (tab x α β m) * hvw
            have := (mul_eq_zero.mp this).resolve_left hB
            linear_combination this
          · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      refine (Finset.card_le_card_of_injOn (t := BLs θ α β ×ˢ V)
        (fun ℓ => (pt ℓ (x m), (ℓ.1.2, ℓ.2.2))) ?_ ?_).trans ?_
      · intro ℓ hℓ
        have hℓ := (Finset.mem_filter.mp hℓ).2
        refine Finset.mem_product.mpr ⟨hℓ.1, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        refine ⟨fun hv => hℓ.2.2 ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩, ?_⟩
        obtain ⟨n, -, hnm, -, -⟩ := exists_two_ne m
        have hrootm : (gvCoeff θ (tab x α β m) ℓ).1 +
            (gvCoeff θ (tab x α β m) ℓ).2.1 * x m +
            (gvCoeff θ (tab x α β m) ℓ).2.2 * x m ^ 2 = 0 := by
          rw [← gv_pt]; exact mem_Zs.mp (hℓ.2.1 m)
        have hrootn : (gvCoeff θ (tab x α β m) ℓ).1 +
            (gvCoeff θ (tab x α β m) ℓ).2.1 * x n +
            (gvCoeff θ (tab x α β m) ℓ).2.2 * x n ^ 2 = 0 := by
          rw [← gv_pt]; exact mem_Zs.mp (hℓ.2.1 n)
        have hc2 : (gvCoeff θ (tab x α β m) ℓ).2.2 = 0 := by
          unfold gvCoeff
          rw [hline.1]; ring
        have hc1 : (gvCoeff θ (tab x α β m) ℓ).2.1 = 0 := by
          have h1 : (gvCoeff θ (tab x α β m) ℓ).2.1 * (x m - x n) = 0 := by
            linear_combination hrootm - hrootn - (x m ^ 2 - x n ^ 2) * hc2
          exact (mul_eq_zero.mp h1).resolve_right
            (sub_ne_zero.mpr (hx.ne (Ne.symm hnm)))
        unfold gvCoeff at hc1
        rw [hline.1] at hc1
        linear_combination hc1
      · intro ℓ hℓ ℓ' hℓ' heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
        obtain ⟨⟨a1', b1'⟩, a2', b2'⟩ := ℓ'
        simp only [pt, Prod.mk.injEq] at heq
        obtain ⟨⟨h1, h2⟩, hb1, hb2⟩ := heq
        have ha1 : a1 = a1' := by linear_combination h1 - x m * hb1
        have ha2 : a2 = a2' := by linear_combination h2 - x m * hb2
        rw [ha1, ha2, hb1, hb2]
      · rw [Finset.card_product]
        calc #(BLs θ α β) * #V ≤ #(BLs θ α β) * (Fintype.card F - 1) :=
              Nat.mul_le_mul_left _ hVcard
          _ = 1 * #(BLs θ α β) * (Fintype.card F - 1) := by ring
    · rw [if_neg hline]
      -- Hyperbola or empty centre: no centre lines.
      have hempty : centre x α β θ m = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro ℓ hℓ
        have hℓ := (Finset.mem_filter.mp hℓ).2
        by_cases hEmp : Emp θ.1 θ.2 (tab x α β m)
        · have hZ : Zs θ.1 θ.2 (tab x α β m) = ∅ :=
            Finset.card_eq_zero.mp (Zs_emp_card h hEmp)
          rw [hZ] at hℓ
          exact Finset.notMem_empty _ (hℓ.2.1 0)
        · have hdt : dt (tab x α β m) ≠ 0 := by
            intro hdt
            by_cases hrr : rr θ.1 θ.2 (tab x α β m) = 0
            · exact hline ⟨hrr, hEmp⟩
            · exact hcross ⟨hdt, hrr⟩
          have hrr : rr θ.1 θ.2 (tab x α β m) ≠ 0 := by
            intro hrr
            exact hline ⟨hrr, hEmp⟩
          obtain ⟨heq, -⟩ := rigid_Zs hrr hdt (hx.ne (by decide : (0 : Fin 4) ≠ 1))
            (hx.ne (by decide : (0 : Fin 4) ≠ 2)) (hx.ne (by decide : (1 : Fin 4) ≠ 2))
            ℓ (hℓ.2.1 0) (hℓ.2.1 1) (hℓ.2.1 2)
          exact pt_inj_of_nonconst (hx.ne (by decide : (0 : Fin 4) ≠ 1)) hℓ.2.2 heq
      rw [hempty]
      simp

/-- A star line has a centre. -/
private theorem star_centre_exists (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) {ℓ : (F × F) × (F × F)}
    (hmult : mult x α β θ ℓ = 3) :
    ∃ m : Fin 4, ℓ ∈ centre x α β θ m := by
  by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
  · exfalso
    have hEv : ∀ m n : Fin 4, m ≠ n →
        (ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x 0) ∈ BLs θ α β) := by
      intro m n hmn
      rw [mem_Ev]
      have hpt : ∀ t : F, pt ℓ t = pt ℓ (x 0) := by
        intro t
        simp only [pt, hconst.1, hconst.2, zero_mul, add_zero]
      rw [hpt (x m), hpt (x n)]
      constructor
      · intro h
        have hmem : pt ℓ (x 0) ∈ Zs θ.1 θ.2 (tab x α β n) ∩
            Zs θ.1 θ.2 (tab x α β m) := Finset.mem_inter.mpr ⟨h.1, h.2⟩
        rwa [tab_inter_eq_BLs hx (Ne.symm hmn)] at hmem
      · intro h
        exact ⟨BLs_subset_tab n h, BLs_subset_tab m h⟩
    rw [mult_eq] at hmult
    by_cases hpt : pt ℓ (x 0) ∈ BLs θ α β
    · simp [(hEv 0 1 (by decide)).mpr hpt, (hEv 0 2 (by decide)).mpr hpt,
        (hEv 0 3 (by decide)).mpr hpt, (hEv 1 2 (by decide)).mpr hpt,
        (hEv 1 3 (by decide)).mpr hpt, (hEv 2 3 (by decide)).mpr hpt] at hmult
    · have hn : ∀ m n : Fin 4, m ≠ n → ℓ ∉ Ev x α β θ m n :=
        fun m n hmn h => hpt ((hEv m n hmn).mp h)
      simp [hn 0 1 (by decide), hn 0 2 (by decide), hn 0 3 (by decide),
        hn 1 2 (by decide), hn 1 3 (by decide), hn 2 3 (by decide)] at hmult
  · have sc : ∀ m n p r : Fin 4, m ≠ n → m ≠ p → m ≠ r → n ≠ p → n ≠ r → p ≠ r →
        ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ m p → ℓ ∈ centre x α β θ m := by
      intro m n p r hmn hmp hmr hnp hnr hpr h1 h2
      obtain ⟨-, hmBL, hall, -⟩ :=
        star_of_adjacent hx hBL hmn hmp hmr hnp hnr hpr h1 h2 hconst
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmBL, hall, hconst⟩
    have symm : ∀ {m n : Fin 4}, ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ n m := by
      intro m n h
      rwa [Ev_symm m n] at h
    have s0a : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 0 2 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨0, sc 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s0b : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 0 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨0, sc 0 1 3 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s0c : ℓ ∈ Ev x α β θ 0 2 → ℓ ∈ Ev x α β θ 0 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨0, sc 0 2 3 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s1a : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 1 2 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨1, sc 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s1b : ℓ ∈ Ev x α β θ 0 1 → ℓ ∈ Ev x α β θ 1 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨1, sc 1 0 3 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s1c : ℓ ∈ Ev x α β θ 1 2 → ℓ ∈ Ev x α β θ 1 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨1, sc 1 2 3 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) h1 h2⟩
    have s2a : ℓ ∈ Ev x α β θ 0 2 → ℓ ∈ Ev x α β θ 1 2 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨2, sc 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    have s2b : ℓ ∈ Ev x α β θ 0 2 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨2, sc 2 0 3 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s2c : ℓ ∈ Ev x α β θ 1 2 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨2, sc 2 1 3 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) h2⟩
    have s3a : ℓ ∈ Ev x α β θ 0 3 → ℓ ∈ Ev x α β θ 1 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨3, sc 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    have s3b : ℓ ∈ Ev x α β θ 0 3 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨3, sc 3 0 2 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    have s3c : ℓ ∈ Ev x α β θ 1 3 → ℓ ∈ Ev x α β θ 2 3 →
        ∃ m : Fin 4, ℓ ∈ centre x α β θ m :=
      fun h1 h2 => ⟨3, sc 3 1 2 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (symm h1) (symm h2)⟩
    by_cases h01 : ℓ ∈ Ev x α β θ 0 1 <;> by_cases h02 : ℓ ∈ Ev x α β θ 0 2 <;>
      by_cases h03 : ℓ ∈ Ev x α β θ 0 3 <;> by_cases h12 : ℓ ∈ Ev x α β θ 1 2 <;>
      by_cases h13 : ℓ ∈ Ev x α β θ 1 3 <;> by_cases h23 : ℓ ∈ Ev x α β θ 2 3 <;>
      simp only [mult_eq, h01, h02, h03, h12, h13, h23, if_true, if_false] at hmult <;>
      first
        | exact s0a h01 h02
        | exact s0b h01 h03
        | exact s0c h02 h03
        | exact s1a h01 h12
        | exact s1b h01 h13
        | exact s1c h12 h13
        | exact s2a h02 h12
        | exact s2b h02 h23
        | exact s2c h12 h23
        | exact s3a h03 h13
        | exact s3b h03 h23
        | exact s3c h13 h23
        | omega

/-- Star count bounded by sum of centre counts. -/
private theorem card_starSet_le (hx : Function.Injective x)
    (hBL : #(BLs θ α β) ≤ 2) :
    #(starSet x α β θ) ≤ ∑ m : Fin 4, #(centre x α β θ m) := by
  refine (Finset.card_le_card ?_).trans Finset.card_biUnion_le
  intro ℓ hℓ
  have hmult : mult x α β θ ℓ = 3 := (Finset.mem_filter.mp hℓ).2
  obtain ⟨m, hm⟩ := star_centre_exists hx hBL hmult
  exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, hm⟩

private theorem gv_combo (θ : F × F) (a b : F) (p p' : F) :
    gv θ.1 θ.2 (a • α + b • β) p p' =
      a * gv θ.1 θ.2 α p p' + b * gv θ.1 θ.2 β p p' := by
  unfold gv; simp; ring

private theorem gv_tab (θ : F × F) (k : Fin 4) (p p' : F) :
    gv θ.1 θ.2 (tab x α β k) p p' =
      gv θ.1 θ.2 α p p' + ((x 0 + x 1 + x 2 + x 3) - x k) *
        gv θ.1 θ.2 β p p' := by
  rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
    (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, gv_combo]
  ring

/-- Partition parameter `δ_π` (non-collision case). -/
private def pDeltaPar (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  (x r * x s - x m * x n) / ((x m + x n) - (x r + x s))

/-- Partition coefficients: `a = L·(pCA - pDA·t)`, `b = L·(pCB + pDB·t)`. -/
private def pDA (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then 1
  else (x 0 + x 1 + x 2 + x 3) + pDeltaPar x m n r s
private def pDB (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then 0 else 1
private def pCA (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then -(x m + x n)
  else x m * x n - (x r + x s) * pDeltaPar x m n r s
private def pCB (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  if x m + x n = x r + x s then 1 else pDeltaPar x m n r s

/-- The partition table `E*_π = pDB·α + pDA·β`. -/
private def pE (x α β : Fin 4 → F) (m n r s : Fin 4) : Fin 4 → F :=
  pDB x m n r s • α + pDA x m n r s • β

/-- Cubic with two roots: coefficient relations. -/
private theorem cubic_pair {C0 C1 C2 C3 u v : F} (huv : u ≠ v)
    (hu : C0 + C1 * u + C2 * u ^ 2 + C3 * u ^ 3 = 0)
    (hv : C0 + C1 * v + C2 * v ^ 2 + C3 * v ^ 3 = 0) :
    C1 = C3 * (u * v) - (C2 + C3 * (u + v)) * (u + v) ∧
      C0 = (C2 + C3 * (u + v)) * (u * v) := by
  have hC1 : C1 = C3 * (u * v) - (C2 + C3 * (u + v)) * (u + v) := by
    have hmul : (u - v) * (C1 - (C3 * (u * v) -
        (C2 + C3 * (u + v)) * (u + v))) = 0 := by
      linear_combination hu - hv
    have := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr huv)
    linear_combination this
  refine ⟨hC1, ?_⟩
  linear_combination hu - u * hC1

/-- Factorisation (Lemma 3): a matching line for the partition
`{m,n}|{r,s}` has `a = L·(pCA - pDA·t)`, `b = L·(pCB + pDB·t)`
for `L(t) = κt + λ`, in coefficient form. -/
private theorem factorisation (hx : Function.Injective x)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    {ℓ : (F × F) × (F × F)}
    (h1 : ℓ ∈ Ev x α β θ m n) (h2 : ℓ ∈ Ev x α β θ r s) :
    ∃ κ lam : F,
      (gvCoeff θ α ℓ).1 = lam * pCA x m n r s ∧
      (gvCoeff θ α ℓ).2.1 = κ * pCA x m n r s - lam * pDA x m n r s ∧
      (gvCoeff θ α ℓ).2.2 = -κ * pDA x m n r s ∧
      (gvCoeff θ β ℓ).1 = lam * pCB x m n r s ∧
      (gvCoeff θ β ℓ).2.1 = κ * pCB x m n r s + lam * pDB x m n r s ∧
      (gvCoeff θ β ℓ).2.2 = κ * pDB x m n r s := by
  classical
  set A := gvCoeff θ α ℓ with hA
  set B := gvCoeff θ β ℓ with hB
  have hsum : x m + x n + x r + x s = x 0 + x 1 + x 2 + x 3 :=
    sum_x_of_distinct hmn hmr hms hnr hns hrs
  have hS : (x m + x n) + (x r + x s) = x 0 + x 1 + x 2 + x 3 := by
    linear_combination hsum
  -- `ψ_σ(t) = a(t) + (σ+t)b(t)` in coefficients.
  have hψ : ∀ σ t : F,
      (A.1 + σ * B.1) + (A.2.1 + σ * B.2.1 + B.1) * t +
          (A.2.2 + σ * B.2.2 + B.2.1) * t ^ 2 + B.2.2 * t ^ 3 =
        gv θ.1 θ.2 α (pt ℓ t).1 (pt ℓ t).2 +
          (σ + t) * gv θ.1 θ.2 β (pt ℓ t).1 (pt ℓ t).2 := by
    intro σ t
    rw [hA, hB, gv_pt, gv_pt]
    ring
  have hroot : ∀ (σ t : F) (k : Fin 4), (x 0 + x 1 + x 2 + x 3) - x k = σ + t →
      pt ℓ t ∈ Zs θ.1 θ.2 (tab x α β k) →
      (A.1 + σ * B.1) + (A.2.1 + σ * B.2.1 + B.1) * t +
          (A.2.2 + σ * B.2.2 + B.2.1) * t ^ 2 + B.2.2 * t ^ 3 = 0 := by
    intro σ t k hτ hmem
    rw [hψ]
    have h := mem_Zs.mp hmem
    rw [gv_tab, hτ] at h
    exact h
  obtain ⟨h1a, h1b⟩ := mem_Ev.mp h1
  obtain ⟨h2a, h2b⟩ := mem_Ev.mp h2
  have hr_m := hroot (x r + x s) (x m) n (by linear_combination -hsum) h1a
  have hr_n := hroot (x r + x s) (x n) m (by linear_combination -hsum) h1b
  have hr_r := hroot (x m + x n) (x r) s (by linear_combination -hsum) h2a
  have hr_s := hroot (x m + x n) (x s) r (by linear_combination -hsum) h2b
  obtain ⟨F1, F0⟩ := cubic_pair (hx.ne hmn) hr_m hr_n
  obtain ⟨G1, G0⟩ := cubic_pair (hx.ne hrs) hr_r hr_s
  -- Common `Λ = A₂ + B₁ + S·B₂`.
  set Λ := A.2.2 + B.2.1 + (x 0 + x 1 + x 2 + x 3) * B.2.2 with hΛdef
  have hΛF : (A.2.2 + (x r + x s) * B.2.2 + B.2.1) + B.2.2 * (x m + x n) = Λ := by
    rw [hΛdef]; linear_combination B.2.2 * hS
  have hΛG : (A.2.2 + (x m + x n) * B.2.2 + B.2.1) + B.2.2 * (x r + x s) = Λ := by
    rw [hΛdef]; linear_combination B.2.2 * hS
  rw [hΛF] at F1 F0
  rw [hΛG] at G1 G0
  by_cases hcol : x m + x n = x r + x s
  · -- Collision partition.
    have hp : x r * x s - x m * x n ≠ 0 := by
      intro hp
      have hfact : (x m - x r) * (x m - x s) = 0 := by
        linear_combination hp + x m * hcol
      rcases mul_eq_zero.mp hfact with h | h
      · exact hmr (hx (by linear_combination h))
      · exact hms (hx (by linear_combination h))
    have hb2 : B.2.2 = 0 := by
      have hmul : B.2.2 * (x r * x s - x m * x n) = 0 := by
        linear_combination -(G1 - F1) + (B.2.1 - Λ) * hcol
      exact (mul_eq_zero.mp hmul).resolve_right hp
    have hΛ0 : Λ = 0 := by
      have hmul : Λ * (x r * x s - x m * x n) = 0 := by
        linear_combination -(G0 - F0) + B.1 * hcol
      exact (mul_eq_zero.mp hmul).resolve_right hp
    refine ⟨B.2.1, B.1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [pDA, pDB, pCA, pCB, if_pos hcol]
    · linear_combination F0 + (x m * x n) * hΛ0 + B.1 * hcol
    · linear_combination F1 + (x m * x n) * hb2 - (x m + x n) * hΛ0 + B.2.1 * hcol
    · linear_combination hΛ0 - hΛdef - (x 0 + x 1 + x 2 + x 3) * hb2
    · ring
    · ring
    · rw [hb2]; ring
  · -- Non-collision partition.
    set δ := pDeltaPar x m n r s with hδdef
    have hδ : ((x m + x n) - (x r + x s)) * δ = x r * x s - x m * x n := by
      rw [hδdef, pDeltaPar]
      field_simp
    have hne : (x m + x n) - (x r + x s) ≠ 0 := sub_ne_zero.mpr hcol
    have hb1 : B.2.1 = B.2.2 * δ + Λ := by
      have hmul : ((x m + x n) - (x r + x s)) * (B.2.1 - (B.2.2 * δ + Λ)) = 0 := by
        linear_combination (G1 - F1) - B.2.2 * hδ
      have := (mul_eq_zero.mp hmul).resolve_left hne
      linear_combination this
    have hb0 : B.1 = Λ * δ := by
      have hmul : ((x m + x n) - (x r + x s)) * (B.1 - Λ * δ) = 0 := by
        linear_combination (G0 - F0) - Λ * hδ
      have := (mul_eq_zero.mp hmul).resolve_left hne
      linear_combination this
    refine ⟨B.2.2, Λ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
    · linear_combination F0 - (x r + x s) * hb0
    · linear_combination F1 - (x r + x s) * hb1 - hb0 - Λ * hS
    · linear_combination -hΛdef - hb1
    · linear_combination hb0
    · linear_combination hb1
    · ring

/-- `Δ_π = pDB·pCA + pDA·pCB` (nonzero; `=1` for collision partitions). -/
private def pDelta (x : Fin 4 → F) (m n r s : Fin 4) : F :=
  pDB x m n r s * pCA x m n r s + pDA x m n r s * pCB x m n r s

private theorem pDelta_ne (hx : Function.Injective x)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
    pDelta x m n r s ≠ 0 := by
  by_cases hcol : x m + x n = x r + x s
  · simp [pDelta, pDA, pDB, pCA, pCB, hcol]
  · set δ := pDeltaPar x m n r s with hδdef
    have hδ : ((x m + x n) - (x r + x s)) * δ = x r * x s - x m * x n := by
      rw [hδdef, pDeltaPar]
      field_simp
    have hS : (x m + x n) + (x r + x s) = x 0 + x 1 + x 2 + x 3 := by
      have hsum := sum_x_of_distinct (x := x) hmn hmr hms hnr hns hrs
      linear_combination hsum
    have hform : pDelta x m n r s = (δ + x m) * (δ + x n) := by
      simp only [pDelta, pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
      linear_combination -δ * hS
    rw [hform]
    apply mul_ne_zero
    · intro hδm
      have hfact : (x r - x m) * (x s - x m) = 0 := by
        linear_combination -hδ + ((x m + x n) - (x r + x s)) * hδm
      rcases mul_eq_zero.mp hfact with h | h
      · exact hmr (hx (by linear_combination -h))
      · exact hms (hx (by linear_combination -h))
    · intro hδn
      have hfact : (x r - x n) * (x s - x n) = 0 := by
        linear_combination -hδ + ((x m + x n) - (x r + x s)) * hδn
      rcases mul_eq_zero.mp hfact with h | h
      · exact hnr (hx (by linear_combination -h))
      · exact hns (hx (by linear_combination -h))

private theorem pDA_pDB_ne {m n r s : Fin 4} :
    ¬ (pDA x m n r s = 0 ∧ pDB x m n r s = 0) := by
  by_cases hcol : x m + x n = x r + x s <;>
    simp [pDA, pDB, hcol]

private theorem pE_ne (h : Ind α β) {m n r s : Fin 4} :
    pE x α β m n r s ≠ 0 := by
  rw [pE]
  apply h.combo_ne_zero
  by_cases hcol : x m + x n = x r + x s
  · right; simp [pDA, hcol]
  · left; simp [pDB, hcol]

private theorem rr_pE {m n r s : Fin 4} :
    rr θ.1 θ.2 (pE x α β m n r s) =
      pDB x m n r s * rr θ.1 θ.2 α + pDA x m n r s * rr θ.1 θ.2 β :=
  rr_combo θ _ _
private theorem Ac_pE {m n r s : Fin 4} :
    Ac θ (pE x α β m n r s) =
      pDB x m n r s * Ac θ α + pDA x m n r s * Ac θ β :=
  Ac_combo θ _ _
private theorem Bc_pE {m n r s : Fin 4} :
    Bc θ (pE x α β m n r s) =
      pDB x m n r s * Bc θ α + pDA x m n r s * Bc θ β :=
  Bc_combo θ _ _

/-- Base points lie in the partition-table conic. -/
private theorem BLs_subset_pE {m n r s : Fin 4} :
    BLs θ α β ⊆ Zs θ.1 θ.2 (pE x α β m n r s) := by
  intro y hy
  rw [mem_BLs] at hy
  rw [mem_Zs, pE, gv_combo, hy.1, hy.2]
  ring

/-- If `R_π = A* = B* = 0` then the base locus is empty. -/
private theorem BLs_eq_empty_of_pE (h : Ind α β) {m n r s : Fin 4}
    (hR : rr θ.1 θ.2 (pE x α β m n r s) = 0)
    (hA : Ac θ (pE x α β m n r s) = 0) (hB : Bc θ (pE x α β m n r s) = 0) :
    BLs θ α β = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
  rw [mem_Zs, gv_expand, hR, hA, hB] at hyE
  simp only [zero_mul, add_zero, zero_add] at hyE
  exact pE_ne h (emp_e3 ⟨hA, hB, hR⟩ hyE)

attribute [local instance] Classical.propDecidable in
/-- Non-axis points on the Type I conic `A v₁ + B v₂ = C v₁v₂`, `C ≠ 0`. -/
private theorem conic_count {A B C : F} (hC : C ≠ 0) :
    #(univ.filter fun v : F × F =>
        v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ A * v.1 + B * v.2 = C * v.1 * v.2) ≤
      if A ≠ 0 ∧ B ≠ 0 then Fintype.card F - 2
      else if A = 0 ∧ B = 0 then 0 else Fintype.card F - 1 := by
  by_cases hAB : A ≠ 0 ∧ B ≠ 0
  · rw [if_pos hAB]
    refine (Finset.card_le_card_of_injOn (t := (univ.erase (0 : F)).erase (B / C))
      Prod.fst ?_ ?_).trans ?_
    · intro v hv
      have hv := (Finset.mem_filter.mp hv).2
      have hv1 : v.1 ≠ B / C := by
        intro heq
        apply hAB.1
        have : A * v.1 = 0 := by
          have h2 : C * v.1 = B := by
            rw [heq]; field_simp
          linear_combination hv.2.2 + v.2 * h2
        exact (mul_eq_zero.mp this).resolve_right hv.1
      exact Finset.mem_erase.mpr ⟨hv1, Finset.mem_erase.mpr
        ⟨hv.1, Finset.mem_univ _⟩⟩
    · intro v hv w hw hvw
      have hv := (Finset.mem_filter.mp hv).2
      have hw := (Finset.mem_filter.mp hw).2
      refine Prod.ext hvw ?_
      have hcoeff : B - C * v.1 ≠ 0 := by
        intro hc
        have hv1 : v.1 = B / C := by
          field_simp
          linear_combination -hc
        have : A * v.1 = 0 := by
          have h2 : C * v.1 = B := by
            rw [hv1]; field_simp
          linear_combination hv.2.2 + v.2 * h2
        exact hAB.1 ((mul_eq_zero.mp this).resolve_right hv.1)
      have hmul : (B - C * v.1) * (v.2 - w.2) = 0 := by
        linear_combination hv.2.2 - hw.2.2 - (A - C * w.2) * hvw
      have := (mul_eq_zero.mp hmul).resolve_left hcoeff
      linear_combination this
    · have hBC : B / C ∈ univ.erase (0 : F) :=
        Finset.mem_erase.mpr ⟨div_ne_zero hAB.2 hC, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hBC,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      have : 1 ≤ Fintype.card F := Fintype.card_pos
      omega
  · rw [if_neg hAB]
    by_cases h00 : A = 0 ∧ B = 0
    · rw [if_pos h00]
      have hempty : (univ.filter fun v : F × F =>
          v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ A * v.1 + B * v.2 = C * v.1 * v.2) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv
        have hv := (Finset.mem_filter.mp hv).2
        rw [h00.1, h00.2] at hv
        simp only [zero_mul, add_zero] at hv
        exact hv.1 ((mul_eq_zero.mp ((mul_eq_zero.mp hv.2.2.symm).resolve_right hv.2.1)).resolve_left hC)
      rw [hempty]
      simp
    · rw [if_neg h00]
      by_cases hA : A = 0
      · have hB : B ≠ 0 := fun hB => h00 ⟨hA, hB⟩
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F))
          Prod.snd ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          exact Finset.mem_erase.mpr ⟨hv.2.1, Finset.mem_univ _⟩
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          refine Prod.ext ?_ hvw
          have hv1 : v.1 = B / C := by
            rw [hA] at hv
            simp only [zero_mul, zero_add] at hv
            have : B = C * v.1 := by
              have hmul : (B - C * v.1) * v.2 = 0 := by
                linear_combination hv.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hv.2.1
              linear_combination this
            field_simp
            linear_combination -this
          have hw1 : w.1 = B / C := by
            rw [hA] at hw
            simp only [zero_mul, zero_add] at hw
            have : B = C * w.1 := by
              have hmul : (B - C * w.1) * w.2 = 0 := by
                linear_combination hw.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hw.2.1
              linear_combination this
            field_simp
            linear_combination -this
          rw [hv1, hw1]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      · have hB : B = 0 := by
          by_contra hB
          exact hAB ⟨hA, hB⟩
        refine (Finset.card_le_card_of_injOn (t := univ.erase (0 : F))
          Prod.fst ?_ ?_).trans ?_
        · intro v hv
          have hv := (Finset.mem_filter.mp hv).2
          exact Finset.mem_erase.mpr ⟨hv.1, Finset.mem_univ _⟩
        · intro v hv w hw hvw
          have hv := (Finset.mem_filter.mp hv).2
          have hw := (Finset.mem_filter.mp hw).2
          refine Prod.ext hvw ?_
          have hv2 : v.2 = A / C := by
            rw [hB] at hv
            simp only [zero_mul, add_zero] at hv
            have : A = C * v.2 := by
              have hmul : (A - C * v.2) * v.1 = 0 := by
                linear_combination hv.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hv.1
              linear_combination this
            field_simp
            linear_combination -this
          have hw2 : w.2 = A / C := by
            rw [hB] at hw
            simp only [zero_mul, add_zero] at hw
            have : A = C * w.2 := by
              have hmul : (A - C * w.2) * w.1 = 0 := by
                linear_combination hw.2.2
              have := (mul_eq_zero.mp hmul).resolve_right hw.1
              linear_combination this
            field_simp
            linear_combination -this
          rw [hv2, hw2]
        · rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]

/-- `gvCoeff` is linear in the table. -/
private theorem gvCoeff_combo (θ : F × F) (a b : F) (ℓ : (F × F) × (F × F)) :
    gvCoeff θ (a • α + b • β) ℓ =
      (a * (gvCoeff θ α ℓ).1 + b * (gvCoeff θ β ℓ).1,
       a * (gvCoeff θ α ℓ).2.1 + b * (gvCoeff θ β ℓ).2.1,
       a * (gvCoeff θ α ℓ).2.2 + b * (gvCoeff θ β ℓ).2.2) := by
  unfold gvCoeff
  rw [gv_combo, rr_combo, Ac_combo, Bc_combo]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- Factorisation coefficient identities for a matching line. -/
private def FactIds (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κ lam : F) (ℓ : (F × F) × (F × F)) : Prop :=
  (gvCoeff θ α ℓ).1 = lam * pCA x m n r s ∧
  (gvCoeff θ α ℓ).2.1 = κ * pCA x m n r s - lam * pDA x m n r s ∧
  (gvCoeff θ α ℓ).2.2 = -κ * pDA x m n r s ∧
  (gvCoeff θ β ℓ).1 = lam * pCB x m n r s ∧
  (gvCoeff θ β ℓ).2.1 = κ * pCB x m n r s + lam * pDB x m n r s ∧
  (gvCoeff θ β ℓ).2.2 = κ * pDB x m n r s

/-- Type I matching lines (`κ ≠ 0`). -/
private def typeISet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
  (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ => κf ℓ ≠ 0

/-- Horizontal Type II matching lines (`κ = 0`, `λ ≠ 0`, `v₂ = 0`). -/
private def typeHSet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κf lamf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
  (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ =>
    κf ℓ = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.2.2 = 0

/-- Vertical Type II matching lines (`κ = 0`, `λ ≠ 0`, `v₁ = 0`). -/
private def typeVSet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
    (κf lamf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
  (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ =>
    κf ℓ = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.1.2 = 0

/-- Combo-table coefficients of a matching line:
`(λΔ_π, κΔ_π, 0)`. -/
private theorem gvCoeff_pE_of_factIds {m n r s : Fin 4} {κ lam : F}
    {ℓ : (F × F) × (F × F)} (hids : FactIds x α β θ m n r s κ lam ℓ) :
    (gvCoeff θ (pE x α β m n r s) ℓ).1 = lam * pDelta x m n r s ∧
    (gvCoeff θ (pE x α β m n r s) ℓ).2.1 = κ * pDelta x m n r s ∧
    (gvCoeff θ (pE x α β m n r s) ℓ).2.2 = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hids
  have hcoeff : gvCoeff θ (pE x α β m n r s) ℓ =
      (pDB x m n r s * (gvCoeff θ α ℓ).1 + pDA x m n r s * (gvCoeff θ β ℓ).1,
       pDB x m n r s * (gvCoeff θ α ℓ).2.1 +
         pDA x m n r s * (gvCoeff θ β ℓ).2.1,
       pDB x m n r s * (gvCoeff θ α ℓ).2.2 +
         pDA x m n r s * (gvCoeff θ β ℓ).2.2) := gvCoeff_combo θ _ _ ℓ
  rw [hcoeff]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h1, h2, h3, h4, h5, h6] <;>
    first | (unfold pDelta; ring) | ring

attribute [local instance] Classical.propDecidable in
/-- Horizontal Type II bound (Lemma 4, axis family). -/
private theorem card_typeH_le (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    (κf lamf : (F × F) × (F × F) → F)
    (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s,
      FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
    #(typeHSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 1 ∧
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(typeHSet x α β θ m n r s κf lamf) ≤ 1) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) ≠ 0 →
      #(typeHSet x α β θ m n r s κf lamf) = 0) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) = 0 →
      Bc θ (pE x α β m n r s) ≠ 0 → 1 ≤ #(BLs θ α β) →
      #(typeHSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 2) := by
  classical
  set R := rr θ.1 θ.2 (pE x α β m n r s) with hRdef
  set Astar := Ac θ (pE x α β m n r s) with hAdef
  set Bstar := Bc θ (pE x α β m n r s) with hBdef
  set Δ := pDelta x m n r s with hΔdef
  have hΔne : Δ ≠ 0 := pDelta_ne hx hmn hmr hms hnr hns hrs
  -- Per-line facts.
  have hfact : ∀ ℓ ∈ typeHSet x α β θ m n r s κf lamf,
      ℓ.1.2 ≠ 0 ∧ R * ℓ.2.1 + Astar = 0 ∧
        Bstar * ℓ.2.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ ∧
        ¬ (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0 ∧
          rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β = 0) := by
    intro ℓ hℓ
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    have ids := hids ℓ hℓI
    obtain ⟨hc0, hc1, -⟩ := gvCoeff_pE_of_factIds ids
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    have hv1 : ℓ.1.2 ≠ 0 := by
      intro hv1
      have ha1' : (gvCoeff θ α ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      have hb1' : (gvCoeff θ β ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      rw [ha1', hκ] at ha1
      rw [hb1', hκ] at hb1
      simp only [zero_mul, zero_sub, zero_add] at ha1 hb1
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1)).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    have hRu : R * ℓ.2.1 + Astar = 0 := by
      have h : (R * ℓ.2.1 + Astar) * ℓ.1.2 = 0 := by
        have hc1' := hc1
        unfold gvCoeff at hc1'
        simp only [← hRdef, ← hAdef, ← hBdef] at hc1'
        rw [hκ] at hc1'
        simp only [zero_mul] at hc1'
        linear_combination hc1' - (R * ℓ.1.1 + Bstar) * hv2
      exact (mul_eq_zero.mp h).resolve_right hv1
    have hB : Bstar * ℓ.2.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ := by
      have hc0' := hc0
      unfold gvCoeff at hc0'
      simp only [← hRdef, ← hAdef, ← hBdef] at hc0'
      rw [gv_expand] at hc0'
      linear_combination hc0' - ℓ.1.1 * hRu
    have hD : ¬ (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0 ∧
        rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β = 0) := by
      rintro ⟨hDα, hDβ⟩
      have ha1' : ℓ.1.2 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) =
          -lamf ℓ * pDA x m n r s := by
        have h := ha1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_sub] at h
        linear_combination h - (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) * hv2
      have hb1' : ℓ.1.2 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) =
          lamf ℓ * pDB x m n r s := by
        have h := hb1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_add] at h
        linear_combination h - (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) * hv2
      rw [hDα] at ha1'
      rw [hDβ] at hb1'
      simp only [mul_zero] at ha1' hb1'
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1')).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1'.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    exact ⟨hv1, hRu, hB, hD⟩
  -- A horizontal Type II line is determined by `u₂`.
  have hinj : Set.InjOn (fun ℓ : (F × F) × (F × F) => ℓ.2.1)
      (typeHSet x α β θ m n r s κf lamf) := by
    intro ℓ hℓ ℓ' hℓ' hu
    have hu : ℓ.2.1 = ℓ'.2.1 := hu
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓI', hκ', hlam', hv2'⟩ := Finset.mem_filter.mp hℓ'
    have ids := hids ℓ hℓI
    have ids' := hids ℓ' hℓI'
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    obtain ⟨ha0', ha1', -, hb0', hb1', -⟩ := ids'
    obtain ⟨-, -, hB, hD⟩ := hfact ℓ hℓ
    obtain ⟨-, -, hB', -⟩ := hfact ℓ' hℓ'
    have hlam_eq : lamf ℓ = lamf ℓ' := by
      have h : lamf ℓ * Δ = lamf ℓ' * Δ := by
        rw [← hB, ← hB', hu]
      exact (mul_right_cancel₀ hΔne h)
    have ha1'' : ℓ.1.2 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) * hv2
    have ha1b : ℓ'.1.2 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ'.1.1 + Bc θ α) * hv2'
    have hb1'' : ℓ.1.2 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) * hv2
    have hb1b : ℓ'.1.2 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ'.1.1 + Bc θ β) * hv2'
    have ha0'' : ℓ.1.1 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) +
        (Bc θ α * ℓ.2.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have ha0b : ℓ'.1.1 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) +
        (Bc θ α * ℓ.2.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hb0'' : ℓ.1.1 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) +
        (Bc θ β * ℓ.2.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have hb0b : ℓ'.1.1 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) +
        (Bc θ β * ℓ.2.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hv1eq : ℓ.1.2 = ℓ'.1.2 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.1.2 - ℓ'.1.2) *
            (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) = 0 := by
          linear_combination hb1'' - hb1b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.1.2 - ℓ'.1.2) *
            (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) = 0 := by
          linear_combination ha1'' - ha1b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    have hu1eq : ℓ.1.1 = ℓ'.1.1 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.1.1 - ℓ'.1.1) *
            (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) = 0 := by
          linear_combination hb0'' - hb0b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.1.1 - ℓ'.1.1) *
            (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) = 0 := by
          linear_combination ha0'' - ha0b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    exact Prod.ext (Prod.ext hu1eq hv1eq) (Prod.ext hu (by rw [hv2, hv2']))
  -- Excluded parameter where both derivatives vanish (when `R = A* = 0`).
  have hexcl : R = 0 → Astar = 0 → ∃ e : F,
      rr θ.1 θ.2 α * e + Ac θ α = 0 ∧ rr θ.1 θ.2 β * e + Ac θ β = 0 := by
    intro hR hA
    have hDrel : ∀ u : F, pDB x m n r s * (rr θ.1 θ.2 α * u + Ac θ α) +
        pDA x m n r s * (rr θ.1 θ.2 β * u + Ac θ β) = R * u + Astar := by
      intro u
      rw [hRdef, hAdef, rr_pE, Ac_pE]
      ring
    by_cases hcol : x m + x n = x r + x s
    · have hrrβ : rr θ.1 θ.2 β = 0 := by
        have h := hR
        rw [hRdef, rr_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hAcβ : Ac θ β = 0 := by
        have h := hA
        rw [hAdef, Ac_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hrrα : rr θ.1 θ.2 α ≠ 0 := fun h => hR0 ⟨h, hrrβ⟩
      refine ⟨-Ac θ α / rr θ.1 θ.2 α, ?_, ?_⟩
      · field_simp; ring
      · rw [hrrβ, hAcβ]; ring
    · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
        intro hrrβ
        apply hR0
        constructor
        · have h := hR
          rw [hRdef, rr_pE, hrrβ] at h
          simp [pDB, hcol] at h
          exact h
        · exact hrrβ
      refine ⟨-Ac θ β / rr θ.1 θ.2 β, ?_, ?_⟩
      · have hrel := hDrel (-Ac θ β / rr θ.1 θ.2 β)
        rw [hR, hA] at hrel
        simp only [zero_mul, add_zero] at hrel
        have hDβ : rr θ.1 θ.2 β * (-Ac θ β / rr θ.1 θ.2 β) + Ac θ β = 0 := by
          field_simp; ring
        rw [hDβ] at hrel
        simp only [mul_zero, add_zero] at hrel
        have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
        rw [hpDB] at hrel
        simpa using hrel
      · field_simp; ring
  have hsmall : R ≠ 0 → #(typeHSet x α β θ m n r s κf lamf) ≤ 1 := by
    intro hR
    refine Finset.card_le_one.mpr fun ℓ hℓ ℓ' hℓ' => ?_
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    obtain ⟨-, hRu', -, -⟩ := hfact ℓ' hℓ'
    have hu : ℓ.2.1 = ℓ'.2.1 := by
      have hmul : R * (ℓ.2.1 - ℓ'.2.1) = 0 := by
        linear_combination hRu - hRu'
      have := (mul_eq_zero.mp hmul).resolve_left hR
      linear_combination this
    exact hinj hℓ hℓ' hu
  have hempty : R = 0 → Astar ≠ 0 →
      #(typeHSet x α β θ m n r s κf lamf) = 0 := by
    intro hR hA
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    rw [hR] at hRu
    simp only [zero_mul, zero_add] at hRu
    exact hA hRu
  refine ⟨?_, hsmall, hempty, ?_⟩
  · by_cases hR : R = 0
    · by_cases hA : Astar = 0
      · obtain ⟨e, heα, heβ⟩ := hexcl hR hA
        refine (Finset.card_le_card_of_injOn (t := univ.erase e)
          (fun ℓ => ℓ.2.1) ?_ ?_).trans ?_
        · intro ℓ hℓ
          obtain ⟨-, -, -, hD⟩ := hfact ℓ hℓ
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hu
          have hu : ℓ.2.1 = e := hu
          exact hD ⟨by rw [hu]; exact heα, by rw [hu]; exact heβ⟩
        · intro ℓ hℓ ℓ' hℓ' hu
          exact hinj hℓ hℓ' hu
        · rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
      · rw [hempty hR hA]
        omega
    · have := hsmall hR
      omega
  · intro hR hA hB hb
    obtain ⟨e2, he2α, he2β⟩ := hexcl hR hA
    set e1 := -(pE x α β m n r s) 3 / Bstar with he1def
    have he1 : Bstar * e1 + (pE x α β m n r s) 3 = 0 := by
      rw [he1def]; field_simp; ring
    have hne : e1 ≠ e2 := by
      intro he
      -- Distinctness: a common excluded value forces a horizontal line
      -- inside a hyperbola conic.
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #(BLs θ α β))
      have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
      have hy2 : y.2 = e2 := by
        rw [mem_Zs, gv_expand] at hyE
        simp only [← hRdef, ← hAdef, ← hBdef] at hyE
        have hRA : R * y.2 + Astar = 0 := by rw [hR, hA]; ring
        have h1 : Bstar * y.2 + (pE x α β m n r s) 3 = 0 := by
          linear_combination hyE - y.1 * hRA
        have h2 : Bstar * e2 + (pE x α β m n r s) 3 = 0 := by
          rw [← he]; exact he1
        have hmul : Bstar * (y.2 - e2) = 0 := by
          linear_combination h1 - h2
        have := (mul_eq_zero.mp hmul).resolve_left hB
        linear_combination this
      have hαline : ∀ p : F, gv θ.1 θ.2 α p e2 = 0 := by
        intro p
        have hyα := (mem_BLs.mp hy).1
        rw [gv_expand] at hyα ⊢
        linear_combination hyα + (p - y.1) * he2α -
          (rr θ.1 θ.2 α * y.1 + Bc θ α) * hy2
      have hβline : ∀ p : F, gv θ.1 θ.2 β p e2 = 0 := by
        intro p
        have hyβ := (mem_BLs.mp hy).2
        rw [gv_expand] at hyβ ⊢
        linear_combination hyβ + (p - y.1) * he2β -
          (rr θ.1 θ.2 β * y.1 + Bc θ β) * hy2
      obtain ⟨k, l, hkl, hdtk, hdtl⟩ := exists_two_dt_ne hndt
      obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 hkl hdtk hdtl
      have hsub : univ.image (fun p : F => (p, e2)) ⊆
          Zs θ.1 θ.2 (tab x α β k) := by
        intro z hz
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_Zs, gv_tab, hαline p, hβline p]
        ring
      have hcard1 : #(univ.image (fun p : F => (p, e2))) = Fintype.card F := by
        rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.fst h),
          Finset.card_univ]
      have hcard2 : #(Zs θ.1 θ.2 (tab x α β k)) = Fintype.card F - 1 :=
        Zs_hyp hkrr hkdt
      have := Finset.card_le_card hsub
      omega
    refine (Finset.card_le_card_of_injOn (t := (univ.erase e1).erase e2)
      (fun ℓ => ℓ.2.1) ?_ ?_).trans ?_
    · intro ℓ hℓ
      obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, -, hBℓ, hD⟩ := hfact ℓ hℓ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro hu
        have hu : ℓ.2.1 = e2 := hu
        exact hD ⟨by rw [hu]; exact he2α, by rw [hu]; exact he2β⟩
      · intro hu
        have hu : ℓ.2.1 = e1 := hu
        have hne0 : Bstar * ℓ.2.1 + (pE x α β m n r s) 3 ≠ 0 := by
          rw [hBℓ]
          exact mul_ne_zero hlam hΔne
        rw [hu] at hne0
        exact hne0 he1
    · intro ℓ hℓ ℓ' hℓ' hu
      exact hinj hℓ hℓ' hu
    · have he2mem : e2 ∈ univ.erase e1 :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem he2mem,
        Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ]
      omega

/-- Vertical Type II bound (Lemma 4, axis family). -/
private theorem card_typeV_le (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    (κf lamf : (F × F) × (F × F) → F)
    (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s,
      FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
    #(typeVSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 1 ∧
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(typeVSet x α β θ m n r s κf lamf) ≤ 1) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Bc θ (pE x α β m n r s) ≠ 0 →
      #(typeVSet x α β θ m n r s κf lamf) = 0) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Bc θ (pE x α β m n r s) = 0 →
      Ac θ (pE x α β m n r s) ≠ 0 → 1 ≤ #(BLs θ α β) →
      #(typeVSet x α β θ m n r s κf lamf) ≤ Fintype.card F - 2) := by
  classical
  set R := rr θ.1 θ.2 (pE x α β m n r s) with hRdef
  set Astar := Ac θ (pE x α β m n r s) with hAdef
  set Bstar := Bc θ (pE x α β m n r s) with hBdef
  set Δ := pDelta x m n r s with hΔdef
  have hΔne : Δ ≠ 0 := pDelta_ne hx hmn hmr hms hnr hns hrs
  -- Per-line facts.
  have hfact : ∀ ℓ ∈ typeVSet x α β θ m n r s κf lamf,
      ℓ.2.2 ≠ 0 ∧ R * ℓ.1.1 + Bstar = 0 ∧
        Astar * ℓ.1.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ ∧
        ¬ (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0 ∧
          rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β = 0) := by
    intro ℓ hℓ
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    have ids := hids ℓ hℓI
    obtain ⟨hc0, hc1, -⟩ := gvCoeff_pE_of_factIds ids
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    have hv1 : ℓ.2.2 ≠ 0 := by
      intro hv1
      have ha1' : (gvCoeff θ α ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      have hb1' : (gvCoeff θ β ℓ).2.1 = 0 := by
        unfold gvCoeff; simp [hv1, hv2]
      rw [ha1', hκ] at ha1
      rw [hb1', hκ] at hb1
      simp only [zero_mul, zero_sub, zero_add] at ha1 hb1
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1)).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    have hRu : R * ℓ.1.1 + Bstar = 0 := by
      have h : (R * ℓ.1.1 + Bstar) * ℓ.2.2 = 0 := by
        have hc1' := hc1
        unfold gvCoeff at hc1'
        simp only [← hRdef, ← hAdef, ← hBdef] at hc1'
        rw [hκ] at hc1'
        simp only [zero_mul] at hc1'
        linear_combination hc1' - (R * ℓ.2.1 + Astar) * hv2
      exact (mul_eq_zero.mp h).resolve_right hv1
    have hB : Astar * ℓ.1.1 + (pE x α β m n r s) 3 = lamf ℓ * Δ := by
      have hc0' := hc0
      unfold gvCoeff at hc0'
      simp only [← hRdef, ← hAdef, ← hBdef] at hc0'
      rw [gv_expand] at hc0'
      linear_combination hc0' - ℓ.2.1 * hRu
    have hD : ¬ (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0 ∧
        rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β = 0) := by
      rintro ⟨hDα, hDβ⟩
      have ha1' : ℓ.2.2 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) =
          -lamf ℓ * pDA x m n r s := by
        have h := ha1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_sub] at h
        linear_combination h - (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) * hv2
      have hb1' : ℓ.2.2 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) =
          lamf ℓ * pDB x m n r s := by
        have h := hb1
        unfold gvCoeff at h
        rw [hκ] at h
        simp only [zero_mul, zero_add] at h
        linear_combination h - (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) * hv2
      rw [hDα] at ha1'
      rw [hDβ] at hb1'
      simp only [mul_zero] at ha1' hb1'
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show lamf ℓ * pDA x m n r s = 0 by
          linear_combination ha1')).resolve_left hlam
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb1'.symm).resolve_left hlam
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    exact ⟨hv1, hRu, hB, hD⟩
  -- A horizontal Type II line is determined by `u₁`.
  have hinj : Set.InjOn (fun ℓ : (F × F) × (F × F) => ℓ.1.1)
      (typeVSet x α β θ m n r s κf lamf) := by
    intro ℓ hℓ ℓ' hℓ' hu
    have hu : ℓ.1.1 = ℓ'.1.1 := hu
    obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hℓI', hκ', hlam', hv2'⟩ := Finset.mem_filter.mp hℓ'
    have ids := hids ℓ hℓI
    have ids' := hids ℓ' hℓI'
    obtain ⟨ha0, ha1, -, hb0, hb1, -⟩ := ids
    obtain ⟨ha0', ha1', -, hb0', hb1', -⟩ := ids'
    obtain ⟨-, -, hB, hD⟩ := hfact ℓ hℓ
    obtain ⟨-, -, hB', -⟩ := hfact ℓ' hℓ'
    have hlam_eq : lamf ℓ = lamf ℓ' := by
      have h : lamf ℓ * Δ = lamf ℓ' * Δ := by
        rw [← hB, ← hB', hu]
      exact (mul_right_cancel₀ hΔne h)
    have ha1'' : ℓ.2.2 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) * hv2
    have ha1b : ℓ'.2.2 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) =
        -lamf ℓ * pDA x m n r s := by
      have h := ha1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_sub] at h
      linear_combination h - (rr θ.1 θ.2 α * ℓ'.2.1 + Ac θ α) * hv2'
    have hb1'' : ℓ.2.2 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1
      unfold gvCoeff at h
      rw [hκ] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) * hv2
    have hb1b : ℓ'.2.2 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) =
        lamf ℓ * pDB x m n r s := by
      have h := hb1'
      unfold gvCoeff at h
      rw [hκ', ← hu, ← hlam_eq] at h
      simp only [zero_mul, zero_add] at h
      linear_combination h - (rr θ.1 θ.2 β * ℓ'.2.1 + Ac θ β) * hv2'
    have ha0'' : ℓ.2.1 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) +
        (Ac θ α * ℓ.1.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have ha0b : ℓ'.2.1 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) +
        (Ac θ α * ℓ.1.1 + α 3) = lamf ℓ * pCA x m n r s := by
      have h := ha0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hb0'' : ℓ.2.1 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) +
        (Ac θ β * ℓ.1.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0
      unfold gvCoeff at h
      rw [gv_expand] at h
      linear_combination h
    have hb0b : ℓ'.2.1 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) +
        (Ac θ β * ℓ.1.1 + β 3) = lamf ℓ * pCB x m n r s := by
      have h := hb0'
      unfold gvCoeff at h
      rw [gv_expand, ← hu, ← hlam_eq] at h
      linear_combination h
    have hv1eq : ℓ.2.2 = ℓ'.2.2 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.2.2 - ℓ'.2.2) *
            (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) = 0 := by
          linear_combination hb1'' - hb1b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.2.2 - ℓ'.2.2) *
            (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) = 0 := by
          linear_combination ha1'' - ha1b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    have hu1eq : ℓ.2.1 = ℓ'.2.1 := by
      by_cases hDα : rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0
      · have hDβ : rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β ≠ 0 :=
          fun h => hD ⟨hDα, h⟩
        have hmul : (ℓ.2.1 - ℓ'.2.1) *
            (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) = 0 := by
          linear_combination hb0'' - hb0b
        have := (mul_eq_zero.mp hmul).resolve_right hDβ
        linear_combination this
      · have hmul : (ℓ.2.1 - ℓ'.2.1) *
            (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) = 0 := by
          linear_combination ha0'' - ha0b
        have := (mul_eq_zero.mp hmul).resolve_right hDα
        linear_combination this
    exact Prod.ext (Prod.ext hu (by rw [hv2, hv2'])) (Prod.ext hu1eq hv1eq)
  -- Excluded parameter where both derivatives vanish (when `R = A* = 0`).
  have hexcl : R = 0 → Bstar = 0 → ∃ e : F,
      rr θ.1 θ.2 α * e + Bc θ α = 0 ∧ rr θ.1 θ.2 β * e + Bc θ β = 0 := by
    intro hR hA
    have hDrel : ∀ u : F, pDB x m n r s * (rr θ.1 θ.2 α * u + Bc θ α) +
        pDA x m n r s * (rr θ.1 θ.2 β * u + Bc θ β) = R * u + Bstar := by
      intro u
      rw [hRdef, hBdef, rr_pE, Bc_pE]
      ring
    by_cases hcol : x m + x n = x r + x s
    · have hrrβ : rr θ.1 θ.2 β = 0 := by
        have h := hR
        rw [hRdef, rr_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hBcβ : Bc θ β = 0 := by
        have h := hA
        rw [hBdef, Bc_pE] at h
        simp [pDA, pDB, hcol] at h
        exact h
      have hrrα : rr θ.1 θ.2 α ≠ 0 := fun h => hR0 ⟨h, hrrβ⟩
      refine ⟨-Bc θ α / rr θ.1 θ.2 α, ?_, ?_⟩
      · field_simp; ring
      · rw [hrrβ, hBcβ]; ring
    · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
        intro hrrβ
        apply hR0
        constructor
        · have h := hR
          rw [hRdef, rr_pE, hrrβ] at h
          simp [pDB, hcol] at h
          exact h
        · exact hrrβ
      refine ⟨-Bc θ β / rr θ.1 θ.2 β, ?_, ?_⟩
      · have hrel := hDrel (-Bc θ β / rr θ.1 θ.2 β)
        rw [hR, hA] at hrel
        simp only [zero_mul, add_zero] at hrel
        have hDβ : rr θ.1 θ.2 β * (-Bc θ β / rr θ.1 θ.2 β) + Bc θ β = 0 := by
          field_simp; ring
        rw [hDβ] at hrel
        simp only [mul_zero, add_zero] at hrel
        have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
        rw [hpDB] at hrel
        simpa using hrel
      · field_simp; ring
  have hsmall : R ≠ 0 → #(typeVSet x α β θ m n r s κf lamf) ≤ 1 := by
    intro hR
    refine Finset.card_le_one.mpr fun ℓ hℓ ℓ' hℓ' => ?_
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    obtain ⟨-, hRu', -, -⟩ := hfact ℓ' hℓ'
    have hu : ℓ.1.1 = ℓ'.1.1 := by
      have hmul : R * (ℓ.1.1 - ℓ'.1.1) = 0 := by
        linear_combination hRu - hRu'
      have := (mul_eq_zero.mp hmul).resolve_left hR
      linear_combination this
    exact hinj hℓ hℓ' hu
  have hempty : R = 0 → Bstar ≠ 0 →
      #(typeVSet x α β θ m n r s κf lamf) = 0 := by
    intro hR hA
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    obtain ⟨-, hRu, -, -⟩ := hfact ℓ hℓ
    rw [hR] at hRu
    simp only [zero_mul, zero_add] at hRu
    exact hA hRu
  refine ⟨?_, hsmall, hempty, ?_⟩
  · by_cases hR : R = 0
    · by_cases hA : Bstar = 0
      · obtain ⟨e, heα, heβ⟩ := hexcl hR hA
        refine (Finset.card_le_card_of_injOn (t := univ.erase e)
          (fun ℓ => ℓ.1.1) ?_ ?_).trans ?_
        · intro ℓ hℓ
          obtain ⟨-, -, -, hD⟩ := hfact ℓ hℓ
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
          intro hu
          have hu : ℓ.1.1 = e := hu
          exact hD ⟨by rw [hu]; exact heα, by rw [hu]; exact heβ⟩
        · intro ℓ hℓ ℓ' hℓ' hu
          exact hinj hℓ hℓ' hu
        · rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ]
      · rw [hempty hR hA]
        omega
    · have := hsmall hR
      omega
  · intro hR hA hB hb
    obtain ⟨e2, he2α, he2β⟩ := hexcl hR hA
    set e1 := -(pE x α β m n r s) 3 / Astar with he1def
    have he1 : Astar * e1 + (pE x α β m n r s) 3 = 0 := by
      rw [he1def]; field_simp; ring
    have hne : e1 ≠ e2 := by
      intro he
      -- Distinctness: a common excluded value forces a vertical line
      -- inside a hyperbola conic.
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #(BLs θ α β))
      have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
      have hy2 : y.1 = e2 := by
        rw [mem_Zs, gv_expand] at hyE
        simp only [← hRdef, ← hAdef, ← hBdef] at hyE
        have hRA : R * y.1 + Bstar = 0 := by rw [hR, hA]; ring
        have h1 : Astar * y.1 + (pE x α β m n r s) 3 = 0 := by
          linear_combination hyE - y.2 * hRA
        have h2 : Astar * e2 + (pE x α β m n r s) 3 = 0 := by
          rw [← he]; exact he1
        have hmul : Astar * (y.1 - e2) = 0 := by
          linear_combination h1 - h2
        have := (mul_eq_zero.mp hmul).resolve_left hB
        linear_combination this
      have hαline : ∀ p : F, gv θ.1 θ.2 α e2 p = 0 := by
        intro p
        have hyα := (mem_BLs.mp hy).1
        rw [gv_expand] at hyα ⊢
        linear_combination hyα + (p - y.2) * he2α -
          (rr θ.1 θ.2 α * y.2 + Ac θ α) * hy2
      have hβline : ∀ p : F, gv θ.1 θ.2 β e2 p = 0 := by
        intro p
        have hyβ := (mem_BLs.mp hy).2
        rw [gv_expand] at hyβ ⊢
        linear_combination hyβ + (p - y.2) * he2β -
          (rr θ.1 θ.2 β * y.2 + Ac θ β) * hy2
      obtain ⟨k, l, hkl, hdtk, hdtl⟩ := exists_two_dt_ne hndt
      obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 hkl hdtk hdtl
      have hsub : univ.image (fun p : F => (e2, p)) ⊆
          Zs θ.1 θ.2 (tab x α β k) := by
        intro z hz
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
        rw [mem_Zs, gv_tab, hαline p, hβline p]
        ring
      have hcard1 : #(univ.image (fun p : F => (e2, p))) = Fintype.card F := by
        rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.snd h),
          Finset.card_univ]
      have hcard2 : #(Zs θ.1 θ.2 (tab x α β k)) = Fintype.card F - 1 :=
        Zs_hyp hkrr hkdt
      have := Finset.card_le_card hsub
      omega
    refine (Finset.card_le_card_of_injOn (t := (univ.erase e1).erase e2)
      (fun ℓ => ℓ.1.1) ?_ ?_).trans ?_
    · intro ℓ hℓ
      obtain ⟨hℓI, hκ, hlam, hv2⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, -, hBℓ, hD⟩ := hfact ℓ hℓ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro hu
        have hu : ℓ.1.1 = e2 := hu
        exact hD ⟨by rw [hu]; exact he2α, by rw [hu]; exact he2β⟩
      · intro hu
        have hu : ℓ.1.1 = e1 := hu
        have hne0 : Astar * ℓ.1.1 + (pE x α β m n r s) 3 ≠ 0 := by
          rw [hBℓ]
          exact mul_ne_zero hlam hΔne
        rw [hu] at hne0
        exact hne0 he1
    · intro ℓ hℓ ℓ' hℓ' hu
      exact hinj hℓ hℓ' hu
    · have he2mem : e2 ∈ univ.erase e1 :=
        Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem he2mem,
        Finset.card_erase_of_mem (Finset.mem_univ e1), Finset.card_univ]
      omega

attribute [local instance] Classical.propDecidable in
/-- Type I bound (Lemma 4): empty for small partitions; for large
partitions, injection into `BL × {non-axis conic directions}`. -/
private theorem card_typeI_le (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
    (κf lamf : (F × F) × (F × F) → F)
    (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s,
      FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(typeISet x α β θ m n r s κf) = 0) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 →
      #(typeISet x α β θ m n r s κf) ≤ #(BLs θ α β) *
        (if Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) ≠ 0
          then Fintype.card F - 2
         else if Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) = 0
          then 0 else Fintype.card F - 1)) := by
  classical
  set R := rr θ.1 θ.2 (pE x α β m n r s) with hRdef
  set Astar := Ac θ (pE x α β m n r s) with hAdef
  set Bstar := Bc θ (pE x α β m n r s) with hBdef
  set Δ := pDelta x m n r s with hΔdef
  have hΔne : Δ ≠ 0 := pDelta_ne hx hmn hmr hms hnr hns hrs
  set K : F := if x m + x n = x r + x s then -rr θ.1 θ.2 α else rr θ.1 θ.2 β
    with hKdef
  -- Per-line facts.
  have hfact : ∀ ℓ ∈ typeISet x α β θ m n r s κf,
      ℓ.1.2 ≠ 0 ∧ ℓ.2.2 ≠ 0 ∧ R = 0 ∧ κf ℓ = K * ℓ.1.2 * ℓ.2.2 ∧
        Astar * ℓ.1.2 + Bstar * ℓ.2.2 = (K * Δ) * ℓ.1.2 * ℓ.2.2 ∧
        pt ℓ (-lamf ℓ / κf ℓ) ∈ BLs θ α β := by
    intro ℓ hℓ
    obtain ⟨hℓI, hκ⟩ := Finset.mem_filter.mp hℓ
    have ids := hids ℓ hℓI
    obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ := ids
    have hv : ℓ.1.2 * ℓ.2.2 ≠ 0 := by
      intro hv
      have ha2' : (gvCoeff θ α ℓ).2.2 = 0 := by
        unfold gvCoeff
        rw [show rr θ.1 θ.2 α * ℓ.1.2 * ℓ.2.2 =
          rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) by ring, hv]
        ring
      have hb2' : (gvCoeff θ β ℓ).2.2 = 0 := by
        unfold gvCoeff
        rw [show rr θ.1 θ.2 β * ℓ.1.2 * ℓ.2.2 =
          rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) by ring, hv]
        ring
      rw [ha2'] at ha2
      rw [hb2'] at hb2
      have hDA : pDA x m n r s = 0 :=
        (mul_eq_zero.mp (show κf ℓ * pDA x m n r s = 0 by
          linear_combination ha2)).resolve_left hκ
      have hDB : pDB x m n r s = 0 :=
        (mul_eq_zero.mp hb2.symm).resolve_left hκ
      exact pDA_pDB_ne ⟨hDA, hDB⟩
    have hv1 : ℓ.1.2 ≠ 0 := fun h => hv (by rw [h]; ring)
    have hv2 : ℓ.2.2 ≠ 0 := fun h => hv (by rw [h]; ring)
    have hR : R = 0 := by
      have hmul : R * (ℓ.1.2 * ℓ.2.2) = 0 := by
        have ha2' : rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) =
            -κf ℓ * pDA x m n r s := by
          have h := ha2
          unfold gvCoeff at h
          linear_combination h
        have hb2' : rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) =
            κf ℓ * pDB x m n r s := by
          have h := hb2
          unfold gvCoeff at h
          linear_combination h
        rw [hRdef, rr_pE]
        linear_combination pDB x m n r s * ha2' + pDA x m n r s * hb2'
      exact (mul_eq_zero.mp hmul).resolve_right hv
    have hκeq : κf ℓ = K * ℓ.1.2 * ℓ.2.2 := by
      by_cases hcol : x m + x n = x r + x s
      · have hpDA : pDA x m n r s = 1 := by simp [pDA, hcol]
        have ha2' : rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) = -κf ℓ := by
          have h := ha2
          unfold gvCoeff at h
          rw [hpDA] at h
          linear_combination h
        rw [hKdef, if_pos hcol]
        linear_combination ha2'
      · have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
        have hb2' : rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) = κf ℓ := by
          have h := hb2
          unfold gvCoeff at h
          rw [hpDB] at h
          linear_combination h
        rw [hKdef, if_neg hcol]
        linear_combination -hb2'
    have hconic : Astar * ℓ.1.2 + Bstar * ℓ.2.2 =
        (K * Δ) * ℓ.1.2 * ℓ.2.2 := by
      obtain ⟨-, hc1, -⟩ := gvCoeff_pE_of_factIds ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩
      unfold gvCoeff at hc1
      simp only [← hRdef, ← hAdef, ← hBdef, ← hΔdef] at hc1
      rw [hR] at hc1
      simp only [zero_mul, zero_add] at hc1
      linear_combination hc1 + Δ * hκeq
    have hBL : pt ℓ (-lamf ℓ / κf ℓ) ∈ BLs θ α β := by
      have ht0 : κf ℓ * (-lamf ℓ / κf ℓ) + lamf ℓ = 0 := by
        field_simp; ring
      rw [mem_BLs]
      constructor
      · rw [gv_pt]
        linear_combination ha0 + (-lamf ℓ / κf ℓ) * ha1 +
          (-lamf ℓ / κf ℓ) ^ 2 * ha2 +
          (pCA x m n r s - pDA x m n r s * (-lamf ℓ / κf ℓ)) * ht0
      · rw [gv_pt]
        linear_combination hb0 + (-lamf ℓ / κf ℓ) * hb1 +
          (-lamf ℓ / κf ℓ) ^ 2 * hb2 +
          (pCB x m n r s + pDB x m n r s * (-lamf ℓ / κf ℓ)) * ht0
    exact ⟨hv1, hv2, hR, hκeq, hconic, hBL⟩
  refine ⟨?_, ?_⟩
  · intro hR
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ℓ hℓ
    obtain ⟨-, -, hR', -, -, -⟩ := hfact ℓ hℓ
    exact hR hR'
  · intro hR
    have hK : K ≠ 0 := by
      by_cases hcol : x m + x n = x r + x s
      · have hrrβ : rr θ.1 θ.2 β = 0 := by
          have h := hR
          rw [hRdef, rr_pE] at h
          simp [pDA, pDB, hcol] at h
          exact h
        rw [hKdef, if_pos hcol]
        exact neg_ne_zero.mpr (fun h => hR0 ⟨h, hrrβ⟩)
      · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
          intro hrrβ
          apply hR0
          constructor
          · have h := hR
            rw [hRdef, rr_pE, hrrβ] at h
            simp [pDB, hcol] at h
            exact h
          · exact hrrβ
        rw [hKdef, if_neg hcol]
        exact hrrβ
    -- Injection into `BL × conic`.
    refine (Finset.card_le_card_of_injOn
      (t := BLs θ α β ×ˢ (univ.filter fun v : F × F =>
        v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ Astar * v.1 + Bstar * v.2 =
          (K * Δ) * v.1 * v.2))
      (fun ℓ => (pt ℓ (-lamf ℓ / κf ℓ), (ℓ.1.2, ℓ.2.2))) ?_ ?_).trans ?_
    · intro ℓ hℓ
      obtain ⟨hv1, hv2, -, -, hconic, hBL⟩ := hfact ℓ hℓ
      exact Finset.mem_product.mpr ⟨hBL, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hv1, hv2, hconic⟩⟩
    · intro ℓ hℓ ℓ' hℓ' heq
      obtain ⟨hℓI, hκ⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hℓI', hκ'⟩ := Finset.mem_filter.mp hℓ'
      have ids := hids ℓ hℓI
      have ids' := hids ℓ' hℓI'
      obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ := ids
      obtain ⟨ha0', ha1', ha2', hb0', hb1', hb2'⟩ := ids'
      obtain ⟨-, -, -, hκeq, -, -⟩ := hfact ℓ hℓ
      obtain ⟨-, -, -, hκeq', -, -⟩ := hfact ℓ' hℓ'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hy, hv1eq, hv2eq⟩ := heq
      have hκeq'' : κf ℓ = κf ℓ' := by
        rw [hκeq, hκeq', hv1eq, hv2eq]
      -- Derivative identities recover `t₀`.
      have hDα : ∀ (ℓ : (F × F) × (F × F)) (κ lam : F),
          FactIds x α β θ m n r s κ lam ℓ → κ ≠ 0 →
          (rr θ.1 θ.2 α * (pt ℓ (-lam / κ)).2 + Ac θ α) * ℓ.1.2 +
            (rr θ.1 θ.2 α * (pt ℓ (-lam / κ)).1 + Bc θ α) * ℓ.2.2 =
            κ * (pCA x m n r s - pDA x m n r s * (-lam / κ)) := by
        intro ℓ κ lam hidsℓ hκℓ
        obtain ⟨-, ha1, ha2, -, -, -⟩ := hidsℓ
        have ht0 : κ * (-lam / κ) + lam = 0 := by field_simp; ring
        unfold gvCoeff at ha1 ha2
        simp only [pt]
        linear_combination ha1 + 2 * (-lam / κ) * ha2 -
          pDA x m n r s * ht0
      have hDβ : ∀ (ℓ : (F × F) × (F × F)) (κ lam : F),
          FactIds x α β θ m n r s κ lam ℓ → κ ≠ 0 →
          (rr θ.1 θ.2 β * (pt ℓ (-lam / κ)).2 + Ac θ β) * ℓ.1.2 +
            (rr θ.1 θ.2 β * (pt ℓ (-lam / κ)).1 + Bc θ β) * ℓ.2.2 =
            κ * (pCB x m n r s + pDB x m n r s * (-lam / κ)) := by
        intro ℓ κ lam hidsℓ hκℓ
        obtain ⟨-, -, -, -, hb1, hb2⟩ := hidsℓ
        have ht0 : κ * (-lam / κ) + lam = 0 := by field_simp; ring
        unfold gvCoeff at hb1 hb2
        simp only [pt]
        linear_combination hb1 + 2 * (-lam / κ) * hb2 +
          pDB x m n r s * ht0
      have ht0eq : -lamf ℓ / κf ℓ = -lamf ℓ' / κf ℓ' := by
        by_cases hcol : x m + x n = x r + x s
        · have hpDA : pDA x m n r s = 1 := by simp [pDA, hcol]
          have h1 := hDα ℓ (κf ℓ) (lamf ℓ) ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ hκ
          have h2 := hDα ℓ' (κf ℓ') (lamf ℓ') ⟨ha0', ha1', ha2', hb0', hb1', hb2'⟩ hκ'
          rw [hpDA] at h1
          rw [← hy, ← hv1eq, ← hv2eq, hpDA] at h2
          have hmul : κf ℓ * ((-lamf ℓ / κf ℓ) - (-lamf ℓ' / κf ℓ')) = 0 := by
            linear_combination h1 - h2 + (pCA x m n r s - (-lamf ℓ' / κf ℓ')) * hκeq''
          have := (mul_eq_zero.mp hmul).resolve_left hκ
          linear_combination this
        · have hpDB : pDB x m n r s = 1 := by simp [pDB, hcol]
          have h1 := hDβ ℓ (κf ℓ) (lamf ℓ) ⟨ha0, ha1, ha2, hb0, hb1, hb2⟩ hκ
          have h2 := hDβ ℓ' (κf ℓ') (lamf ℓ') ⟨ha0', ha1', ha2', hb0', hb1', hb2'⟩ hκ'
          rw [hpDB] at h1
          rw [← hy, ← hv1eq, ← hv2eq, hpDB] at h2
          have hmul : κf ℓ * ((-lamf ℓ / κf ℓ) - (-lamf ℓ' / κf ℓ')) = 0 := by
            linear_combination h2 - h1 - (pCB x m n r s + (-lamf ℓ' / κf ℓ')) * hκeq''
          have := (mul_eq_zero.mp hmul).resolve_left hκ
          linear_combination this
      have hu1eq : ℓ.1.1 = ℓ'.1.1 := by
        have h := congrArg Prod.fst hy
        simp only [pt] at h
        rw [ht0eq, hv1eq] at h
        linear_combination h
      have hu2eq : ℓ.2.1 = ℓ'.2.1 := by
        have h := congrArg Prod.snd hy
        simp only [pt] at h
        rw [ht0eq, hv2eq] at h
        linear_combination h
      exact Prod.ext (Prod.ext hu1eq hv1eq) (Prod.ext hu2eq hv2eq)
    · rw [Finset.card_product]
      refine Nat.mul_le_mul_left _ ?_
      have hC : K * Δ ≠ 0 := mul_ne_zero hK hΔne
      have h := conic_count (A := Astar) (B := Bstar) (C := K * Δ) hC
      exact h

/-- Compensation (Class C Lemma 4): dt-all, large partition, exactly one
of `A*, B*` zero implies `|BL| ≤ 1`. -/
private theorem card_BLs_le_one_of_exactly_one (hx : Function.Injective x)
    (hInd : Ind α β) (hR0 : ¬ R0 θ α β)
    (hdtall : ∀ k : Fin 4, dt (tab x α β k) ≠ 0)
    {m n r s : Fin 4}
    (hR : rr θ.1 θ.2 (pE x α β m n r s) = 0)
    (hone : (Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
      (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) :
    #(BLs θ α β) ≤ 1 := by
  by_contra hb
  push Not at hb
  obtain ⟨y1, hy1, y2, hy2, hyne⟩ := Finset.one_lt_card.mp hb
  obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 (by decide : (0 : Fin 4) ≠ 1)
    (hdtall 0) (hdtall 1)
  have hcard2 : #(Zs θ.1 θ.2 (tab x α β k)) = Fintype.card F - 1 :=
    Zs_hyp hkrr hkdt
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  rcases hone with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · -- `BL` lies on a horizontal line; every table conic contains it.
    have hyE1 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy1
    have hyE2 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy2
    rw [mem_Zs, gv_expand, hR, hA] at hyE1 hyE2
    simp only [zero_mul, add_zero, zero_add] at hyE1 hyE2
    have hyeq : y2.2 = y1.2 := by
      have hmul : Bc θ (pE x α β m n r s) * (y2.2 - y1.2) = 0 := by
        linear_combination hyE2 - hyE1
      have := (mul_eq_zero.mp hmul).resolve_left hB
      linear_combination this
    have hy1ne : y1.1 ≠ y2.1 := by
      intro h
      exact hyne (Prod.ext h hyeq.symm)
    have hline : ∀ (E : Fin 4 → F), gv θ.1 θ.2 E y1.1 y1.2 = 0 →
        gv θ.1 θ.2 E y2.1 y2.2 = 0 → ∀ p : F, gv θ.1 θ.2 E p y1.2 = 0 := by
      intro E hE1 hE2 p
      rw [gv_expand] at hE1 hE2 ⊢
      have hD : rr θ.1 θ.2 E * y1.2 + Ac θ E = 0 := by
        have hmul : (y1.1 - y2.1) * (rr θ.1 θ.2 E * y1.2 + Ac θ E) = 0 := by
          linear_combination hE1 - hE2 + (rr θ.1 θ.2 E * y2.1 + Bc θ E) * hyeq
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy1ne)
      linear_combination hE1 + (p - y1.1) * hD
    have hsub : univ.image (fun p : F => (p, y1.2)) ⊆
        Zs θ.1 θ.2 (tab x α β k) := by
      intro z hz
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_Zs, gv_tab,
        hline α (mem_BLs.mp hy1).1 (mem_BLs.mp hy2).1 p,
        hline β (mem_BLs.mp hy1).2 (mem_BLs.mp hy2).2 p]
      ring
    have hcard1 : #(univ.image (fun p : F => (p, y1.2))) = Fintype.card F := by
      rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.fst h),
        Finset.card_univ]
    have := Finset.card_le_card hsub
    omega
  · -- `BL` lies on a vertical line.
    have hyE1 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy1
    have hyE2 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy2
    rw [mem_Zs, gv_expand, hR, hB] at hyE1 hyE2
    simp only [zero_mul, add_zero, zero_add] at hyE1 hyE2
    have hyeq : y2.1 = y1.1 := by
      have hmul : Ac θ (pE x α β m n r s) * (y2.1 - y1.1) = 0 := by
        linear_combination hyE2 - hyE1
      have := (mul_eq_zero.mp hmul).resolve_left hA
      linear_combination this
    have hy2ne : y1.2 ≠ y2.2 := by
      intro h
      exact hyne (Prod.ext hyeq.symm h)
    have hline : ∀ (E : Fin 4 → F), gv θ.1 θ.2 E y1.1 y1.2 = 0 →
        gv θ.1 θ.2 E y2.1 y2.2 = 0 → ∀ p : F, gv θ.1 θ.2 E y1.1 p = 0 := by
      intro E hE1 hE2 p
      rw [gv_expand] at hE1 hE2 ⊢
      have hD : rr θ.1 θ.2 E * y1.1 + Bc θ E = 0 := by
        have hmul : (y1.2 - y2.2) * (rr θ.1 θ.2 E * y1.1 + Bc θ E) = 0 := by
          linear_combination hE1 - hE2 + (rr θ.1 θ.2 E * y2.2 + Ac θ E) * hyeq
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy2ne)
      linear_combination hE1 + (p - y1.2) * hD
    have hsub : univ.image (fun p : F => (y1.1, p)) ⊆
        Zs θ.1 θ.2 (tab x α β k) := by
      intro z hz
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hz
      rw [mem_Zs, gv_tab,
        hline α (mem_BLs.mp hy1).1 (mem_BLs.mp hy2).1 p,
        hline β (mem_BLs.mp hy1).2 (mem_BLs.mp hy2).2 p]
      ring
    have hcard1 : #(univ.image (fun p : F => (y1.1, p))) = Fintype.card F := by
      rw [Finset.card_image_of_injective _ (fun p q h => congrArg Prod.snd h),
        Finset.card_univ]
    have := Finset.card_le_card hsub
    omega

attribute [local instance] Classical.propDecidable in
/-- Partition intersection bounds (Lemma 4, assembled cases). -/
private theorem part_inter_cases (hx : Function.Injective x) (hInd : Ind α β)
    (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ Fintype.card F)
    {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
    (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
    (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤ #(BLs θ α β) + 2) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) ≠ 0 →
      Bc θ (pE x α β m n r s) ≠ 0 →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
        #(BLs θ α β) * (Fintype.card F - 1)) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 →
      ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
       (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
          #(BLs θ α β) * (Fintype.card F - 1) + (Fintype.card F - 1) +
            #(BLs θ α β) ∧
        (1 ≤ #(BLs θ α β) →
          #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
            #(BLs θ α β) * (Fintype.card F - 1) + (Fintype.card F - 2) +
              #(BLs θ α β))) ∧
    (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) = 0 →
      Bc θ (pE x α β m n r s) = 0 →
      #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤ 2 * Fintype.card F - 2) := by
  classical
  set Iset := Ev x α β θ m n ∩ Ev x α β θ r s with hIdef
  obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
  have hb2 : #(BLs θ α β) ≤ 2 := card_BLs_le hx hInd hkdt
  have hex : ∀ ℓ : (F × F) × (F × F), ∃ κ lam : F,
      ℓ ∈ Iset → FactIds x α β θ m n r s κ lam ℓ := by
    intro ℓ
    by_cases hℓ : ℓ ∈ Iset
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hℓ
      obtain ⟨κ, lam, hids⟩ := factorisation hx hmn hmr hms hnr hns hrs h1 h2
      exact ⟨κ, lam, fun _ => hids⟩
    · exact ⟨0, 0, fun h => absurd h hℓ⟩
  choose κf lamf hids using hex
  have hids' : ∀ ℓ ∈ Iset, FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ :=
    fun ℓ hℓ => hids ℓ hℓ
  have hcover : Iset ⊆ constLines (BLs θ α β) ∪ typeISet x α β θ m n r s κf ∪
      typeHSet x α β θ m n r s κf lamf ∪ typeVSet x α β θ m n r s κf lamf := by
    intro ℓ hℓ
    have ids := hids' ℓ hℓ
    obtain ⟨ha0, ha1, ha2, hb0, hb1, hb2'⟩ := ids
    by_cases hκ : κf ℓ ≠ 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hℓ, hκ⟩)))
    · push Not at hκ
      by_cases hlam : lamf ℓ = 0
      · -- Type 0: constant base line.
        simp only [hκ, hlam, zero_mul, sub_zero, add_zero, neg_zero] at ha0 ha1 ha2 hb0 hb1 hb2'
        have hBLpt : ∀ t : F, pt ℓ t ∈ BLs θ α β := by
          intro t
          rw [mem_BLs]
          constructor <;> rw [gv_pt] <;> simp [ha0, ha1, ha2, hb0, hb1, hb2']
        by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
        · refine Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ ?_))
          refine Finset.mem_image.mpr ⟨pt ℓ (x 0), hBLpt (x 0), ?_⟩
          obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
          have hb1'' : b1 = 0 := hconst.1
          have hb2'' : b2 = 0 := hconst.2
          simp only [pt, hb1'', hb2'', zero_mul, add_zero]
        · exfalso
          have hsub : ({pt ℓ (x 0), pt ℓ (x 1), pt ℓ (x 2)} :
              Finset (F × F)) ⊆ BLs θ α β := by
            intro P hP
            simp only [Finset.mem_insert, Finset.mem_singleton] at hP
            rcases hP with rfl | rfl | rfl
            · exact hBLpt _
            · exact hBLpt _
            · exact hBLpt _
          have d1 : pt ℓ (x 0) ≠ pt ℓ (x 1) :=
            pt_inj_of_nonconst (hx.ne (by decide)) hconst
          have d2 : pt ℓ (x 0) ≠ pt ℓ (x 2) :=
            pt_inj_of_nonconst (hx.ne (by decide)) hconst
          have d3 : pt ℓ (x 1) ≠ pt ℓ (x 2) :=
            pt_inj_of_nonconst (hx.ne (by decide)) hconst
          have hcard : #({pt ℓ (x 0), pt ℓ (x 1), pt ℓ (x 2)} :
              Finset (F × F)) = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [d1, d2]),
              Finset.card_insert_of_notMem (by simp [d3]), Finset.card_singleton]
          have := Finset.card_le_card hsub
          omega
      · -- Type II: axis direction.
        have haxis : ℓ.1.2 = 0 ∨ ℓ.2.2 = 0 := by
          by_contra haxis
          push Not at haxis
          rw [hκ] at ha2 hb2'
          simp only [zero_mul, neg_zero] at ha2 hb2'
          have hrrα : rr θ.1 θ.2 α = 0 := by
            have h := ha2
            unfold gvCoeff at h
            have hmul : rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp hmul).resolve_right
              (mul_ne_zero haxis.1 haxis.2)
          have hrrβ : rr θ.1 θ.2 β = 0 := by
            have h := hb2'
            unfold gvCoeff at h
            have hmul : rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) = 0 := by
              linear_combination h
            exact (mul_eq_zero.mp hmul).resolve_right
              (mul_ne_zero haxis.1 haxis.2)
          exact hR0 ⟨hrrα, hrrβ⟩
        rcases haxis with hv1 | hv2
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hℓ, hκ, hlam, hv1⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hℓ, hκ, hlam, hv2⟩))
  have hIcard : #Iset ≤ #(constLines (BLs θ α β)) +
      #(typeISet x α β θ m n r s κf) + #(typeHSet x α β θ m n r s κf lamf) +
      #(typeVSet x α β θ m n r s κf lamf) := by
    refine (Finset.card_le_card hcover).trans ?_
    have h1 := Finset.card_union_le (constLines (BLs θ α β) ∪
      typeISet x α β θ m n r s κf ∪ typeHSet x α β θ m n r s κf lamf)
      (typeVSet x α β θ m n r s κf lamf)
    have h2 := Finset.card_union_le (constLines (BLs θ α β) ∪
      typeISet x α β θ m n r s κf) (typeHSet x α β θ m n r s κf lamf)
    have h3 := Finset.card_union_le (constLines (BLs θ α β))
      (typeISet x α β θ m n r s κf)
    omega
  rw [card_constLines] at hIcard
  obtain ⟨hTI_small, hTI_large⟩ :=
    card_typeI_le hx hInd hR0 hmn hmr hms hnr hns hrs κf lamf hids'
  obtain ⟨hTH, hTH_small, hTH_empty, hTH_imp⟩ :=
    card_typeH_le hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs κf lamf hids'
  obtain ⟨hTV, hTV_small, hTV_empty, hTV_imp⟩ :=
    card_typeV_le hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs κf lamf hids'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hR
    rw [hTI_small hR] at hIcard
    have h1 := hTH_small hR
    have h2 := hTV_small hR
    omega
  · intro hR hA hB
    have hTI := hTI_large hR
    rw [if_pos ⟨hA, hB⟩] at hTI
    rw [hTH_empty hR hA, hTV_empty hR hB] at hIcard
    have hmul : #(BLs θ α β) * (Fintype.card F - 2) + #(BLs θ α β) =
        #(BLs θ α β) * (Fintype.card F - 1) := by
      calc #(BLs θ α β) * (Fintype.card F - 2) + #(BLs θ α β)
          = #(BLs θ α β) * ((Fintype.card F - 2) + 1) := by ring
        _ = #(BLs θ α β) * (Fintype.card F - 1) := by congr 1; omega
    omega
  · intro hR hone
    have hTI := hTI_large hR
    rcases hone with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [if_neg (fun h => h.1 hA), if_neg (fun h => hB h.2)] at hTI
      rw [hTV_empty hR hB] at hIcard
      constructor
      · omega
      · intro hb
        have hTH' := hTH_imp hR hA hB hb
        omega
    · rw [if_neg (fun h => h.2 hB), if_neg (fun h => hA h.1)] at hTI
      rw [hTH_empty hR hA] at hIcard
      constructor
      · omega
      · intro hb
        have hTV' := hTV_imp hR hB hA hb
        omega
  · intro hR hA hB
    have hb0 : #(BLs θ α β) = 0 := by
      rw [BLs_eq_empty_of_pE hInd hR hA hB]
      simp
    have hTI := hTI_large hR
    rw [if_neg (fun h => h.1 hA), if_pos ⟨hA, hB⟩] at hTI
    omega

end S4

end FoldD1
