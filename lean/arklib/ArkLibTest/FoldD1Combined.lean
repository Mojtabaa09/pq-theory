import ArkLib.Data.CodingTheory.ReedSolomon.MutualCorrelatedAgreement.AffineCombiner.Folding
import Mathlib.Tactic
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-! Candidate 1 certain parts. Conic infrastructure adapted from credited #4105
(FoldCol, CC0-1.0 OR MIT OR Apache-2.0); dependency to be cited. §4 interface isolated. -/
open Polynomial Finset
namespace FoldD1
set_option hygiene false in
local notation "qF" => Fintype.card F
variable {F : Type*} [Field F]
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
def pt (ℓ : (F × F) × (F × F)) (x : F) : F × F := (ℓ.1.1 + ℓ.1.2 * x, ℓ.2.1 + ℓ.2.2 * x)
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
def A0 : Finset ((F × F) × (F × F)) := univ.filter fun ℓ => pt ℓ x1 ∈ Za ∧ pt ℓ x2 ∈ Zb
def A1 : Finset ((F × F) × (F × F)) := univ.filter fun ℓ => pt ℓ x0 ∈ Za ∧ pt ℓ x2 ∈ Zc
def A2 : Finset ((F × F) × (F × F)) := univ.filter fun ℓ => pt ℓ x0 ∈ Zb ∧ pt ℓ x1 ∈ Zc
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
def rr (t1 t2 : F) (E : Fin 4 → F) : F := E 0 + t1 * E 1 + t2 * E 2 + t1 * t2 * E 3
def dt (E : Fin 4 → F) : F := E 0 * E 3 - E 1 * E 2
def Zs (t1 t2 : F) (E : Fin 4 → F) : Finset (F × F) :=
 Q (E 3) (E 2 + t1 * E 3) (E 1 + t2 * E 3) (rr t1 t2 E)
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
theorem Zs_smul {s : F} (hs : s ≠ 0) : Zs t1 t2 (s • E) = Zs t1 t2 E := Zs_congr fun p p' => by
   rw [show gv t1 t2 (s • E) p p' = s * gv t1 t2 E p p' by unfold gv; simp; ring]
   exact mul_eq_zero_iff_left hs
theorem Zs_zero : Zs t1 t2 (0 : Fin 4 → F) = univ := by
 ext P; simp [mem_Zs, gv]
theorem gv_sub (A B : Fin 4 → F) (p p' : F) :
   gv t1 t2 (A - B) p p' = gv t1 t2 A p p' - gv t1 t2 B p p' := by
 unfold gv; simp only [Pi.sub_apply]; ring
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
theorem edge_type (t1 t2 : F) (E : Fin 4 → F) :
   (rr t1 t2 E ≠ 0 ∧ dt E ≠ 0) ∨ Fintype.card F ≤ #(Zs t1 t2 E) ∨ Emp t1 t2 E := by
 by_cases hr : rr t1 t2 E = 0
 · by_cases hmn : E 2 + t1 * E 3 ≠ 0 ∨ E 1 + t2 * E 3 ≠ 0
   · exact Or.inr (Or.inl (Zs_line hr hmn).ge)
   · push Not at hmn; exact Or.inr (Or.inr ⟨hmn.1, hmn.2, hr⟩)
 · by_cases hd : dt E = 0
   · have := Zs_pair hr hd
     have : 1 ≤ qF := Fintype.card_pos
     exact Or.inr (Or.inl (by omega))
   · exact Or.inl ⟨hr, hd⟩
theorem Zs_rank2 (hd : dt E ≠ 0) (t1 t2 : F) : Fintype.card F - 1 ≤ #(Zs t1 t2 E) := by
 rcases edge_type t1 t2 E with h | h | h
 · exact (Zs_hyp h.1 h.2).ge
 · omega
 · exact absurd (emp_dt h) hd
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
theorem Zs_BL (hd : dt E ≠ 0) (hind : ∀ s : F, E' ≠ s • E) (t1 t2 : F) :
   #(Zs t1 t2 E ∩ Zs t1 t2 E') ≤ 2 :=
 BL (by rwa [dt_eq]) fun ⟨s, h3, h2, h1, h0⟩ => hind s (forms_eq h3 h2 h1 h0)
end Edge
section ThetaCount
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
theorem sum_helper (f : F × F → ℕ) (S : Finset (F × F)) (s B L : ℤ) (hS : (#S : ℤ) ≤ s)
   (hLB : L ≤ B) (h1 : ∀ θ ∉ S, B ≤ f θ) (h2 : ∀ θ ∈ S, L ≤ f θ) :
   ((Fintype.card F : ℤ) ^ 2 - s) * B + s * L ≤ ∑ θ, (f θ : ℤ) := by
 rw [← sum_add_sum_compl S]
 have e1 : (#S : ℤ) * L ≤ ∑ θ ∈ S, (f θ : ℤ) := by
   rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h2
 have e2 : (#Sᶜ : ℤ) * B ≤ ∑ θ ∈ Sᶜ, (f θ : ℤ) := by
   rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun θ h => h1 θ (mem_compl.mp h)
 have e3 : (#Sᶜ : ℤ) = (qF : ℤ) ^ 2 - #S := by
   have := card_le_univ S
   rw [card_compl, Nat.cast_sub this, Fintype.card_prod]; push_cast; ring
 rw [e3] at e2
 nlinarith
end ThetaCount
section Bridge
def chEquiv : (Fin 2 → F × F × F) ≃ (F × F) × ((F × F) × (F × F)) where
 toFun c := (((c 0).1, (c 1).1), (((c 0).2.1, (c 0).2.2), ((c 1).2.1, (c 1).2.2)))
 invFun p := ![(p.1.1, p.2.1.1, p.2.1.2), (p.1.2, p.2.2.1, p.2.2.2)]
 left_inv c := by funext i; fin_cases i <;> rfl
 right_inv p := rfl
theorem card_sigma_filter {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (T : A → Finset B) :
   #(univ.filter fun p : A × B => p.2 ∈ T p.1) = ∑ a, #(T a) := by
 rw [card_filter, Fintype.sum_prod_type]
 simp
theorem card_challenges : Fintype.card (Fin 2 → F × F × F) = Fintype.card F ^ 6 := by
 simp [Fintype.card_prod]; ring
theorem foldWords_eq {ι : Type*} (domain : ι ↪ F) (c : Fin 2 → F × F × F)
   (f : Fin (2 ^ 2) → ι → F) (i : ι) :
   ReedSolomon.foldWords domain 2 c f i =
     gv (chEquiv c).1.1 (chEquiv c).1.2 (fun k => f k i) (pt (chEquiv c).2 (domain i)).1
       (pt (chEquiv c).2 (domain i)).2 :=
 foldWords_two domain c f i
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def rowT (f : Fin (2 ^ 2) → ι → F) (i : ι) : Fin 4 → F := fun k => f k i
section PartIII
def B0 : Fin 4 → F := ![0, 1, 1, 0]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def famB (domain : ι ↪ F) (d : ℕ) : Fin (2 ^ 2) → ι → F := fun k i => B0 k * domain i ^ (d + 1)
theorem gv_B0 (t1 t2 p p' : F) : gv t1 t2 B0 p p' = p + p' + (t1 + t2) * p * p' := by
 simp [gv, B0]; ring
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
 have hR : W 1 - X ^ (d + 1) = 0 := eq_zero_of_degree_lt_of_eval_finset_eq_zero (T.map domain) (by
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
 have hZ : #Z = qF - 1 := Zs_hyp (by simpa [rr, B0] using hr) (by simp [dt, B0])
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
 have hq1 : 1 ≤ qF := Fintype.card_pos
 have hnot := card_not_excB domain d hn
 have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin 2 → F × F × F)))
   fun c => ReedSolomon.IsFoldingExceptional domain d (d + 1) 2 c (famB domain d)
 rw [card_univ, card_challenges] at htot
 refine le_trans (ENNReal.ofReal_le_ofReal ?_)
   (ReedSolomon.le_foldingMcaError domain 2 d (d + 1) (famB domain d))
 have hq0 : (0 : ℝ) < (qF : ℝ) ^ 6 := by positivity
 rw [show 3 * 2 = 6 from rfl, le_div_iff₀ hq0, sub_mul, div_mul_cancel₀ _ hq0.ne', one_mul]
 rw [hn] at hnot
 have e1 : qF ≤ qF * qF := Nat.le_mul_self _
 have e2 : qF - 1 ≤ (qF - 1) * (qF - 1) := Nat.le_mul_self _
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
 have hform : ReedSolomon.foldPolynomials 2 c W = ReedSolomon.foldRoundPolynomials (c 1)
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
theorem foldPolynomials_neg (c : Fin 2 → F × F × F) (Q : Fin (2 ^ 2) → F[X]) :
   ReedSolomon.foldPolynomials 2 c (-Q) = -ReedSolomon.foldPolynomials 2 c Q := by
 have h1 : (-Q) = fun k => C (-1) * Q k := by
   funext k; simp
 rw [h1, foldPolynomials_smul]
 simp
theorem exc_add_codeword (domain : ι ↪ F) (c : Fin 2 → F × F × F)
   (f : Fin (2 ^ 2) → ι → F) (Q : Fin (2 ^ 2) → F[X]) (hQ : ∀ k, (Q k).degree ≤ 1) :
   ReedSolomon.IsFoldingExceptional domain 1 2 2 c (fun k i => f k i + (Q k).eval (domain i)) ↔
     ReedSolomon.IsFoldingExceptional domain 1 2 2 c f := by
 suffices H : ∀ (f : Fin (2 ^ 2) → ι → F) (Q : Fin (2 ^ 2) → F[X]), (∀ k, (Q k).degree ≤ 1) →
     ReedSolomon.IsFoldingExceptional domain 1 2 2 c f →
     ReedSolomon.IsFoldingExceptional domain 1 2 2 c (fun k i => f k i + (Q k).eval (domain i)) by
   refine ⟨fun h => ?_, H f Q hQ⟩
   simpa using H _ (-Q) (fun k => by simpa using hQ k) h
 rintro f Q hQ ⟨P, hP, S, hS, hA, hno⟩
 have hfoldQ : (ReedSolomon.foldPolynomials 2 c Q).degree ≤ 3 := degree_le_of_natDegree_le
   (natDegree_foldPolynomials_le c Q fun k => natDegree_le_of_degree_le (by exact_mod_cast hQ k))
 refine ⟨P + ReedSolomon.foldPolynomials 2 c Q,
   (degree_add_le _ _).trans (max_le hP (by exact_mod_cast hfoldQ)), S, fun i hi => ?_, hA, ?_⟩
 · rw [eval_add, hS i hi, foldWords_two, foldWords_two, eval_foldPolynomials_two]; unfold gv; ring
 rintro ⟨W, hW, hfold, hloss⟩
 refine hno ⟨W - Q, fun k => (degree_sub_le _ _).trans (max_le (hW k) (hQ k)), ?_, ?_⟩
 · rw [sub_eq_add_neg W Q, foldPolynomials_add, foldPolynomials_neg, hfold]; ring
 refine le_trans (card_le_card fun i hi => ?_) hloss
 obtain ⟨hiS, k, hk⟩ := mem_filter.mp hi
 refine mem_filter.mpr ⟨hiS, k, fun h => hk ?_⟩
 simp only [Pi.sub_apply, eval_sub] at h ⊢; linear_combination h
theorem exc_smul (domain : ι ↪ F) (c : Fin 2 → F × F × F)
   (f : Fin (2 ^ 2) → ι → F) {s : F} (hs : s ≠ 0) :
   ReedSolomon.IsFoldingExceptional domain 1 2 2 c (fun k i => s * f k i) ↔
     ReedSolomon.IsFoldingExceptional domain 1 2 2 c f := by
 suffices H : ∀ (f : Fin (2 ^ 2) → ι → F) (s : F), s ≠ 0 →
     ReedSolomon.IsFoldingExceptional domain 1 2 2 c f →
     ReedSolomon.IsFoldingExceptional domain 1 2 2 c (fun k i => s * f k i) by
   refine ⟨fun h => ?_, H f s hs⟩
   simpa [← mul_assoc, inv_mul_cancel₀ hs] using H _ s⁻¹ (inv_ne_zero hs) h
 rintro f s hs ⟨P, hP, S, hS, hA, hno⟩
 refine ⟨C s * P, (degree_mul_le _ _).trans ?_, S, fun i hi => ?_, hA, ?_⟩
 · calc (C s).degree + P.degree ≤ 0 + 3 := add_le_add degree_C_le (by exact_mod_cast hP)
     _ = 3 := by simp
 · rw [eval_mul, eval_C, hS i hi, foldWords_two, foldWords_two]; unfold gv; ring
 rintro ⟨W, hW, hfold, hloss⟩
 refine hno ⟨fun k => C s⁻¹ * W k, fun k => (degree_mul_le _ _).trans ?_, ?_, ?_⟩
 · calc (C s⁻¹).degree + (W k).degree ≤ 0 + 1 := add_le_add degree_C_le (hW k)
     _ = 1 := by simp
 · rw [foldPolynomials_smul, hfold, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
 refine le_trans (card_le_card fun i hi => ?_) hloss
 obtain ⟨hiS, k, hk⟩ := mem_filter.mp hi
 refine mem_filter.mpr ⟨hiS, k, fun h => hk ?_⟩
 simp only [eval_mul, eval_C] at h ⊢
 rw [h, ← mul_assoc, inv_mul_cancel₀ hs, one_mul]
end Invariance
section Normalise
theorem fin4_eq_or_of_ne {t i j m n : Fin 4} (hti : t ≠ i) (htj : t ≠ j)
   (hij : i ≠ j) (him : i ≠ m) (hin : i ≠ n) (hjm : j ≠ m) (hjn : j ≠ n)
   (hmn : m ≠ n) : t = m ∨ t = n := by
 revert t i j m n; decide
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F]
theorem exists_alpha_beta (domain : ι ↪ F) (e : Fin 4 ≃ ι) (f : Fin (2 ^ 2) → ι → F) :
   ∃ u v α β : Fin 4 → F, ∀ (k : Fin 4) (j : Fin 4),
     f k (e j) = u k + v k * domain (e j) + α k * domain (e j) ^ 2 + β k * domain (e j) ^ 3 := by
 classical
 have hcard : Fintype.card ι = 4 := by
   rw [← Fintype.card_fin 4]; exact Fintype.card_congr e.symm
 set P : Fin 4 → F[X] := fun k => Lagrange.interpolate univ domain (fun i => f k i)
 have hPdeg : ∀ k, (P k).degree < 4 := fun k => by
   have h := Lagrange.degree_interpolate_lt (s := univ) (v := domain)
     (r := fun i => f k i) (fun a _ b _ h => domain.injective h)
   rwa [card_univ, hcard] at h
 have hPeval : ∀ (k : Fin 4) (j : Fin 4), (P k).eval (domain (e j)) = f k (e j) :=
   fun k j => Lagrange.eval_interpolate_at_node (s := univ) (v := domain)
     (r := fun i => f k i) (fun a _ b _ h => domain.injective h) (mem_univ (e j))
 refine ⟨fun k => (P k).coeff 0, fun k => (P k).coeff 1, fun k => (P k).coeff 2,
   fun k => (P k).coeff 3, fun k j => ?_⟩
 have hnat : (P k).natDegree ≤ 3 := by
   by_cases hP0 : P k = 0
   · simp [hP0]
   · have hlt : (P k).natDegree < 4 := (natDegree_lt_iff_degree_lt hP0).mpr (hPdeg k); omega
 have hev := hPeval k j
 rw [← hev, Polynomial.eval_eq_sum_range' (by omega : (P k).natDegree < 4)]
 simp [sum_range_succ]
def pairGood (x : Fin 4 → F) (α β : Fin 4 → F) (θ : F × F)
   (ℓ : (F × F) × (F × F)) (i j m n : Fin 4) : Prop :=
 pt ℓ (x m) ∈ Zs θ.1 θ.2 (α + (x m + x i + x j) • β) ∧
   pt ℓ (x n) ∈ Zs θ.1 θ.2 (α + (x n + x i + x j) • β)
attribute [local instance] Classical.propDecidable
noncomputable def goodUnion (x : Fin 4 → F) (α β : Fin 4 → F) (θ : F × F) :
   Finset ((F × F) × (F × F)) :=
 Finset.univ.filter fun ℓ => ∃ i j m n : Fin 4,
   i ≠ j ∧ i ≠ m ∧ i ≠ n ∧ j ≠ m ∧ j ≠ n ∧ m ≠ n ∧ pairGood x α β θ ℓ i j m n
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
 have herr : ∀ (k : Fin 4) (t : Fin 4), f k (e t) - (W k).eval (x t) =
       (x t - x i) * (x t - x j) * (α k + (x t + x i + x j) * β k) := by
   intro k t
   rw [hWeval, hf k t, hf k i, hf k j]
   field_simp [sub_ne_zero.mpr (hxne j i (Ne.symm hij))]
   ring
 rintro ⟨P, hP, S, hS, hA, hno⟩
 have hcard : Fintype.card ι = 4 := by
   rw [← Fintype.card_fin 4]; exact Fintype.card_congr e.symm
 have hSu : S = univ := eq_univ_of_card S (by
   have h1 := card_le_univ S; omega)
 subst hSu
 refine hno ⟨W, hWdeg, ?_, ?_⟩
 · refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq (univ.map domain) ?_ ?_
   · rw [card_map, card_univ, hcard]
     refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
     · exact lt_of_le_of_lt (degree_le_of_natDegree_le (natDegree_foldPolynomials_le c W
           (fun k => natDegree_le_of_degree_le (by exact_mod_cast hWdeg k))))
         (by exact_mod_cast (by norm_num : 3 < 4))
     · exact lt_of_le_of_lt hP (by exact_mod_cast (by norm_num : 1 + 2 < 4))
   · intro y hy
     obtain ⟨i', -, rfl⟩ := mem_map.mp hy
     obtain ⟨t, rfl⟩ := e.surjective i'
     rw [hS (e t) (mem_univ _), foldWords_eq, eval_foldPolynomials_two]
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
         have ht' : t = m ∨ t = n := fin4_eq_or_of_ne ht.1 ht.2 hij him hin hjm hjn hmn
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
 · refine (card_le_card (t := {e m, e n}) fun i' hi' => ?_).trans ?_
   · obtain ⟨-, k, hk⟩ := mem_filter.mp hi'
     obtain ⟨t, rfl⟩ := e.surjective i'
     by_cases ht : t = i ∨ t = j
     · exact absurd (hWij k t ht) hk
     · push Not at ht
       have ht' : t = m ∨ t = n := fin4_eq_or_of_ne ht.1 ht.2 hij him hin hjm hjn hmn
       rcases ht' with rfl | rfl <;> simp
   · rw [card_pair (fun h => hmn (e.injective h))]
end Normalise
section Sandwich
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq F] [Fintype F]
def Gq (q : ℕ) : ℕ := q ^ 3 + q * (q - 1) ^ 2 + 6 * q * (q - 1) ^ 2 * (q - 2)
attribute [local instance] Classical.propDecidable in
theorem card_exc_add_good_le (domain : ι ↪ F) (e : Fin 4 ≃ ι)
   (f : Fin (2 ^ 2) → ι → F) {u v α β : Fin 4 → F}
   (hf : ∀ (k : Fin 4) (j : Fin 4), f k (e j) =
     u k + v k * domain (e j) + α k * domain (e j) ^ 2 + β k * domain (e j) ^ 3) :
   #{c : Fin 2 → F × F × F | ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} +
     ∑ θ : F × F, #(goodUnion (fun t => domain (e t)) α β θ) ≤ Fintype.card F ^ 6 := by
 classical
 set T : F × F → Finset ((F × F) × (F × F)) := fun θ => goodUnion (fun t => domain (e t)) α β θ
 have hgood : #(univ.filter fun c : Fin 2 → F × F × F =>
       (chEquiv c).2 ∈ T (chEquiv c).1) = ∑ θ, #(T θ) := by
   rw [← card_sigma_filter]
   exact card_equiv chEquiv fun c => by simp
 have hdisj : #{c : Fin 2 → F × F × F | ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} +
     #(univ.filter fun c : Fin 2 → F × F × F =>
       (chEquiv c).2 ∈ T (chEquiv c).1) ≤ qF ^ 6 := by
   rw [← card_union_of_disjoint (disjoint_filter.mpr fun c _ h h' => ?_), ← card_challenges]
   · exact card_le_univ _
   · have h'2 : (chEquiv c).2 ∈ goodUnion (fun t => domain (e t)) α β (chEquiv c).1 := h'
     simp only [goodUnion, mem_filter, mem_univ, true_and] at h'2
     obtain ⟨i, j, m, n, hij, him, hin, hjm, hjn, hmn, hpair⟩ := h'2
     exact not_exc_of_pairGood domain e f hf c hij him hin hjm hjn hmn hpair h
 rwa [hgood] at hdisj
theorem upper_of_good_count (domain : ι ↪ F) (hn : Fintype.card ι = 4) (hq : 4 ≤ Fintype.card F)
   (hgood : ∀ (e : Fin 4 ≃ ι) (f : Fin (2 ^ 2) → ι → F) (u v α β : Fin 4 → F),
     (∀ (k : Fin 4) (j : Fin 4), f k (e j) =
       u k + v k * domain (e j) + α k * domain (e j) ^ 2 + β k * domain (e j) ^ 3) →
     Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion (fun t => domain (e t)) α β θ)) :
   ReedSolomon.foldingMcaError domain 2 1 2 ≤ ENNReal.ofReal (((Fintype.card F : ℝ) ^ 6 -
       ((Fintype.card F : ℝ) ^ 3 + (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 +
         6 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 *
           ((Fintype.card F : ℝ) - 2))) / (Fintype.card F : ℝ) ^ 6) := by
 classical
 unfold ReedSolomon.foldingMcaError
 refine iSup_le fun f => ENNReal.ofReal_le_ofReal ?_
 obtain ⟨u, v, α, β, hf⟩ := exists_alpha_beta domain (Fintype.equivFinOfCardEq hn).symm f
 have hcount := card_exc_add_good_le domain (Fintype.equivFinOfCardEq hn).symm f hf
 have hg := hgood _ f u v α β hf
 have hq0 : (0 : ℝ) < (qF : ℝ) ^ 6 := by positivity
 rw [show 3 * 2 = 6 from rfl, div_le_div_iff_of_pos_right hq0]
 have h1 : (#{c : Fin 2 → F × F × F | ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} : ℝ) ≤
     (qF : ℝ) ^ 6 - Gq (qF) := by
   have h2 : (#{c : Fin 2 → F × F × F | ReedSolomon.IsFoldingExceptional domain 1 2 2 c f} : ℝ) +
       Gq (qF) ≤ (qF : ℝ) ^ 6 := by
     exact_mod_cast le_trans (Nat.add_le_add_left hg _) hcount
   linarith
 refine h1.trans_eq ?_
 unfold Gq
 push_cast [Nat.cast_sub (by omega : 1 ≤ qF),
   Nat.cast_sub (by omega : 2 ≤ qF)]
 ring
end Sandwich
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
     ReedSolomon.foldingMcaError domain 2 1 2 = ENNReal.ofReal (((Fintype.card F : ℝ) ^ 6 -
         ((Fintype.card F : ℝ) ^ 3 + (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 +
           6 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 *
             ((Fintype.card F : ℝ) - 2))) / (Fintype.card F : ℝ) ^ 6) := by
 intro F _ _ _ ι _ domain hn hq
 classical
 refine le_antisymm (upper_of_good_count domain hn hq fun e f u v α β _ => ?_) ?_
 · by_cases hdep' : (∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨ (α = 0 ∧ β = 0)
   · exact hdep F _ (fun a b h => by
       have := domain.injective h; exact e.injective this) hq α β hdep'
   · exact h4 F _ (fun a b h => by
       have := domain.injective h; exact e.injective this) hq α β hdep'
 · have h := lower domain 1 (by rw [hn])
   refine le_trans (le_of_eq ?_) h
   congr 1
   have hq0 : (qF : ℝ) ≠ 0 := by
     exact_mod_cast (by omega : qF ≠ 0)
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
def PairEv (Z : Finset (F × F)) (a b : F) : Finset ((F × F) × (F × F)) :=
 univ.filter fun ℓ => pt ℓ a ∈ Z ∧ pt ℓ b ∈ Z
def constLines (Z : Finset (F × F)) : Finset ((F × F) × (F × F)) :=
 Z.image fun P => ((P.1, 0), (P.2, 0))
def TripleEv (Z : Finset (F × F)) (a b c : F) : Finset ((F × F) × (F × F)) :=
 univ.filter fun ℓ => pt ℓ a ∈ Z ∧ pt ℓ b ∈ Z ∧ pt ℓ c ∈ Z
def pairs4 : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2
def Good (x : Fin 4 → F) (E : Fin 4 → F) (θ : F × F) : Finset ((F × F) × (F × F)) :=
 univ.filter fun ℓ =>
   2 ≤ #(univ.filter fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E)
theorem card_pairs4 : #pairs4 = 6 := by decide
theorem card_pairEv {Z : Finset (F × F)} {a b : F} (h : a ≠ b) : #(PairEv Z a b) = #Z * #Z :=
 card_line_prod h Z Z
theorem card_constLines {Z : Finset (F × F)} : #(constLines Z) = #Z := by
 refine card_image_of_injective _ fun P Q h => ?_
 have h1 := congrArg (fun ℓ : (F × F) × (F × F) => ℓ.1.1) h
 have h2 := congrArg (fun ℓ : (F × F) × (F × F) => ℓ.2.1) h
 change P.1 = Q.1 at h1
 change P.2 = Q.2 at h2
 exact Prod.ext h1 h2
theorem constLines_subset_pairEv {Z : Finset (F × F)} {a b : F} : constLines Z ⊆ PairEv Z a b := by
 intro ℓ hℓ
 obtain ⟨P, hP, rfl⟩ := mem_image.mp hℓ
 refine mem_filter.mpr ⟨mem_univ _, ?_⟩
 simp only [pt, zero_mul, add_zero]
 exact ⟨hP, hP⟩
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
theorem good_eq_biUnion (hx : Function.Injective x) : Good x E θ = pairs4.biUnion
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
 have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i \ C) (A j \ C) := by
   intro i hi j hj hij
   rw [disjoint_left]
   intro ℓ hℓi hℓj
   have hℓ : ℓ ∈ A i ∩ A j := mem_inter.mpr ⟨(mem_sdiff.mp hℓi).1, (mem_sdiff.mp hℓj).1⟩
   rw [hinter i hi j hj hij] at hℓ
   exact (mem_sdiff.mp hℓi).2 hℓ
 rw [hEq, card_union_of_disjoint hdisj, card_biUnion hpair]
 congr 1
 exact sum_congr rfl fun i hi => card_sdiff_of_subset (hC i hi)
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
theorem const_of_three_hits (hx : Function.Injective x)
   (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E ≠ 0) {ℓ : (F × F) × (F × F)}
   (h : 3 ≤ #(univ.filter fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E)) :
   ℓ ∈ constLines (Zs θ.1 θ.2 E) := by
 obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp (by omega : 2 < #(univ.filter
     fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E))
 simp only [mem_filter, mem_univ, true_and] at ha hb hc
 obtain ⟨h1, -⟩ := rigid_Zs hr hd (hx.ne hab) (hx.ne hac) (hx.ne hbc) ℓ ha hb hc
 refine mem_image.mpr ⟨pt ℓ (x a), ha, ?_⟩
 exact (eq_const_of_pt_eq (hx.ne hab) h1).symm
theorem inter_pairEv_eq_const (hx : Function.Injective x)
   (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E ≠ 0) {p q : Fin 4 × Fin 4}
   (hp : p ∈ pairs4) (hq : q ∈ pairs4) (hpq : p ≠ q) :
   PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2) ∩ PairEv (Zs θ.1 θ.2 E) (x q.1) (x q.2)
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
   have hthird : q.1 ∉ ({p.1, p.2} : Finset (Fin 4)) ∨ q.2 ∉ ({p.1, p.2} : Finset (Fin 4)) := by
     by_contra h
     push_neg at h
     simp only [mem_insert, mem_singleton] at h
     rcases h.1 with h1 | h1 <;> rcases h.2 with h2 | h2
     · omega
     · exact hpq (Prod.ext h1.symm h2.symm)
     · omega
     · omega
   obtain ⟨r, hr_hit, hr1, hr2⟩ : ∃ r : Fin 4, pt ℓ (x r) ∈ Zs θ.1 θ.2 E ∧ r ≠ p.1 ∧ r ≠ p.2 := by
     rcases hthird with h | h <;> simp only [mem_insert, mem_singleton, not_or] at h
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
   exact mem_inter.mpr ⟨constLines_subset_pairEv hℓ, constLines_subset_pairEv hℓ⟩
theorem good_card_hyp (hx : Function.Injective x) (hq : 4 ≤ Fintype.card F)
   (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E ≠ 0) :
   #(Good x E θ) = 6 * (Fintype.card F - 1) ^ 2 - 5 * (Fintype.card F - 1) := by
 have hZ : #(Zs θ.1 θ.2 E) = qF - 1 := Zs_hyp hr hd
 rw [good_eq_biUnion hx, card_biUnion_common (s := pairs4)
     (A := fun p => PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2))
     (C := constLines (Zs θ.1 θ.2 E))
     ⟨(0, 1), mem_filter.mpr ⟨mem_univ _, by decide⟩⟩
     (fun p _ => constLines_subset_pairEv)
     (fun p hp q hq hpq => inter_pairEv_eq_const hx hr hd hp hq hpq)]
 have hsum : (∑ p ∈ pairs4, (#(PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2)) -
         #(constLines (Zs θ.1 θ.2 E))))
     = 6 * ((qF - 1) * (qF - 1) - (qF - 1)) := by
   calc (∑ p ∈ pairs4, (#(PairEv (Zs θ.1 θ.2 E) (x p.1) (x p.2)) - #(constLines (Zs θ.1 θ.2 E))))
       = ∑ _p ∈ pairs4, ((qF - 1) * (qF - 1) - (qF - 1)) := by
         refine sum_congr rfl fun p hp => ?_
         have hp_lt : p.1 < p.2 := by
           simpa only [pairs4, mem_filter, mem_univ, true_and] using hp
         rw [card_pairEv (hx.ne (ne_of_lt hp_lt)), hZ, card_constLines, hZ]
     _ = 6 * ((qF - 1) * (qF - 1) - (qF - 1)) := by
         rw [sum_const, card_pairs4, smul_eq_mul]
 rw [hsum, card_constLines, hZ, pow_two]
 have hle : qF - 1 ≤ (qF - 1) * (qF - 1) := Nat.le_mul_self _
 omega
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
theorem good_eq_pairEv_of_rr_zero (hx : Function.Injective x) (hr : rr θ.1 θ.2 E = 0) :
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
theorem good_card_rr_zero_of_nonemp (hx : Function.Injective x)
   (hr : rr θ.1 θ.2 E = 0) (hEmp : ¬ Emp θ.1 θ.2 E) :
   #(Good x E θ) = Fintype.card F * Fintype.card F := by
 have hmn : E 2 + θ.1 * E 3 ≠ 0 ∨ E 1 + θ.2 * E 3 ≠ 0 := by
   by_contra h
   push_neg at h
   exact hEmp ⟨h.1, h.2, hr⟩
 rw [good_eq_pairEv_of_rr_zero hx hr,
   card_pairEv (hx.ne (by decide : (0 : Fin 4) ≠ 1)), Zs_line hr hmn]
theorem good_card_emp (hE : E ≠ 0) (hEmp : Emp θ.1 θ.2 E) : #(Good x E θ) = 0 := by
 have hZ : Zs θ.1 θ.2 E = ∅ := by
   ext P
   simp only [notMem_empty, iff_false]
   intro hP
   rw [Zs, mem_Q, hEmp.1, hEmp.2.1, hEmp.2.2] at hP
   simp only [zero_mul, add_zero] at hP
   exact hE (emp_e3 hEmp hP)
 simp [Good, hZ]
theorem good_card_rr_zero_cases (hx : Function.Injective x) (hE : E ≠ 0) (hr : rr θ.1 θ.2 E = 0) :
   #(Good x E θ) = Fintype.card F * Fintype.card F ∨ #(Good x E θ) = 0 := by
 by_cases hEmp : Emp θ.1 θ.2 E
 · exact Or.inr (good_card_emp hE hEmp)
 · exact Or.inl (good_card_rr_zero_of_nonemp hx hr hEmp)
theorem Zs_eq_pair_union (hr : rr θ.1 θ.2 E ≠ 0) (hd : dt E = 0) :
   ∃ u v : F, Zs θ.1 θ.2 E = (univ ×ˢ {v}) ∪ ({u} ×ˢ univ) := by
 refine ⟨-(E 1 + θ.2 * E 3) / rr θ.1 θ.2 E, -(E 2 + θ.1 * E 3) / rr θ.1 θ.2 E, ?_⟩
 have hdt : E 3 * rr θ.1 θ.2 E - (E 2 + θ.1 * E 3) * (E 1 + θ.2 * E 3) = 0 := by
   have h := dt_eq θ.1 θ.2 E
   rwa [hd] at h
 ext ⟨p, p'⟩
 simp only [Zs, mem_Q, mem_union, mem_product, mem_univ, mem_singleton, true_and, and_true]
 have key : (rr θ.1 θ.2 E * p + (E 1 + θ.2 * E 3)) * (rr θ.1 θ.2 E * p' + (E 2 + θ.1 * E 3))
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
theorem card_tripleEv_le_of_pair_union {Z : Finset (F × F)} {u v a b c : F}
   (hZ : Z = (univ ×ˢ {v}) ∪ ({u} ×ˢ univ))
   (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
   #(TripleEv Z a b c) ≤ 2 * Fintype.card F * Fintype.card F := by
 have hsub : TripleEv Z a b c ⊆ univ.image (fun w : F × F => ((u, 0), w)) ∪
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
   by_cases hfst : ((pt ℓ a).1 = u ∧ (pt ℓ b).1 = u) ∨ ((pt ℓ a).1 = u ∧ (pt ℓ c).1 = u) ∨
       ((pt ℓ b).1 = u ∧ (pt ℓ c).1 = u)
   · rcases hfst with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
     · exact mem_union_left _ (mem_image_const_fst hab h1 h2)
     · exact mem_union_left _ (mem_image_const_fst hac h1 h2)
     · exact mem_union_left _ (mem_image_const_fst hbc h1 h2)
   · have hsnd : ((pt ℓ a).2 = v ∧ (pt ℓ b).2 = v) ∨ ((pt ℓ a).2 = v ∧ (pt ℓ c).2 = v) ∨
         ((pt ℓ b).2 = v ∧ (pt ℓ c).2 = v) := by tauto
     rcases hsnd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
     · exact mem_union_right _ (mem_image_const_snd hab h1 h2)
     · exact mem_union_right _ (mem_image_const_snd hac h1 h2)
     · exact mem_union_right _ (mem_image_const_snd hbc h1 h2)
 refine (card_le_card hsub).trans ?_
 calc #(univ.image (fun w : F × F => ((u, 0), w)) ∪ univ.image (fun w : F × F => (w, (v, 0))))
       ≤ #(univ.image (fun w : F × F => ((u, 0), w))) +
         #(univ.image (fun w : F × F => (w, (v, 0)))) :=
       card_union_le _ _
     _ ≤ qF * qF + qF * qF := add_le_add
         (card_image_le.trans (by rw [card_univ, Fintype.card_prod]))
         (card_image_le.trans (by rw [card_univ, Fintype.card_prod]))
     _ = 2 * qF * qF := by ring
theorem good_lb_of_dt_zero_rr_ne (hx : Function.Injective x)
   (hq : 4 ≤ Fintype.card F) (hd : dt E = 0) (hr : rr θ.1 θ.2 E ≠ 0) :
   8 * (Fintype.card F : ℤ) ^ 2 - 12 * Fintype.card F + 3 ≤ #(Good x E θ) := by
 set Z := Zs θ.1 θ.2 E with hZdef
 set A := PairEv Z (x 0) (x 1) with hA
 set B := PairEv Z (x 0) (x 2) with hB
 set C := PairEv Z (x 1) (x 2) with hC
 set T := TripleEv Z (x 0) (x 1) (x 2) with hT
 have hsub : A ∪ B ∪ C ⊆ Good x E θ := union_subset
     (union_subset (pairEv_subset_good hx (by decide : (0 : Fin 4) ≠ 1))
       (pairEv_subset_good hx (by decide : (0 : Fin 4) ≠ 2)))
     (pairEv_subset_good hx (by decide : (1 : Fin 4) ≠ 2))
 have hAB : A ∩ B = T := by
   ext ℓ
   simp only [hA, hB, hT, PairEv, TripleEv, mem_inter, mem_filter, mem_univ, true_and]
   tauto
 have hAC : A ∩ C = T := by
   ext ℓ
   simp only [hA, hC, hT, PairEv, TripleEv, mem_inter, mem_filter, mem_univ, true_and]
   tauto
 have hBC : B ∩ C = T := by
   ext ℓ
   simp only [hB, hC, hT, PairEv, TripleEv, mem_inter, mem_filter, mem_univ, true_and]
   tauto
 have hABC : A ∩ B ∩ C = T := by
   ext ℓ
   simp only [hA, hB, hC, hT, PairEv, TripleEv, mem_inter, mem_filter, mem_univ, true_and]
   tauto
 have hie := ie3 A B C
 rw [hABC, hAB, hAC, hBC] at hie
 have hcardA : #A = #Z * #Z := card_pairEv (hx.ne (by decide : (0 : Fin 4) ≠ 1))
 have hcardB : #B = #Z * #Z := card_pairEv (hx.ne (by decide : (0 : Fin 4) ≠ 2))
 have hcardC : #C = #Z * #Z := card_pairEv (hx.ne (by decide : (1 : Fin 4) ≠ 2))
 have hieN : #(A ∪ B ∪ C) + 2 * #T = 3 * (#Z * #Z) := by omega
 have hZlb : 2 * qF - 1 ≤ #Z := Zs_pair hr hd
 obtain ⟨u, v, hZeq⟩ := Zs_eq_pair_union hr hd
 have hTle : #T ≤ 2 * qF * qF :=
   card_tripleEv_le_of_pair_union hZeq (hx.ne (by decide : (0 : Fin 4) ≠ 1))
     (hx.ne (by decide : (0 : Fin 4) ≠ 2)) (hx.ne (by decide : (1 : Fin 4) ≠ 2))
 have hGood : #(A ∪ B ∪ C) ≤ #(Good x E θ) := card_le_card hsub
 have hq' : (4 : ℤ) ≤ qF := by exact_mod_cast hq
 have hZ' : 2 * (qF : ℤ) - 1 ≤ (#Z : ℤ) := by omega
 have hprod : (2 * (qF : ℤ) - 1) * (2 * qF - 1) ≤ (#Z : ℤ) * (#Z : ℤ) :=
   mul_le_mul hZ' hZ' (by linarith) (Nat.cast_nonneg _)
 have hieZ : (#(A ∪ B ∪ C) : ℤ) + 2 * (#T : ℤ) = 3 * ((#Z : ℤ) * (#Z : ℤ)) := by
   exact_mod_cast hieN
 have hTleZ : (#T : ℤ) ≤ 2 * (qF : ℤ) * qF := by
   exact_mod_cast hTle
 have hGoodZ : (#(A ∪ B ∪ C) : ℤ) ≤ (#(Good x E θ) : ℤ) := by
   exact_mod_cast hGood
 nlinarith [hieZ, hTleZ, hGoodZ, hprod, hq']
theorem card_rr_zero_exact (hd : dt E ≠ 0) : #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
     = if E 3 = 0 then Fintype.card F else Fintype.card F - 1 := by
 by_cases h3 : E 3 = 0
 · rw [if_pos h3]
   have h12 : E 1 ≠ 0 ∧ E 2 ≠ 0 := by
     have hprod : E 1 * E 2 ≠ 0 := by
       intro h
       apply hd
       simp [dt, h3, h]
     exact ⟨fun h => hprod (by rw [h, zero_mul]), fun h => hprod (by rw [h, mul_zero])⟩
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
   rw [hEq, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), card_univ]
 · rw [if_neg h3]
   have hEq : (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) = (univ.erase (-E 2 / E 3)).image
           (fun t : F => (t, -(E 0 + t * E 1) / (E 2 + t * E 3))) := by
     ext ⟨a, b⟩
     simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, and_true, Prod.mk.injEq]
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
theorem Gq_cast {q : ℕ} (hq : 4 ≤ q) :
   ((Gq q : ℕ) : ℤ) = 6 * (q : ℤ) ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q := by
 have h1 : (1 : ℕ) ≤ q := by omega
 have h2 : (2 : ℕ) ≤ q := by omega
 unfold Gq
 push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
 ring
theorem arith_R {q : ℤ} (hq : 4 ≤ q) : q ^ 2 ≤ 6 * (q - 1) ^ 2 - 5 * (q - 1) := by
 obtain ⟨t, rfl⟩ : ∃ t : ℤ, q = t + 4 := ⟨q - 4, by ring⟩
 have ht : 0 ≤ t := by linarith
 nlinarith [mul_nonneg ht ht]
theorem arith_dt_ne {q : ℤ} : 6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q
     ≤ (q ^ 2 - q) * (6 * (q - 1) ^ 2 - 5 * (q - 1)) + q * q ^ 2 :=
 le_of_eq (by ring)
theorem arith_dt_zero {q : ℤ} (hq : 4 ≤ q) : 6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q
     ≤ (q ^ 2 - 2 * q) * (8 * q ^ 2 - 12 * q + 3) + 2 * q * 0 := by
 obtain ⟨t, rfl⟩ : ∃ t : ℤ, q = t + 4 := ⟨q - 4, by ring⟩
 have ht : 0 ≤ t := by linarith
 have h2 := mul_nonneg ht ht
 have h3 := mul_nonneg h2 ht
 have h4 := mul_nonneg h3 ht
 nlinarith [h2, h3, h4]
theorem dependent_total_ge (hx : Function.Injective x) (hE : E ≠ 0) (hq : 4 ≤ Fintype.card F) :
   Gq (Fintype.card F) ≤ ∑ θ, #(Good x E θ) := by
 have hq' : (4 : ℤ) ≤ qF := by exact_mod_cast hq
 suffices h : ((Gq (qF) : ℕ) : ℤ) ≤ ∑ θ, ((#(Good x E θ) : ℕ) : ℤ) by exact_mod_cast h
 rw [Gq_cast hq]
 by_cases hd : dt E = 0
 · refine (arith_dt_zero hq').trans ?_
   refine sum_helper (fun θ => #(Good x E θ)) (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
     (2 * qF) (8 * (qF : ℤ) ^ 2 - 12 * qF + 3)
     0 ?_ ?_ ?_ ?_
   · have h := card_rr_zero E hE
     rw [if_pos hd] at h
     omega
   · nlinarith [hq', sq_nonneg ((qF : ℤ) - 4)]
   · intro θ hθ
     have hr : rr θ.1 θ.2 E ≠ 0 := by simpa using hθ
     exact good_lb_of_dt_zero_rr_ne hx hq hd hr
   · intro θ _
     exact Nat.cast_nonneg _
 · refine (arith_dt_ne (q := (qF : ℤ))).trans ?_
   refine sum_helper (fun θ => #(Good x E θ)) (univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)
     (qF) (6 * ((qF : ℤ) - 1) ^ 2 - 5 * ((qF : ℤ) - 1))
     ((qF : ℤ) ^ 2) ?_ (arith_R hq') ?_ ?_
   · have h := card_rr_zero E hE
     rw [if_neg hd, add_zero] at h
     omega
   · intro θ hθ
     have hr : rr θ.1 θ.2 E ≠ 0 := by simpa using hθ
     rw [good_card_hyp hx hq hr hd]
     have h1 : (1 : ℕ) ≤ qF := by omega
     have hRle : 5 * (qF - 1) ≤ 6 * (qF - 1) ^ 2 := by
       rw [pow_two]
       have hle := Nat.le_mul_self (qF - 1)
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
theorem dependent_total_eq_of_dt_ne (hx : Function.Injective x)
   (hq : 4 ≤ Fintype.card F) (hd : dt E ≠ 0) :
   ((∑ θ, #(Good x E θ) : ℕ) : ℤ) = ((Fintype.card F : ℤ) ^ 2 -
           #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0)) *
         (6 * ((Fintype.card F : ℤ) - 1) ^ 2 - 5 * ((Fintype.card F : ℤ) - 1)) +
       #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) * (Fintype.card F : ℤ) ^ 2 := by
 set S := univ.filter (fun θ : F × F => rr θ.1 θ.2 E = 0) with hSdef
 have hS : ∀ θ ∈ S, #(Good x E θ) = qF * qF := by
   intro θ hθ
   have hr : rr θ.1 θ.2 E = 0 := by simpa [hSdef] using hθ
   have hEmp : ¬ Emp θ.1 θ.2 E := fun h => hd (emp_dt h)
   exact good_card_rr_zero_of_nonemp hx hr hEmp
 have hSc : ∀ θ ∈ Sᶜ, #(Good x E θ) = 6 * (qF - 1) ^ 2 - 5 * (qF - 1) := by
   intro θ hθ
   have hr : rr θ.1 θ.2 E ≠ 0 := by simpa [hSdef] using hθ
   exact good_card_hyp hx hq hr hd
 have hsum : (∑ θ, #(Good x E θ))
     = #Sᶜ * (6 * (qF - 1) ^ 2 - 5 * (qF - 1)) +
       #S * (qF * qF) := by
   rw [← sum_add_sum_compl S (fun θ => #(Good x E θ)),
     sum_congr rfl hS, sum_congr rfl hSc, sum_const, sum_const,
     smul_eq_mul, smul_eq_mul]
   ring
 have hcard : #Sᶜ = qF * qF - #S := by
   rw [card_compl, Fintype.card_prod]
 have hSle : #S ≤ qF * qF := by
   have h := card_le_univ S
   rwa [Fintype.card_prod] at h
 have h1 : (1 : ℕ) ≤ qF := by omega
 have hRle : 5 * (qF - 1) ≤ 6 * (qF - 1) ^ 2 := by
   rw [pow_two]
   have hle := Nat.le_mul_self (qF - 1)
   omega
 rw [hsum, hcard]
 push_cast [Nat.cast_sub hSle, Nat.cast_sub h1, Nat.cast_sub hRle]
 ring
theorem dependent_total_eq_Gq_iff (hx : Function.Injective x)
   (hq : 4 ≤ Fintype.card F) (hd : dt E ≠ 0) :
   (∑ θ, #(Good x E θ)) = Gq (Fintype.card F) ↔ E 3 = 0 := by
 have htot := dependent_total_eq_of_dt_ne hx hq hd
 have hN := card_rr_zero_exact (E := E) hd
 have hG := Gq_cast hq
 have hq' : (4 : ℤ) ≤ qF := by exact_mod_cast hq
 constructor
 · intro hsum
   by_contra h3
   rw [if_neg h3] at hN
   have h1 : (1 : ℕ) ≤ qF := by omega
   have hN' : ((#(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) : ℕ) : ℤ)
       = (qF : ℤ) - 1 := by
     rw [hN, Nat.cast_sub h1, Nat.cast_one]
   have hsum' : ((∑ θ, #(Good x E θ) : ℕ) : ℤ)
       = ((Gq (qF) : ℕ) : ℤ) := by exact_mod_cast hsum
   rw [htot, hG, hN'] at hsum'
   have hpos : 0 < 5 * (qF : ℤ) ^ 2 - 17 * qF + 11 := by
     nlinarith [mul_nonneg (show (0 : ℤ) ≤ (qF : ℤ) - 4 by linarith)
       (show (0 : ℤ) ≤ (qF : ℤ) - 4 by linarith), hq']
   nlinarith [hsum', hpos]
 · intro h3
   rw [if_pos h3] at hN
   have hcast : ((∑ θ, #(Good x E θ) : ℕ) : ℤ) = ((Gq (qF) : ℕ) : ℤ) := by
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
theorem good_subset_goodUnion {x : Fin 4 → F} {E : Fin 4 → F} {a b : F} (θ : F × F) :
   Good x E θ ⊆ goodUnion x (a • E) (b • E) θ := by
 classical
 intro ℓ hℓ
 simp only [Good, mem_filter, mem_univ, true_and] at hℓ
 obtain ⟨m, hm, n, hn, hmn⟩ := one_lt_card.mp (by omega : 1 <
   #(univ.filter fun i : Fin 4 => pt ℓ (x i) ∈ Zs θ.1 θ.2 E))
 simp only [mem_filter, mem_univ, true_and] at hm hn
 obtain ⟨i, j, hij, him, hin, hjm, hjn⟩ := exists_complement_pair m n hmn
 refine mem_filter.mpr ⟨mem_univ ℓ, i, j, m, n, hij, him, hin, hjm, hjn, hmn, ?_, ?_⟩
 · by_cases hc : a + (x m + x i + x j) * b = 0
   · have : a • E + (x m + x i + x j) • (b • E) = 0 := by
       rw [← mul_smul, ← add_smul, hc, zero_smul]
     rw [this, Zs_zero]; exact mem_univ _
   · have : a • E + (x m + x i + x j) • (b • E) = (a + (x m + x i + x j) * b) • E := by
       rw [← mul_smul, ← add_smul]
     rw [this, Zs_smul hc]; exact hm
 · by_cases hc : a + (x n + x i + x j) * b = 0
   · have : a • E + (x n + x i + x j) • (b • E) = 0 := by
       rw [← mul_smul, ← add_smul, hc, zero_smul]
     rw [this, Zs_zero]; exact mem_univ _
   · have : a • E + (x n + x i + x j) • (b • E) = (a + (x n + x i + x j) * b) • E := by
       rw [← mul_smul, ← add_smul]
     rw [this, Zs_smul hc]; exact hn
theorem dependent_interface (F : Type) [Field F] [Fintype F] [DecidableEq F]
   (x : Fin 4 → F) (hx : Function.Injective x) (hq : 4 ≤ Fintype.card F)
   (α β : Fin 4 → F)
   (hdep : (∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨ (α = 0 ∧ β = 0)) :
   Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ) := by
 classical
 rcases hdep with ⟨E, a, b, hE, rfl, rfl⟩ | ⟨rfl, rfl⟩
 · exact le_trans (dependent_total_ge hx hE hq)
     (sum_le_sum fun θ _ => card_le_card (good_subset_goodUnion θ))
 · have hunion : ∀ θ : F × F, goodUnion x 0 0 θ = univ := by
     intro θ
     apply eq_univ_of_forall
     intro ℓ
     refine mem_filter.mpr ⟨mem_univ ℓ, 0, 1, 2, 3, by decide, by decide,
       by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> simp [pairGood, Zs_zero]
   rw [sum_congr rfl (fun θ _ => congrArg card (hunion θ))]
   simp only [card_univ, Fintype.card_prod]
   rw [sum_const, card_univ, Fintype.card_prod, smul_eq_mul]
   unfold Gq
   have hq' : (4 : ℤ) ≤ qF := by exact_mod_cast hq
   have hcast : ((qF ^ 3 + qF * (qF - 1) ^ 2 +
       6 * qF * (qF - 1) ^ 2 * (qF - 2) : ℕ) : ℤ) ≤
       (qF * qF) * (qF * qF *
         (qF * qF)) := by
     push_cast [Nat.cast_sub (by omega : 1 ≤ qF),
       Nat.cast_sub (by omega : 2 ≤ qF)]
     nlinarith [sq_nonneg ((qF : ℤ) - 4), hq']
   exact_mod_cast hcast
end DependentGlue
theorem result_of_h4 (h4 : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (x : Fin 4 → F),
     Function.Injective x → 4 ≤ Fintype.card F →
     ∀ α β : Fin 4 → F, ¬ ((∃ (E : Fin 4 → F) (a b : F), E ≠ 0 ∧ α = a • E ∧ β = b • E) ∨
       (α = 0 ∧ β = 0)) →
     Gq (Fintype.card F) ≤ ∑ θ : F × F, #(goodUnion x α β θ)) :
   ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (ι : Type) [Fintype ι]
     (domain : ι ↪ F), Fintype.card ι = 4 → 4 ≤ Fintype.card F →
     ReedSolomon.foldingMcaError domain 2 1 2 = ENNReal.ofReal (((Fintype.card F : ℝ) ^ 6 -
         ((Fintype.card F : ℝ) ^ 3 + (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 +
           6 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) ^ 2 *
             ((Fintype.card F : ℝ) - 2))) / (Fintype.card F : ℝ) ^ 6) :=
 result_of_interfaces (fun F _ _ _ x hx hq α β h => dependent_interface F x hx hq α β h) h4
section S4
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
variable {x α β : Fin 4 → F} {θ : F × F}
private def Ind (α β : Fin 4 → F) : Prop := ∀ a b : F, a • α + b • β = 0 → a = 0 ∧ b = 0
private def tab (x α β : Fin 4 → F) (k : Fin 4) : Fin 4 → F := α + ((x 0 + x 1 + x 2 + x 3) - x k) • β
private def Ac (θ : F × F) (E : Fin 4 → F) : F := E 2 + θ.1 * E 3
private def Bc (θ : F × F) (E : Fin 4 → F) : F := E 1 + θ.2 * E 3
private def BLs (θ : F × F) (α β : Fin 4 → F) : Finset (F × F) := Zs θ.1 θ.2 α ∩ Zs θ.1 θ.2 β
private def Ev (x α β : Fin 4 → F) (θ : F × F) (m n : Fin 4) : Finset ((F × F) × (F × F)) :=
 univ.filter fun ℓ => pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∧ pt ℓ (x n) ∈ Zs θ.1 θ.2 (tab x α β m)
private theorem mem_Ev {ℓ : (F × F) × (F × F)} {m n : Fin 4} :
   ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x m) ∈ Zs θ.1 θ.2 (tab x α β n) ∧
     pt ℓ (x n) ∈ Zs θ.1 θ.2 (tab x α β m) := by
 simp [Ev]
private theorem Ev_symm (m n : Fin 4) : Ev x α β θ m n = Ev x α β θ n m := by
 ext ℓ; rw [mem_Ev, mem_Ev, and_comm]
private theorem Ind.ne_zero_right (h : Ind α β) : β ≠ 0 := by
 intro hβ; exact one_ne_zero (h 0 1 (by simp [hβ])).2
private theorem Ind.combo_ne_zero (h : Ind α β) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) : a • α + b • β ≠ 0 := by
 intro h0; rcases h a b h0 with ⟨rfl, rfl⟩; simp at hab
private theorem tab_ne_zero (h : Ind α β) (k : Fin 4) : tab x α β k ≠ 0 := by
 rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
   (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp]
 exact h.combo_ne_zero (Or.inl one_ne_zero)
private theorem tau_ne (hx : Function.Injective x) {k l : Fin 4} (hkl : k ≠ l) :
   (x 0 + x 1 + x 2 + x 3) - x k ≠ (x 0 + x 1 + x 2 + x 3) - x l := by
 intro h; exact hkl (hx (by linear_combination -h))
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
private theorem gv_expand (θ : F × F) (E : Fin 4 → F) (p p' : F) :
   gv θ.1 θ.2 E p p' = rr θ.1 θ.2 E * p * p' + Ac θ E * p + Bc θ E * p' + E 3 := by
 unfold gv rr Ac Bc; ring
private theorem rr_combo (θ : F × F) (a b : F) :
   rr θ.1 θ.2 (a • α + b • β) = a * rr θ.1 θ.2 α + b * rr θ.1 θ.2 β := by
 unfold rr; simp; ring
private theorem Ac_combo (θ : F × F) (a b : F) : Ac θ (a • α + b • β) = a * Ac θ α + b * Ac θ β := by
 unfold Ac; simp; ring
private theorem Bc_combo (θ : F × F) (a b : F) : Bc θ (a • α + b • β) = a * Bc θ α + b * Bc θ β := by
 unfold Bc; simp; ring
private theorem rr_tab (θ : F × F) (k : Fin 4) : rr θ.1 θ.2 (tab x α β k) =
     rr θ.1 θ.2 α + ((x 0 + x 1 + x 2 + x 3) - x k) * rr θ.1 θ.2 β := by
 rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
   (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, rr_combo]; ring
private theorem mem_BLs {P : F × F} :
   P ∈ BLs θ α β ↔ gv θ.1 θ.2 α P.1 P.2 = 0 ∧ gv θ.1 θ.2 β P.1 P.2 = 0 := by
 simp [BLs, mem_Zs]
private theorem BLs_subset_tab (k : Fin 4) : BLs θ α β ⊆ Zs θ.1 θ.2 (tab x α β k) := by
 intro P hP
 rw [mem_BLs] at hP
 rw [mem_Zs, tab, show gv θ.1 θ.2 (α + ((x 0 + x 1 + x 2 + x 3) - x k) • β) P.1 P.2 =
     gv θ.1 θ.2 α P.1 P.2 + ((x 0 + x 1 + x 2 + x 3) - x k) * gv θ.1 θ.2 β P.1 P.2 by
   unfold gv; simp; ring, hP.1, hP.2]; ring
private theorem tab_inter_eq_BLs (hx : Function.Injective x) {k l : Fin 4} (hkl : k ≠ l) :
   Zs θ.1 θ.2 (tab x α β k) ∩ Zs θ.1 θ.2 (tab x α β l) = BLs θ α β := by
 apply Subset.antisymm _ (fun P hP => mem_inter.mpr ⟨BLs_subset_tab k hP, BLs_subset_tab l hP⟩)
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
     linear_combination ((x 0 + x 1 + x 2 + x 3) - x l) * hk - ((x 0 + x 1 + x 2 + x 3) - x k) * hl
   exact (mul_eq_zero.mp this).resolve_left hτ
 · have : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
       gv θ.1 θ.2 β P.1 P.2 = 0 := by linear_combination hl - hk
   exact (mul_eq_zero.mp this).resolve_left hτ
private theorem card_BLs_le (hx : Function.Injective x) (h : Ind α β)
   {k : Fin 4} (hk : dt (tab x α β k) ≠ 0) : #(BLs θ α β) ≤ 2 := by
 obtain ⟨l, hkl⟩ : ∃ l : Fin 4, k ≠ l := by
   by_cases h0 : k = 0
   · exact ⟨1, by rw [h0]; decide⟩
   · exact ⟨0, h0⟩
 rw [← tab_inter_eq_BLs hx hkl]
 exact Zs_BL hk (fun s => tab_not_prop hx h hkl s) θ.1 θ.2
private theorem card_Ev (hx : Function.Injective x) {m n : Fin 4} (hmn : m ≠ n) :
   #(Ev x α β θ m n) = #(Zs θ.1 θ.2 (tab x α β n)) * #(Zs θ.1 θ.2 (tab x α β m)) := by
 rw [Ev]
 exact card_line_prod (hx.ne hmn) _ _
attribute [local instance] Classical.propDecidable in
private theorem Zs_tab_lb (h : Ind α β) (k : Fin 4) : (if Emp θ.1 θ.2 (tab x α β k) then 0
    else if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0
      then 2 * qF - 1
    else if rr θ.1 θ.2 (tab x α β k) = 0 then qF
    else qF - 1) ≤ #(Zs θ.1 θ.2 (tab x α β k)) := by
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
private theorem emp_unique (hx : Function.Injective x) (h : Ind α β) {k l : Fin 4} (hkl : k ≠ l)
   (hk : Emp θ.1 θ.2 (tab x α β k)) (hl : Emp θ.1 θ.2 (tab x α β l)) : False := by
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
 have hk3 : (tab x α β k) 3 ≠ 0 := fun he => tab_ne_zero h k (emp_e3 hk he)
 have hprop : tab x α β l = ((tab x α β l) 3 / (tab x α β k) 3) • tab x α β k := by
   rw [hform _ hk (tab_ne_zero h k), hform _ hl (tab_ne_zero h l), smul_smul]
   congr 1; simp; field_simp
 exact tab_not_prop hx h hkl _ hprop
private def R0 (θ : F × F) (α β : Fin 4 → F) : Prop := rr θ.1 θ.2 α = 0 ∧ rr θ.1 θ.2 β = 0
private def ndt0 (x α β : Fin 4 → F) : ℕ := #(univ.filter fun k : Fin 4 => dt (tab x α β k) = 0)
private theorem sum_x_of_distinct {i j m n : Fin 4} (hij : i ≠ j) (him : i ≠ m)
   (hin : i ≠ n) (hjm : j ≠ m) (hjn : j ≠ n) (hmn : m ≠ n) :
   x i + x j + x m + x n = x 0 + x 1 + x 2 + x 3 := by
 have hcard : #({i, j, m, n} : Finset (Fin 4)) = 4 := by
   rw [card_insert_of_notMem (by simp [hij, him, hin]),
     card_insert_of_notMem (by simp [hjm, hjn]), card_pair hmn]
 have huniv : ({i, j, m, n} : Finset (Fin 4)) = univ := eq_univ_of_card _ (by rw [hcard]; simp)
 have hsum := congrArg (fun s : Finset (Fin 4) => ∑ k ∈ s, x k) huniv
 rw [Fin.sum_univ_four] at hsum
 rw [sum_insert (by simp [hij, him, hin]), sum_insert (by simp [hjm, hjn]), sum_pair hmn] at hsum
 linear_combination hsum
private theorem goodUnion_eq_biUnion :
 goodUnion x α β θ = pairs4.biUnion (fun p => Ev x α β θ p.1 p.2) := by
 classical
 ext ℓ
 have key : ∀ {i j m n : Fin 4}, i ≠ j → i ≠ m → i ≠ n → j ≠ m → j ≠ n → m ≠ n →
     (pairGood x α β θ ℓ i j m n ↔ ℓ ∈ Ev x α β θ m n) := @fun i j m n hij him hin hjm hjn hmn => by
   have h := sum_x_of_distinct (x := x) hij him hin hjm hjn hmn
   rw [mem_Ev, pairGood, tab, tab, show x m + x i + x j = x 0 + x 1 + x 2 + x 3 - x n by
     linear_combination h, show x n + x i + x j = x 0 + x 1 + x 2 + x 3 - x m by linear_combination h]
 simp only [goodUnion, mem_filter, mem_univ, true_and, mem_biUnion, pairs4]
 constructor
 · rintro ⟨i, j, m, n, hij, him, hin, hjm, hjn, hmn, hg⟩
   rw [key hij him hin hjm hjn hmn] at hg
   rcases hmn.lt_or_gt with h | h
   · exact ⟨(m, n), h, hg⟩
   · exact ⟨(n, m), h, by rwa [Ev_symm]⟩
 · rintro ⟨p, hp, hE⟩
   obtain ⟨i, j, hij, him, hin, hjm, hjn⟩ := exists_complement_pair p.1 p.2 hp.ne
   exact ⟨i, j, p.1, p.2, hij, him, hin, hjm, hjn, hp.ne, (key hij him hin hjm hjn hp.ne).2 hE⟩
private theorem R0_of_rr_tab (hx : Function.Injective x) {k l : Fin 4} (hkl : k ≠ l)
   (hk : rr θ.1 θ.2 (tab x α β k) = 0) (hl : rr θ.1 θ.2 (tab x α β l) = 0) :
   R0 θ α β := by
 rw [rr_tab θ] at hk hl
 have hτ : ((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k) ≠ 0 :=
   sub_ne_zero.mpr (tau_ne hx (Ne.symm hkl))
 constructor
 · have h1 : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
       rr θ.1 θ.2 α = 0 := by
     linear_combination ((x 0 + x 1 + x 2 + x 3) - x l) * hk - ((x 0 + x 1 + x 2 + x 3) - x k) * hl
   exact (mul_eq_zero.mp h1).resolve_left hτ
 · have h1 : (((x 0 + x 1 + x 2 + x 3) - x l) - ((x 0 + x 1 + x 2 + x 3) - x k)) *
       rr θ.1 θ.2 β = 0 := by linear_combination hl - hk
   exact (mul_eq_zero.mp h1).resolve_left hτ
private theorem rr_tab_ne_of_ne (hx : Function.Injective x) (hR0 : ¬ R0 θ α β)
   {k l : Fin 4} (hkl : k ≠ l) (hk : rr θ.1 θ.2 (tab x α β k) = 0) :
   rr θ.1 θ.2 (tab x α β l) ≠ 0 :=
 fun hl => hR0 (R0_of_rr_tab hx hkl hk hl)
private theorem exists_two_dt_ne (h : ndt0 x α β ≤ 2) :
   ∃ k l : Fin 4, k ≠ l ∧ dt (tab x α β k) ≠ 0 ∧ dt (tab x α β l) ≠ 0 := by
 classical
 have hcard : 2 ≤ #(univ.filter fun k : Fin 4 => ¬ dt (tab x α β k) = 0) := by
   have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) (p := fun k : Fin 4 => dt (tab x α β k) = 0)
   simp only [card_univ, Fintype.card_fin] at h1
   unfold ndt0 at h
   omega
 obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp (show 1 < #(univ.filter fun k : Fin 4 => ¬ dt (tab x α β k) = 0) by omega)
 exact ⟨k, l, hkl, (mem_filter.mp hk).2, (mem_filter.mp hl).2⟩
private theorem exists_dt_rr (hx : Function.Injective x) (hR0 : ¬ R0 θ α β)
   {k l : Fin 4} (hkl : k ≠ l) (hk : dt (tab x α β k) ≠ 0)
   (hl : dt (tab x α β l) ≠ 0) :
   ∃ m : Fin 4, dt (tab x α β m) ≠ 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 := by
 by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
 · exact ⟨l, hl, rr_tab_ne_of_ne hx hR0 hkl hrr⟩
 · exact ⟨k, hk, hrr⟩
private theorem card_quad_roots_le {c0 c1 c2 : F} (h : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0)) :
   #(univ.filter fun t : F => c0 + c1 * t + c2 * t ^ 2 = 0) ≤ 2 := by
 by_contra hc
 obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := two_lt_card.mp (not_le.mp hc)
 simp only [mem_filter, mem_univ, true_and] at ha hb hc'
 obtain ⟨h2, h1, h0⟩ := three_roots hab hac hbc ha hb hc'
 exact h ⟨h0, h1, h2⟩
attribute [local instance] Classical.propDecidable in
private theorem card_R0_le (hx : Function.Injective x) (h : Ind α β)
   {k : Fin 4} (hk : dt (tab x α β k) ≠ 0) :
   #(univ.filter fun θ : F × F => R0 θ α β) ≤ 2 := by
 obtain ⟨l, hkl⟩ : ∃ l : Fin 4, k ≠ l := by
   by_cases h0 : k = 0
   · exact ⟨1, by rw [h0]; decide⟩
   · exact ⟨0, h0⟩
 set E := tab x α β k with hE
 set E' := tab x α β l with hE'
 set c0 : F := E 0 * E' 2 - E 2 * E' 0 with hc0
 set c1 : F := E 0 * E' 3 + E 1 * E' 2 - E 2 * E' 1 - E 3 * E' 0 with hc1
 set c2 : F := E 1 * E' 3 - E 3 * E' 1 with hc2
 have hquad : ¬ (c0 = 0 ∧ c1 = 0 ∧ c2 = 0) := by
   rintro ⟨h0, h1, h2⟩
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
 · rintro ⟨t1, t2⟩ hθ
   have hθ := (mem_filter.mp hθ).2
   refine mem_filter.mpr ⟨mem_univ _, ?_⟩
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
 · rintro ⟨t1, t2⟩ hθ ⟨t1', t2'⟩ hθ' hfst
   have hθ := (mem_filter.mp hθ).2
   have hθ' := (mem_filter.mp hθ').2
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
   have h2 : t2 = t2' := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hcoeff)
   rw [h2]
attribute [local instance] Classical.propDecidable in
private theorem card_emp_le (h : Ind α β) :
   #(univ.filter fun θ : F × F => ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)) ≤ ndt0 x α β := by
 classical
 have hsub : (univ.filter fun θ : F × F => ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)) ⊆
     (univ.filter fun k : Fin 4 => dt (tab x α β k) = 0).biUnion
       (fun k => univ.filter fun θ : F × F => Emp θ.1 θ.2 (tab x α β k)) := by
   intro θ hθ
   simp only [mem_filter, mem_univ, true_and] at hθ
   obtain ⟨k, hk⟩ := hθ
   refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, emp_dt hk⟩,
     mem_filter.mpr ⟨mem_univ _, hk⟩⟩
 refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
 unfold ndt0
 refine (sum_le_sum fun k _ => card_emp (tab x α β k) (tab_ne_zero h k)).trans ?_
 simp
private def gvCoeff (θ : F × F) (E : Fin 4 → F) (ℓ : (F × F) × (F × F)) : F × F × F :=
 (gv θ.1 θ.2 E ℓ.1.1 ℓ.2.1, (rr θ.1 θ.2 E * ℓ.2.1 + Ac θ E) * ℓ.1.2 +
    (rr θ.1 θ.2 E * ℓ.1.1 + Bc θ E) * ℓ.2.2,
  rr θ.1 θ.2 E * ℓ.1.2 * ℓ.2.2)
private theorem gv_pt (θ : F × F) (E : Fin 4 → F) (ℓ : (F × F) × (F × F)) (t : F) :
   gv θ.1 θ.2 E (pt ℓ t).1 (pt ℓ t).2 =
     (gvCoeff θ E ℓ).1 + (gvCoeff θ E ℓ).2.1 * t + (gvCoeff θ E ℓ).2.2 * t ^ 2 := by
 unfold gvCoeff pt
 rw [gv_expand]
 unfold Ac Bc rr gv
 ring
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
private theorem three_pt_le (hx : Function.Injective x) {ℓ : (F × F) × (F × F)}
   (hnc : ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)) {Z : Finset (F × F)} {a b c : Fin 4} (hab : a ≠ b)
   (hac : a ≠ c) (hbc : b ≠ c) (ha : pt ℓ (x a) ∈ Z) (hb : pt ℓ (x b) ∈ Z) (hc : pt ℓ (x c) ∈ Z) :
   3 ≤ #Z := by
 have := card_le_card (s := {pt ℓ (x a), pt ℓ (x b), pt ℓ (x c)}) (t := Z) (by
   intro P hP; simp only [mem_insert, mem_singleton] at hP; rcases hP with rfl | rfl | rfl <;> assumption)
 rwa [card_insert_of_notMem (by simp [pt_inj_of_nonconst (hx.ne hab) hnc, pt_inj_of_nonconst
   (hx.ne hac) hnc]), card_insert_of_notMem (by simp [pt_inj_of_nonconst (hx.ne hbc) hnc]),
   card_singleton] at this
private theorem star_of_adjacent (hx : Function.Injective x)
   (hBL : #(BLs θ α β) ≤ 2) {ℓ : (F × F) × (F × F)} {m n p r : Fin 4}
   (hmn : m ≠ n) (hmp : m ≠ p) (hmr : m ≠ r) (hnp : n ≠ p) (hnr : n ≠ r)
   (hpr : p ≠ r) (h1 : ℓ ∈ Ev x α β θ m n) (h2 : ℓ ∈ Ev x α β θ m p)
   (hnc : ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)) :
   ℓ ∈ Ev x α β θ m r ∧ pt ℓ (x m) ∈ BLs θ α β ∧
     (∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m)) ∧
     (∀ a b : Fin 4, a ≠ m → b ≠ m → a ≠ b → ℓ ∉ Ev x α β θ a b) := by
 rw [mem_Ev] at h1 h2
 have hmBL : pt ℓ (x m) ∈ BLs θ α β := tab_inter_eq_BLs hx hnp ▸ mem_inter.2 ⟨h1.1, h2.1⟩
 have hall : ∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m) := fun j => by
   have hr := fun {t} (h : pt ℓ t ∈ Zs θ.1 θ.2 (tab x α β m)) =>
     (gv_pt θ (tab x α β m) ℓ t).symm.trans (mem_Zs.1 h)
   obtain ⟨c2, c1, c0⟩ := three_roots (hx.ne hmn) (hx.ne hmp) (hx.ne hnp)
     (hr (BLs_subset_tab m hmBL)) (hr h1.2) (hr h2.2)
   rw [mem_Zs, gv_pt, c0, c1, c2]; ring
 refine ⟨mem_Ev.2 ⟨BLs_subset_tab r hmBL, hall r⟩, hmBL, hall, fun a b ham hbm hab h => ?_⟩
 rw [mem_Ev] at h
 have := three_pt_le hx hnc (Ne.symm ham) (Ne.symm hbm) hab hmBL
   (tab_inter_eq_BLs hx (Ne.symm hbm) ▸ mem_inter.2 ⟨hall a, h.1⟩ : pt ℓ (x a) ∈ BLs θ α β)
   (tab_inter_eq_BLs hx (Ne.symm ham) ▸ mem_inter.2 ⟨hall b, h.2⟩ : pt ℓ (x b) ∈ BLs θ α β)
 omega
private def mult (x α β : Fin 4 → F) (θ : F × F) (ℓ : (F × F) × (F × F)) : ℕ :=
 ∑ p ∈ pairs4, if ℓ ∈ Ev x α β θ p.1 p.2 then 1 else 0
private def matching (x α β : Fin 4 → F) (θ : F × F) (ℓ : (F × F) × (F × F)) : ℕ :=
 (if ℓ ∈ Ev x α β θ 0 1 ∧ ℓ ∈ Ev x α β θ 2 3 then 1 else 0) +
 (if ℓ ∈ Ev x α β θ 0 2 ∧ ℓ ∈ Ev x α β θ 1 3 then 1 else 0) +
 (if ℓ ∈ Ev x α β θ 0 3 ∧ ℓ ∈ Ev x α β θ 1 2 then 1 else 0)
private theorem mult_eq (ℓ : (F × F) × (F × F)) : mult x α β θ ℓ =
     (if ℓ ∈ Ev x α β θ 0 1 then 1 else 0) + (if ℓ ∈ Ev x α β θ 0 2 then 1 else 0) +
     (if ℓ ∈ Ev x α β θ 0 3 then 1 else 0) + (if ℓ ∈ Ev x α β θ 1 2 then 1 else 0) +
     (if ℓ ∈ Ev x α β θ 1 3 then 1 else 0) + (if ℓ ∈ Ev x α β θ 2 3 then 1 else 0) := by
 unfold mult
 rw [show pairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} from by decide]
 rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
   sum_insert (by decide), sum_singleton]
 ring
private theorem Ev_const (hx : Function.Injective x) {ℓ : (F × F) × (F × F)}
   (hc : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0) {m n : Fin 4} (h : m ≠ n) :
   ℓ ∈ Ev x α β θ m n ↔ pt ℓ (x 0) ∈ BLs θ α β := by
 rw [mem_Ev, ← tab_inter_eq_BLs hx h.symm, mem_inter]
 simp only [pt, hc.1, hc.2, zero_mul, add_zero]
private theorem mc_aux (E : Fin 4 → Fin 4 → Prop) [DecidableRel E] (hS : ∀ m n p r : Fin 4,
   m ≠ n ∧ m ≠ p ∧ m ≠ r ∧ n ≠ p ∧ n ≠ r ∧ p ≠ r → E m n → E m p → E m r ∧ ¬ E n p)
   (hE : ∀ m n, E m n ↔ E n m) :
   (((if E 0 1 then 1 else 0) + (if E 0 2 then 1 else 0) + (if E 0 3 then 1 else 0) +
     (if E 1 2 then 1 else 0) + (if E 1 3 then 1 else 0) + (if E 2 3 then 1 else 0) : ℕ) : ℤ) -
     (if 1 ≤ (if E 0 1 then 1 else 0) + (if E 0 2 then 1 else 0) + (if E 0 3 then 1 else 0) +
       (if E 1 2 then 1 else 0) + (if E 1 3 then 1 else 0) + (if E 2 3 then 1 else 0) then 1 else 0) =
   (((if E 0 1 ∧ E 2 3 then 1 else 0) + (if E 0 2 ∧ E 1 3 then 1 else 0) +
     (if E 0 3 ∧ E 1 2 then 1 else 0) : ℕ) : ℤ) + 2 * (if (if E 0 1 then 1 else 0) +
     (if E 0 2 then 1 else 0) + (if E 0 3 then 1 else 0) + (if E 1 2 then 1 else 0) +
     (if E 1 3 then 1 else 0) + (if E 2 3 then 1 else 0) = 3 then 1 else 0) := by
 have := hS 0 1 2 3 (by decide); have := hS 0 1 3 2 (by decide); have := hS 0 2 3 1 (by decide)
 have := hS 1 0 2 3 (by decide); have := hS 1 0 3 2 (by decide); have := hS 1 2 3 0 (by decide)
 have := hS 2 0 1 3 (by decide); have := hS 2 0 3 1 (by decide); have := hS 2 1 3 0 (by decide)
 have := hS 3 0 1 2 (by decide); have := hS 3 0 2 1 (by decide); have := hS 3 1 2 0 (by decide)
 simp only [hE 1 0, hE 2 0, hE 2 1, hE 3 0, hE 3 1, hE 3 2] at *
 clear hS hE
 by_cases E 0 1 <;> by_cases E 0 2 <;> by_cases E 0 3 <;> by_cases E 1 2 <;> by_cases E 1 3 <;>
   by_cases E 2 3 <;> simp_all
private theorem mult_classify (hx : Function.Injective x) (hBL : #(BLs θ α β) ≤ 2) (ℓ : (F × F) × (F × F)) :
   (mult x α β θ ℓ : ℤ) - (if 1 ≤ mult x α β θ ℓ then 1 else 0) =
     matching x α β θ ℓ + 2 * (if mult x α β θ ℓ = 3 then 1 else 0) +
       2 * (if ℓ ∈ constLines (BLs θ α β) then 1 else 0) := by
 rw [mult_eq, matching]
 by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
 · have hEv := fun {m n : Fin 4} (h : m ≠ n) => Ev_const (θ := θ) (α := α) (β := β) hx hconst h
   have hcl : ℓ ∈ constLines (BLs θ α β) ↔ pt ℓ (x 0) ∈ BLs θ α β := by
     simp only [constLines, mem_image]
     refine ⟨fun ⟨P, hP, e⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
     · subst e; simpa [pt] using hP
     · exact Prod.ext (Prod.ext (by simp [pt, hconst.1]) hconst.1.symm)
         (Prod.ext (by simp [pt, hconst.2]) hconst.2.symm)
   simp only [hEv (by decide : (0 : Fin 4) ≠ 1), hEv (by decide : (0 : Fin 4) ≠ 2),
     hEv (by decide : (0 : Fin 4) ≠ 3), hEv (by decide : (1 : Fin 4) ≠ 2),
     hEv (by decide : (1 : Fin 4) ≠ 3), hEv (by decide : (2 : Fin 4) ≠ 3), hcl]
   split_ifs <;> simp_all
 have hcl : ℓ ∉ constLines (BLs θ α β) := fun h => by
   obtain ⟨P, -, rfl⟩ := mem_image.1 h; exact hconst ⟨rfl, rfl⟩
 have S : ∀ m n p r : Fin 4, m ≠ n ∧ m ≠ p ∧ m ≠ r ∧ n ≠ p ∧ n ≠ r ∧ p ≠ r →
     ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ m p → ℓ ∈ Ev x α β θ m r ∧ ℓ ∉ Ev x α β θ n p :=
   fun m n p r h h1 h2 => by
     have := star_of_adjacent hx hBL h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 h1 h2 hconst
     exact ⟨this.1, this.2.2.2 n p h.1.symm h.2.1.symm h.2.2.2.1⟩
 rw [if_neg hcl, mul_zero, add_zero]
 exact mc_aux (fun m n => ℓ ∈ Ev x α β θ m n) S fun m n => by rw [Ev_symm]
private def Isum (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
 #(Ev x α β θ 0 1 ∩ Ev x α β θ 2 3) + #(Ev x α β θ 0 2 ∩ Ev x α β θ 1 3) +
   #(Ev x α β θ 0 3 ∩ Ev x α β θ 1 2)
private def starSet (x α β : Fin 4 → F) (θ : F × F) : Finset ((F × F) × (F × F)) :=
 univ.filter fun ℓ => mult x α β θ ℓ = 3
private theorem card_eq_sum_indicator {α : Type*} [Fintype α] [DecidableEq α]
   (t : Finset α) : (#t : ℤ) = ∑ ℓ : α, if ℓ ∈ t then (1 : ℤ) else 0 := by
 rw [sum_boole, filter_mem_eq_inter, univ_inter]
private theorem deficit_eq (hx : Function.Injective x) (hBL : #(BLs θ α β) ≤ 2) :
   (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) - #(goodUnion x α β θ) =
     Isum x α β θ + 2 * #(starSet x α β θ) + 2 * #(BLs θ α β) := by
 classical
 have hI := @card_eq_sum_indicator ((F × F) × (F × F)) _ _
 have h := sum_congr rfl fun ℓ (_ : ℓ ∈ univ) => mult_classify hx hBL ℓ
 have hm : ∀ ℓ, 1 ≤ mult x α β θ ℓ ↔ ℓ ∈ goodUnion x α β θ := fun ℓ => by
   simp [mult, goodUnion_eq_biUnion, Nat.one_le_iff_ne_zero, sum_eq_zero_iff]
 simp only [hm] at h
 simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, mult, matching, Nat.cast_sum,
   Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
 rw [sum_comm] at h
 rw [← card_constLines (Z := BLs θ α β), Isum, starSet, card_filter]; push_cast
 simp only [hI, mem_inter, mult]
 linarith
private def centre (x α β : Fin 4 → F) (θ : F × F) (m : Fin 4) : Finset ((F × F) × (F × F)) :=
 univ.filter fun ℓ => pt ℓ (x m) ∈ BLs θ α β ∧
   (∀ j : Fin 4, pt ℓ (x j) ∈ Zs θ.1 θ.2 (tab x α β m)) ∧
   ¬ (ℓ.1.2 = 0 ∧ ℓ.2.2 = 0)
private theorem exists_two_ne (m : Fin 4) : ∃ n p : Fin 4, n ≠ m ∧ p ≠ m ∧ n ≠ p := by
 fin_cases m
 · exact ⟨1, 2, by decide, by decide, by decide⟩
 · exact ⟨0, 2, by decide, by decide, by decide⟩
 · exact ⟨0, 1, by decide, by decide, by decide⟩
 · exact ⟨0, 1, by decide, by decide, by decide⟩
private theorem card_vline {a b : F} (h : a ≠ 0 ∨ b ≠ 0) :
   #(univ.filter fun v : F × F => v ≠ 0 ∧ a * v.1 + b * v.2 = 0) ≤ qF - 1 := by
 rcases h with h | h
 · refine (card_le_card_of_injOn Prod.snd (t := univ.erase 0) (fun v hv => ?_) (fun v hv w hw e => ?_)).trans
     (by simp [card_erase_of_mem])
   · have hv := (mem_filter.1 hv).2
     exact mem_erase.2 ⟨fun h2 => hv.1 (Prod.ext (by simpa [h2, h] using hv.2) h2), mem_univ _⟩
   · have hv := (mem_filter.1 hv).2; have hw := (mem_filter.1 hw).2
     exact Prod.ext (mul_left_cancel₀ h (by linear_combination hv.2 - hw.2 - b * e)) e
 · refine (card_le_card_of_injOn Prod.fst (t := univ.erase 0) (fun v hv => ?_) (fun v hv w hw e => ?_)).trans
     (by simp [card_erase_of_mem])
   · have hv := (mem_filter.1 hv).2
     exact mem_erase.2 ⟨fun h1 => hv.1 (Prod.ext h1 (by simpa [h1, h] using hv.2)), mem_univ _⟩
   · have hv := (mem_filter.1 hv).2; have hw := (mem_filter.1 hw).2
     exact Prod.ext e (mul_left_cancel₀ h (by linear_combination hv.2 - hw.2 - a * e))
attribute [local instance] Classical.propDecidable in
private theorem card_centre_le (hx : Function.Injective x) (h : Ind α β) (m : Fin 4) : #(centre x α β θ m) ≤
     (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then 2
      else if rr θ.1 θ.2 (tab x α β m) = 0 ∧ ¬ Emp θ.1 θ.2 (tab x α β m)
        then 1 else 0) * #(BLs θ α β) * (qF - 1) := by
 classical
 set E := tab x α β m
 have key : ∀ V : Finset (F × F), (∀ ℓ ∈ centre x α β θ m, (ℓ.1.2, ℓ.2.2) ∈ V) →
     #(centre x α β θ m) ≤ #(BLs θ α β) * #V := fun V hV =>
   (card_le_card_of_injOn (fun ℓ => (pt ℓ (x m), (ℓ.1.2, ℓ.2.2)))
     (fun ℓ hℓ => mem_product.2 ⟨(mem_filter.1 hℓ).2.1, hV ℓ hℓ⟩) fun ℓ _ ℓ' _ e => by
       obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ; obtain ⟨⟨a1', b1'⟩, a2', b2'⟩ := ℓ'
       simp only [pt, Prod.mk.injEq] at e ⊢
       obtain ⟨⟨h1, h2⟩, rfl, rfl⟩ := e
       exact ⟨⟨by linear_combination h1, rfl⟩, by linear_combination h2, rfl⟩).trans (card_product _ _).le
 have hroot : ∀ ℓ ∈ centre x α β θ m, ∀ j, (gvCoeff θ E ℓ).1 + (gvCoeff θ E ℓ).2.1 * x j +
     (gvCoeff θ E ℓ).2.2 * x j ^ 2 = 0 := fun ℓ hℓ j => by
   rw [← gv_pt]; exact mem_Zs.1 ((mem_filter.1 hℓ).2.2.1 j)
 have hnz : ∀ ℓ ∈ centre x α β θ m, (ℓ.1.2, ℓ.2.2) ≠ 0 := fun ℓ hℓ e =>
   (mem_filter.1 hℓ).2.2.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
 obtain ⟨n, p, hnm, hpm, hnp⟩ := exists_two_ne m
 split_ifs with hc hl
 · have hV := card_union_le (univ.filter fun v : F × F => v ≠ 0 ∧ 1 * v.1 + 0 * v.2 = 0)
     (univ.filter fun v : F × F => v ≠ 0 ∧ 0 * v.1 + 1 * v.2 = 0)
   refine (key _ fun ℓ hℓ => ?_).trans ((Nat.mul_le_mul_left _ (hV.trans (add_le_add
     (card_vline (by simp)) (card_vline (by simp))))).trans (by ring_nf; rfl))
   obtain ⟨h2, -, -⟩ := three_roots (hx.ne hnm.symm) (hx.ne hpm.symm) (hx.ne hnp)
     (hroot ℓ hℓ m) (hroot ℓ hℓ n) (hroot ℓ hℓ p)
   simp only [gvCoeff, mul_assoc, mul_eq_zero, hc.2, false_or] at h2
   rcases h2 with h2 | h2
   · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hnz ℓ hℓ, by simp [h2]⟩)
   · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hnz ℓ hℓ, by simp [h2]⟩)
 · refine (key (univ.filter fun v : F × F => v ≠ 0 ∧ Ac θ E * v.1 + Bc θ E * v.2 = 0)
     fun ℓ hℓ => mem_filter.2 ⟨mem_univ _, hnz ℓ hℓ, ?_⟩).trans ((Nat.mul_le_mul_left _
       (card_vline ?_)).trans (by ring_nf; rfl))
   · have h1 := hroot ℓ hℓ m; have h2 := hroot ℓ hℓ n
     simp only [gvCoeff, hl.1, zero_mul, add_zero, zero_add] at h1 h2
     exact mul_right_cancel₀ (sub_ne_zero.2 (hx.ne hnm.symm)) (by linear_combination h1 - h2)
   · by_contra hc'; push Not at hc'; exact hl.2 ⟨hc'.1, hc'.2, hl.1⟩
 · rw [zero_mul, zero_mul, Nat.le_zero, card_eq_zero]
   refine eq_empty_of_forall_notMem fun ℓ hℓ => ?_
   have hℓ := (mem_filter.1 hℓ).2
   by_cases hE : Emp θ.1 θ.2 E
   · exact notMem_empty _ ((card_eq_zero.1 (Zs_emp_card h hE)) ▸ hℓ.2.1 0)
   have hrr : rr θ.1 θ.2 E ≠ 0 := fun hrr => hl ⟨hrr, hE⟩
   exact pt_inj_of_nonconst (hx.ne (by decide : (0 : Fin 4) ≠ 1)) hℓ.2.2 (rigid_Zs hrr
     (fun hdt => hc ⟨hdt, hrr⟩) (hx.ne (by decide : (0 : Fin 4) ≠ 1)) (hx.ne (by decide : (0 : Fin 4) ≠ 2))
     (hx.ne (by decide : (1 : Fin 4) ≠ 2)) ℓ (hℓ.2.1 0) (hℓ.2.1 1) (hℓ.2.1 2)).1
private theorem star_centre_exists (hx : Function.Injective x)
   (hBL : #(BLs θ α β) ≤ 2) {ℓ : (F × F) × (F × F)}
   (hmult : mult x α β θ ℓ = 3) :
   ∃ m : Fin 4, ℓ ∈ centre x α β θ m := by
 rw [mult_eq] at hmult
 by_cases hconst : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
 · have hEv := fun {m n : Fin 4} (h : m ≠ n) => Ev_const (θ := θ) (α := α) (β := β) hx hconst h
   simp only [hEv (by decide : (0 : Fin 4) ≠ 1), hEv (by decide : (0 : Fin 4) ≠ 2),
     hEv (by decide : (0 : Fin 4) ≠ 3), hEv (by decide : (1 : Fin 4) ≠ 2),
     hEv (by decide : (1 : Fin 4) ≠ 3), hEv (by decide : (2 : Fin 4) ≠ 3)] at hmult
   split_ifs at hmult <;> omega
 by_contra hne
 have S : ∀ m n p r : Fin 4, m ≠ n ∧ m ≠ p ∧ m ≠ r ∧ n ≠ p ∧ n ≠ r ∧ p ≠ r →
     ℓ ∈ Ev x α β θ m n → ℓ ∈ Ev x α β θ m p → False := fun m n p r h h1 h2 => by
   obtain ⟨-, h3, h4, -⟩ := star_of_adjacent hx hBL h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
     h.2.2.2.2.2 h1 h2 hconst
   exact hne ⟨m, mem_filter.2 ⟨mem_univ _, h3, h4, hconst⟩⟩
 have := S 0 1 2 3 (by decide); have := S 0 1 3 2 (by decide); have := S 0 2 3 1 (by decide)
 have := S 1 0 2 3 (by decide); have := S 1 0 3 2 (by decide); have := S 1 2 3 0 (by decide)
 have := S 2 0 1 3 (by decide); have := S 2 0 3 1 (by decide); have := S 2 1 3 0 (by decide)
 have := S 3 0 1 2 (by decide); have := S 3 0 2 1 (by decide); have := S 3 1 2 0 (by decide)
 simp only [Ev_symm 1 0, Ev_symm 2 0, Ev_symm 2 1, Ev_symm 3 0, Ev_symm 3 1, Ev_symm 3 2] at *
 clear S hne hx hBL hconst
 split_ifs at hmult <;> simp_all
private theorem card_starSet_le (hx : Function.Injective x) (hBL : #(BLs θ α β) ≤ 2) :
   #(starSet x α β θ) ≤ ∑ m : Fin 4, #(centre x α β θ m) := by
 refine (card_le_card ?_).trans card_biUnion_le
 intro ℓ hℓ
 have hmult : mult x α β θ ℓ = 3 := (mem_filter.mp hℓ).2
 obtain ⟨m, hm⟩ := star_centre_exists hx hBL hmult
 exact mem_biUnion.mpr ⟨m, mem_univ m, hm⟩
private theorem gv_combo (θ : F × F) (a b : F) (p p' : F) : gv θ.1 θ.2 (a • α + b • β) p p' =
     a * gv θ.1 θ.2 α p p' + b * gv θ.1 θ.2 β p p' := by
 unfold gv; simp; ring
private theorem gv_tab (θ : F × F) (k : Fin 4) (p p' : F) : gv θ.1 θ.2 (tab x α β k) p p' =
     gv θ.1 θ.2 α p p' + ((x 0 + x 1 + x 2 + x 3) - x k) * gv θ.1 θ.2 β p p' := by
 rw [tab, show α + ((x 0 + x 1 + x 2 + x 3) - x k) • β =
   (1 : F) • α + ((x 0 + x 1 + x 2 + x 3) - x k) • β by simp, gv_combo]
 ring
private def pDeltaPar (x : Fin 4 → F) (m n r s : Fin 4) : F :=
 (x r * x s - x m * x n) / ((x m + x n) - (x r + x s))
private def pDA (x : Fin 4 → F) (m n r s : Fin 4) : F := if x m + x n = x r + x s then 1
 else (x 0 + x 1 + x 2 + x 3) + pDeltaPar x m n r s
private def pDB (x : Fin 4 → F) (m n r s : Fin 4) : F := if x m + x n = x r + x s then 0 else 1
private def pCA (x : Fin 4 → F) (m n r s : Fin 4) : F := if x m + x n = x r + x s then -(x m + x n)
 else x m * x n - (x r + x s) * pDeltaPar x m n r s
private def pCB (x : Fin 4 → F) (m n r s : Fin 4) : F :=
 if x m + x n = x r + x s then 1 else pDeltaPar x m n r s
private def pE (x α β : Fin 4 → F) (m n r s : Fin 4) : Fin 4 → F := pDB x m n r s • α + pDA x m n r s • β
private theorem cubic_pair {C0 C1 C2 C3 u v : F} (huv : u ≠ v)
   (hu : C0 + C1 * u + C2 * u ^ 2 + C3 * u ^ 3 = 0)
   (hv : C0 + C1 * v + C2 * v ^ 2 + C3 * v ^ 3 = 0) :
   C1 = C3 * (u * v) - (C2 + C3 * (u + v)) * (u + v) ∧ C0 = (C2 + C3 * (u + v)) * (u * v) := by
 have hC1 : C1 = C3 * (u * v) - (C2 + C3 * (u + v)) * (u + v) := by
   have hmul : (u - v) * (C1 - (C3 * (u * v) - (C2 + C3 * (u + v)) * (u + v))) = 0 := by
     linear_combination hu - hv
   have := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr huv)
   linear_combination this
 refine ⟨hC1, ?_⟩
 linear_combination hu - u * hC1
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
 have hsum := sum_x_of_distinct (x := x) hmn hmr hms hnr hns hrs
 set A := gvCoeff θ α ℓ
 set B := gvCoeff θ β ℓ
 have hroot : ∀ (σ t : F) (k : Fin 4), (x 0 + x 1 + x 2 + x 3) - x k = σ + t →
     pt ℓ t ∈ Zs θ.1 θ.2 (tab x α β k) → (A.1 + σ * B.1) + (A.2.1 + σ * B.2.1 + B.1) * t +
       (A.2.2 + σ * B.2.2 + B.2.1) * t ^ 2 + B.2.2 * t ^ 3 = 0 := fun σ t k hτ hmem => by
   have h := mem_Zs.1 hmem; rw [gv_tab, hτ, gv_pt, gv_pt] at h; linear_combination h
 obtain ⟨h1a, h1b⟩ := mem_Ev.1 h1
 obtain ⟨h2a, h2b⟩ := mem_Ev.1 h2
 obtain ⟨F1, F0⟩ := cubic_pair (hx.ne hmn) (hroot (x r + x s) (x m) n (by linear_combination -hsum) h1a)
   (hroot (x r + x s) (x n) m (by linear_combination -hsum) h1b)
 obtain ⟨G1, G0⟩ := cubic_pair (hx.ne hrs) (hroot (x m + x n) (x r) s (by linear_combination -hsum) h2a)
   (hroot (x m + x n) (x s) r (by linear_combination -hsum) h2b)
 set Λ := A.2.2 + B.2.1 + (x 0 + x 1 + x 2 + x 3) * B.2.2 with hΛ
 rw [show A.2.2 + (x r + x s) * B.2.2 + B.2.1 + B.2.2 * (x m + x n) = Λ by
   linear_combination B.2.2 * hsum] at F1 F0
 rw [show A.2.2 + (x m + x n) * B.2.2 + B.2.1 + B.2.2 * (x r + x s) = Λ by
   linear_combination B.2.2 * hsum] at G1 G0
 by_cases hcol : x m + x n = x r + x s
 · have hp : x r * x s - x m * x n ≠ 0 := fun hp => by
     rcases mul_eq_zero.1 (by linear_combination hp + x m * hcol : (x m - x r) * (x m - x s) = 0) with h | h
     · exact hmr (hx (by linear_combination h))
     · exact hms (hx (by linear_combination h))
   have hb2 := (mul_eq_zero.1 (by linear_combination F1 - G1 + (B.2.1 - Λ) * hcol :
     B.2.2 * (x r * x s - x m * x n) = 0)).resolve_right hp
   have hΛ0 := (mul_eq_zero.1 (by linear_combination F0 - G0 + B.1 * hcol :
     Λ * (x r * x s - x m * x n) = 0)).resolve_right hp
   refine ⟨B.2.1, B.1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pDA, pDB, pCA, pCB, if_pos hcol]
   · linear_combination F0 + (x m * x n) * hΛ0 + B.1 * hcol
   · linear_combination F1 + (x m * x n) * hb2 - (x m + x n) * hΛ0 + B.2.1 * hcol
   · linear_combination hΛ0 - hΛ - (x 0 + x 1 + x 2 + x 3) * hb2
   · ring
   · ring
   · rw [hb2]; ring
 · have hδ : ((x m + x n) - (x r + x s)) * pDeltaPar x m n r s = x r * x s - x m * x n := by
     rw [pDeltaPar]; field_simp [sub_ne_zero.2 hcol]
   have hne : (x m + x n) - (x r + x s) ≠ 0 := sub_ne_zero.2 hcol
   have hb1 := sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination (G1 - F1) - B.2.2 * hδ :
     ((x m + x n) - (x r + x s)) * (B.2.1 - (B.2.2 * pDeltaPar x m n r s + Λ)) = 0)).resolve_left hne)
   have hb0 := sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination (G0 - F0) - Λ * hδ :
     ((x m + x n) - (x r + x s)) * (B.1 - Λ * pDeltaPar x m n r s) = 0)).resolve_left hne)
   refine ⟨B.2.2, Λ, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [pDA, pDB, pCA, pCB, if_neg hcol]
   · linear_combination F0 - (x r + x s) * hb0
   · linear_combination F1 - (x r + x s) * hb1 - hb0 - Λ * hsum
   · linear_combination -hΛ - hb1
   · linear_combination hb0
   · linear_combination hb1
   · ring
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
private theorem pDA_pDB_ne {m n r s : Fin 4} : ¬ (pDA x m n r s = 0 ∧ pDB x m n r s = 0) := by
 by_cases hcol : x m + x n = x r + x s <;> simp [pDA, pDB, hcol]
private theorem pE_ne (h : Ind α β) {m n r s : Fin 4} : pE x α β m n r s ≠ 0 := by
 rw [pE]
 apply h.combo_ne_zero
 by_cases hcol : x m + x n = x r + x s
 · right; simp [pDA, hcol]
 · left; simp [pDB, hcol]
private theorem rr_pE {m n r s : Fin 4} : rr θ.1 θ.2 (pE x α β m n r s) =
     pDB x m n r s * rr θ.1 θ.2 α + pDA x m n r s * rr θ.1 θ.2 β :=
 rr_combo θ _ _
private theorem Ac_pE {m n r s : Fin 4} : Ac θ (pE x α β m n r s) =
     pDB x m n r s * Ac θ α + pDA x m n r s * Ac θ β :=
 Ac_combo θ _ _
private theorem Bc_pE {m n r s : Fin 4} : Bc θ (pE x α β m n r s) =
     pDB x m n r s * Bc θ α + pDA x m n r s * Bc θ β :=
 Bc_combo θ _ _
private theorem BLs_subset_pE {m n r s : Fin 4} : BLs θ α β ⊆ Zs θ.1 θ.2 (pE x α β m n r s) := by
 intro y hy
 rw [mem_BLs] at hy
 rw [mem_Zs, pE, gv_combo, hy.1, hy.2]
 ring
private theorem BLs_eq_empty_of_pE (h : Ind α β) {m n r s : Fin 4} (hR : rr θ.1 θ.2 (pE x α β m n r s) = 0)
   (hA : Ac θ (pE x α β m n r s) = 0) (hB : Bc θ (pE x α β m n r s) = 0) :
   BLs θ α β = ∅ := by
 rw [eq_empty_iff_forall_notMem]
 intro y hy
 have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
 rw [mem_Zs, gv_expand, hR, hA, hB] at hyE
 simp only [zero_mul, add_zero, zero_add] at hyE
 exact pE_ne h (emp_e3 ⟨hA, hB, hR⟩ hyE)
attribute [local instance] Classical.propDecidable in
private theorem conic_count {A B C : F} (hC : C ≠ 0) : #(univ.filter fun v : F × F =>
       v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ A * v.1 + B * v.2 = C * v.1 * v.2) ≤
     if A ≠ 0 ∧ B ≠ 0 then qF - 2
     else if A = 0 ∧ B = 0 then 0 else qF - 1 := by
 have hS : ∀ {v : F × F}, v ∈ univ.filter (fun v : F × F => v.1 ≠ 0 ∧ v.2 ≠ 0 ∧
     A * v.1 + B * v.2 = C * v.1 * v.2) → v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ A * v.1 + B * v.2 = C * v.1 * v.2 :=
   fun h => (mem_filter.1 h).2
 by_cases hB : B = 0
 · rw [if_neg fun h => h.2 hB]
   by_cases hA : A = 0
   · rw [if_pos ⟨hA, hB⟩, Nat.le_zero, card_eq_zero]
     exact eq_empty_of_forall_notMem fun v hv => by
       obtain ⟨h1, h2, h3⟩ := hS hv; simp [hA, hB, hC, h1, h2] at h3
   rw [if_neg fun h => hA h.1]
   refine (card_le_card_of_injOn Prod.fst (t := univ.erase 0) (fun v hv => mem_erase.2
     ⟨(hS hv).1, mem_univ _⟩) fun v hv w hw e => Prod.ext e ?_).trans (by simp [card_erase_of_mem])
   obtain ⟨h1, -, h3⟩ := hS hv; obtain ⟨-, -, h3'⟩ := hS hw
   exact mul_left_cancel₀ (mul_ne_zero hC h1)
     (by linear_combination -h3 + h3' + (A - C * w.2) * e + (v.2 - w.2) * hB)
 refine (card_le_card_of_injOn Prod.snd (t := (univ.erase 0).erase (A / C)) (fun v hv => ?_)
   fun v hv w hw e => ?_).trans ?_
 · obtain ⟨-, h2, h3⟩ := hS hv
   refine mem_erase.2 ⟨fun h => hB ?_, mem_erase.2 ⟨h2, mem_univ _⟩⟩
   rw [eq_div_iff hC] at h
   exact (mul_eq_zero.1 (by linear_combination h3 + v.1 * h : B * v.2 = 0)).resolve_right h2
 · obtain ⟨-, h2, h3⟩ := hS hv; obtain ⟨-, -, h3'⟩ := hS hw
   have : C * v.2 - A ≠ 0 := fun h =>
     hB ((mul_eq_zero.1 (by linear_combination h3 + v.1 * h : B * v.2 = 0)).resolve_right h2)
   exact Prod.ext (mul_left_cancel₀ this (by linear_combination -h3 + h3' + (B - C * w.1) * e)) e
 · by_cases hA : A = 0
   · simp [hA, hB, card_erase_of_mem]
   · rw [if_pos ⟨hA, hB⟩, card_erase_of_mem (mem_erase.2 ⟨div_ne_zero hA hC, mem_univ _⟩),
       card_erase_of_mem (mem_univ _), card_univ]; omega
private def FactIds (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
   (κ lam : F) (ℓ : (F × F) × (F × F)) : Prop :=
 (gvCoeff θ α ℓ).1 = lam * pCA x m n r s ∧
 (gvCoeff θ α ℓ).2.1 = κ * pCA x m n r s - lam * pDA x m n r s ∧
 (gvCoeff θ α ℓ).2.2 = -κ * pDA x m n r s ∧
 (gvCoeff θ β ℓ).1 = lam * pCB x m n r s ∧
 (gvCoeff θ β ℓ).2.1 = κ * pCB x m n r s + lam * pDB x m n r s ∧
 (gvCoeff θ β ℓ).2.2 = κ * pDB x m n r s
private def typeISet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
   (κf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
 (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ => κf ℓ ≠ 0
private def typeHSet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
   (κf lamf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
 (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ =>
   κf ℓ = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.2.2 = 0
private def typeVSet (x α β : Fin 4 → F) (θ : F × F) (m n r s : Fin 4)
   (κf lamf : (F × F) × (F × F) → F) : Finset ((F × F) × (F × F)) :=
 (Ev x α β θ m n ∩ Ev x α β θ r s).filter fun ℓ =>
   κf ℓ = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.1.2 = 0
private theorem common_root {a b ra rb pa pb : F} (h1 : pb * ra + pa * rb = 0)
   (h2 : pb * a + pa * b = 0) (hp : ¬ (pa = 0 ∧ pb = 0)) (hr : ¬ (ra = 0 ∧ rb = 0)) :
   ∃ e, ra * e + a = 0 ∧ rb * e + b = 0 := by
 by_cases hb : rb = 0
 · have ha : ra ≠ 0 := fun h => hr ⟨h, hb⟩
   have : pb = 0 := by simpa [hb, ha] using h1
   have : b = 0 := by simpa [this, hb, show pa ≠ 0 from fun h => hp ⟨h, this⟩] using h2
   exact ⟨-a / ra, by field_simp; ring, by simp [hb, this]⟩
 · have : pb ≠ 0 := fun h => hb (by simpa [h, show pa ≠ 0 from fun h' => hp ⟨h', h⟩] using h1)
   refine ⟨-b / rb, ?_, by field_simp; ring⟩
   have : pb * (ra * (-b / rb) + a) = 0 := by field_simp; linear_combination -b * h1 + rb * h2
   simpa [‹pb ≠ 0›] using this
attribute [local instance] Classical.propDecidable in
private theorem card_typeH_le (hx : Function.Injective x) (hInd : Ind α β)
   (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
   (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
   (κf lamf : (F × F) × (F × F) → F)
   (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s, FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
   #(typeHSet x α β θ m n r s κf lamf) ≤ qF - 1 ∧
   (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 → #(typeHSet x α β θ m n r s κf lamf) ≤ 1) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) ≠ 0 →
     #(typeHSet x α β θ m n r s κf lamf) = 0) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) = 0 →
     Bc θ (pE x α β m n r s) ≠ 0 → 1 ≤ #(BLs θ α β) →
     #(typeHSet x α β θ m n r s κf lamf) ≤ qF - 2) := by
 classical
 set T := typeHSet x α β θ m n r s κf lamf
 have hΔ := pDelta_ne hx hmn hmr hms hnr hns hrs
 have hDD := pDA_pDB_ne (x := x) (m := m) (n := n) (r := r) (s := s)
 have hE3 : pE x α β m n r s 3 = pDB x m n r s * α 3 + pDA x m n r s * β 3 := by simp [pE]
 rw [rr_pE, Ac_pE, Bc_pE]
 set a := pDA x m n r s
 set b := pDB x m n r s
 have hf : ∀ ℓ ∈ T, ℓ.2.2 = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.1.2 ≠ 0 ∧
     ℓ.1.2 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) = -lamf ℓ * a ∧
     ℓ.1.2 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) = lamf ℓ * b ∧
     ℓ.1.1 * (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α) + Bc θ α * ℓ.2.1 + α 3 = lamf ℓ * pCA x m n r s ∧
     ℓ.1.1 * (rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β) + Bc θ β * ℓ.2.1 + β 3 = lamf ℓ * pCB x m n r s ∧
     (b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β) * ℓ.2.1 + (b * Ac θ α + a * Ac θ β) = 0 ∧
     (b * Bc θ α + a * Bc θ β) * ℓ.2.1 + (b * α 3 + a * β 3) = lamf ℓ * pDelta x m n r s ∧
     ¬ (rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0 ∧ rr θ.1 θ.2 β * ℓ.2.1 + Ac θ β = 0) := by
   intro ℓ hℓ
   obtain ⟨hI, hκ, hl, hv⟩ := mem_filter.1 hℓ
   obtain ⟨a0, a1, -, b0, b1, -⟩ := hids ℓ hI
   simp only [gvCoeff, gv_expand, hκ, hv, zero_mul, mul_zero, add_zero, zero_sub, zero_add] at a0 a1 b0 b1
   have h1 : ℓ.1.2 ≠ 0 := fun h => hDD ⟨by simpa [h, hl] using a1, by simpa [h, hl] using b1⟩
   have h2 : (b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β) * ℓ.2.1 + (b * Ac θ α + a * Ac θ β) = 0 :=
     (mul_eq_zero.1 (by linear_combination b * a1 + a * b1 :
       ((b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β) * ℓ.2.1 + (b * Ac θ α + a * Ac θ β)) * ℓ.1.2 = 0)).resolve_right h1
   refine ⟨hv, hl, h1, by linear_combination a1, by linear_combination b1, by linear_combination a0,
     by linear_combination b0, h2, by unfold pDelta; linear_combination b * a0 + a * b0 - ℓ.1.1 * h2,
     fun ⟨h, h'⟩ => hDD ⟨?_, ?_⟩⟩
   · simpa [h, hl] using a1
   · simpa [h', hl] using b1
 have hinj : Set.InjOn (fun ℓ : (F × F) × (F × F) => ℓ.2.1) T := fun ℓ hℓ ℓ' hℓ' (hu : ℓ.2.1 = ℓ'.2.1) => by
   obtain ⟨v, -, -, a1, b1, a0, b0, -, e, hD⟩ := hf ℓ hℓ
   obtain ⟨v', -, -, a1', b1', a0', b0', -, e', -⟩ := hf ℓ' hℓ'
   rw [← hu] at a1' b1' a0' b0'
   have hl : lamf ℓ = lamf ℓ' := mul_right_cancel₀ hΔ (by rw [← e, ← e', hu])
   rw [← hl] at a1' b1' a0' b0'
   have : ℓ.1 = ℓ'.1 := by
     by_cases hα : rr θ.1 θ.2 α * ℓ.2.1 + Ac θ α = 0
     · have hβ := fun h => hD ⟨hα, h⟩
       exact Prod.ext (mul_right_cancel₀ hβ (by linear_combination b0 - b0'))
         (mul_right_cancel₀ hβ (by linear_combination b1 - b1'))
     · exact Prod.ext (mul_right_cancel₀ hα (by linear_combination a0 - a0'))
         (mul_right_cancel₀ hα (by linear_combination a1 - a1'))
   exact Prod.ext this (Prod.ext hu (v.trans v'.symm))
 have hS : ∀ S : Finset F, (∀ ℓ ∈ T, ℓ.2.1 ∈ S) → #T ≤ #S := fun S h =>
   card_le_card_of_injOn _ h hinj
 have hex : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0 → b * Ac θ α + a * Ac θ β = 0 →
     ∃ e, rr θ.1 θ.2 α * e + Ac θ α = 0 ∧ rr θ.1 θ.2 β * e + Ac θ β = 0 :=
   fun h1 h2 => common_root h1 h2 hDD hR0
 have hsmall : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β ≠ 0 → #T ≤ 1 := fun hR =>
   (hS {-(b * Ac θ α + a * Ac θ β) / (b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β)} fun ℓ hℓ => by
     rw [mem_singleton, eq_div_iff hR]; linear_combination (hf ℓ hℓ).2.2.2.2.2.2.2.1).trans (by simp)
 have hempty : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0 → b * Ac θ α + a * Ac θ β ≠ 0 → #T = 0 :=
   fun hR hA => card_eq_zero.2 (eq_empty_of_forall_notMem fun ℓ hℓ =>
     hA (by simpa [hR] using (hf ℓ hℓ).2.2.2.2.2.2.2.1))
 refine ⟨?_, hsmall, hempty, fun hR hA hB hb => ?_⟩
 · by_cases hR : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0
   · by_cases hA : b * Ac θ α + a * Ac θ β = 0
     · obtain ⟨e, he⟩ := hex hR hA
       refine (hS (univ.erase e) fun ℓ hℓ => mem_erase.2 ⟨fun h => ?_, mem_univ _⟩).trans
         (by simp [card_erase_of_mem])
       exact (hf ℓ hℓ).2.2.2.2.2.2.2.2.2 (h ▸ he)
     · rw [hempty hR hA]; omega
   · have := hsmall hR; omega
 obtain ⟨e, he1, he2⟩ := hex hR hA
 set e1 := -(b * α 3 + a * β 3) / (b * Bc θ α + a * Bc θ β)
 have he : (b * Bc θ α + a * Bc θ β) * e1 + (b * α 3 + a * β 3) = 0 := by
   simp only [e1]; field_simp; ring
 have hne : e1 ≠ e := by
   rintro rfl
   obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #(BLs θ α β))
   have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
   rw [mem_Zs, gv_expand, rr_pE, Ac_pE, Bc_pE, hE3, hR, hA] at hyE
   have hy2 : y.2 = e1 := mul_left_cancel₀ hB (by linear_combination hyE - he)
   obtain ⟨hyα, hyβ⟩ := mem_BLs.1 hy
   rw [gv_expand] at hyα hyβ
   obtain ⟨k, l, hkl, hdtk, hdtl⟩ := exists_two_dt_ne hndt
   obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 hkl hdtk hdtl
   have hsub : univ.image (fun p : F => (p, e1)) ⊆ Zs θ.1 θ.2 (tab x α β k) := by
     intro z hz
     obtain ⟨p, -, rfl⟩ := mem_image.1 hz
     rw [mem_Zs, gv_tab, gv_expand, gv_expand]
     linear_combination hyα + ((x 0 + x 1 + x 2 + x 3) - x k) * hyβ + (p - y.1) * he1 +
       ((x 0 + x 1 + x 2 + x 3) - x k) * (p - y.1) * he2 - (rr θ.1 θ.2 α * y.1 + Bc θ α +
       ((x 0 + x 1 + x 2 + x 3) - x k) * (rr θ.1 θ.2 β * y.1 + Bc θ β)) * hy2
   have := card_le_card hsub
   rw [card_image_of_injective _ fun p q h => congrArg Prod.fst h, card_univ, Zs_hyp hkrr hkdt] at this
   omega
 refine (hS ((univ.erase e1).erase e) fun ℓ hℓ => ?_).trans (by
   rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ]; omega)
 obtain ⟨-, hl, -, -, -, -, -, -, h3, hD⟩ := hf ℓ hℓ
 refine mem_erase.2 ⟨fun h => hD (h ▸ ⟨he1, he2⟩), mem_erase.2 ⟨fun h => ?_, mem_univ _⟩⟩
 rw [h, he] at h3
 exact mul_ne_zero hl hΔ h3.symm
private theorem card_typeV_le (hx : Function.Injective x) (hInd : Ind α β)
   (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
   (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
   (κf lamf : (F × F) × (F × F) → F)
   (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s, FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
   #(typeVSet x α β θ m n r s κf lamf) ≤ qF - 1 ∧
   (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 → #(typeVSet x α β θ m n r s κf lamf) ≤ 1) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Bc θ (pE x α β m n r s) ≠ 0 →
     #(typeVSet x α β θ m n r s κf lamf) = 0) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Bc θ (pE x α β m n r s) = 0 →
     Ac θ (pE x α β m n r s) ≠ 0 → 1 ≤ #(BLs θ α β) →
     #(typeVSet x α β θ m n r s κf lamf) ≤ qF - 2) := by
 classical
 set T := typeVSet x α β θ m n r s κf lamf
 have hΔ := pDelta_ne hx hmn hmr hms hnr hns hrs
 have hDD := pDA_pDB_ne (x := x) (m := m) (n := n) (r := r) (s := s)
 have hE3 : pE x α β m n r s 3 = pDB x m n r s * α 3 + pDA x m n r s * β 3 := by simp [pE]
 rw [rr_pE, Bc_pE, Ac_pE]
 set a := pDA x m n r s
 set b := pDB x m n r s
 have hf : ∀ ℓ ∈ T, ℓ.1.2 = 0 ∧ lamf ℓ ≠ 0 ∧ ℓ.2.2 ≠ 0 ∧
     ℓ.2.2 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) = -lamf ℓ * a ∧
     ℓ.2.2 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) = lamf ℓ * b ∧
     ℓ.2.1 * (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α) + Ac θ α * ℓ.1.1 + α 3 = lamf ℓ * pCA x m n r s ∧
     ℓ.2.1 * (rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β) + Ac θ β * ℓ.1.1 + β 3 = lamf ℓ * pCB x m n r s ∧
     (b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β) * ℓ.1.1 + (b * Bc θ α + a * Bc θ β) = 0 ∧
     (b * Ac θ α + a * Ac θ β) * ℓ.1.1 + (b * α 3 + a * β 3) = lamf ℓ * pDelta x m n r s ∧
     ¬ (rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0 ∧ rr θ.1 θ.2 β * ℓ.1.1 + Bc θ β = 0) := by
   intro ℓ hℓ
   obtain ⟨hI, hκ, hl, hv⟩ := mem_filter.1 hℓ
   obtain ⟨a0, a1, -, b0, b1, -⟩ := hids ℓ hI
   simp only [gvCoeff, gv_expand, hκ, hv, zero_mul, mul_zero, add_zero, zero_sub, zero_add] at a0 a1 b0 b1
   have h1 : ℓ.2.2 ≠ 0 := fun h => hDD ⟨by simpa [h, hl] using a1, by simpa [h, hl] using b1⟩
   have h2 : (b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β) * ℓ.1.1 + (b * Bc θ α + a * Bc θ β) = 0 :=
     (mul_eq_zero.1 (by linear_combination b * a1 + a * b1 :
       ((b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β) * ℓ.1.1 + (b * Bc θ α + a * Bc θ β)) * ℓ.2.2 = 0)).resolve_right h1
   refine ⟨hv, hl, h1, by linear_combination a1, by linear_combination b1, by linear_combination a0,
     by linear_combination b0, h2, by unfold pDelta; linear_combination b * a0 + a * b0 - ℓ.2.1 * h2,
     fun ⟨h, h'⟩ => hDD ⟨?_, ?_⟩⟩
   · simpa [h, hl] using a1
   · simpa [h', hl] using b1
 have hinj : Set.InjOn (fun ℓ : (F × F) × (F × F) => ℓ.1.1) T := fun ℓ hℓ ℓ' hℓ' (hu : ℓ.1.1 = ℓ'.1.1) => by
   obtain ⟨v, -, -, a1, b1, a0, b0, -, e, hD⟩ := hf ℓ hℓ
   obtain ⟨v', -, -, a1', b1', a0', b0', -, e', -⟩ := hf ℓ' hℓ'
   rw [← hu] at a1' b1' a0' b0'
   have hl : lamf ℓ = lamf ℓ' := mul_right_cancel₀ hΔ (by rw [← e, ← e', hu])
   rw [← hl] at a1' b1' a0' b0'
   have : ℓ.2 = ℓ'.2 := by
     by_cases hα : rr θ.1 θ.2 α * ℓ.1.1 + Bc θ α = 0
     · have hβ := fun h => hD ⟨hα, h⟩
       exact Prod.ext (mul_right_cancel₀ hβ (by linear_combination b0 - b0'))
         (mul_right_cancel₀ hβ (by linear_combination b1 - b1'))
     · exact Prod.ext (mul_right_cancel₀ hα (by linear_combination a0 - a0'))
         (mul_right_cancel₀ hα (by linear_combination a1 - a1'))
   exact Prod.ext (Prod.ext hu (v.trans v'.symm)) this
 have hS : ∀ S : Finset F, (∀ ℓ ∈ T, ℓ.1.1 ∈ S) → #T ≤ #S := fun S h =>
   card_le_card_of_injOn _ h hinj
 have hex : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0 → b * Bc θ α + a * Bc θ β = 0 →
     ∃ e, rr θ.1 θ.2 α * e + Bc θ α = 0 ∧ rr θ.1 θ.2 β * e + Bc θ β = 0 :=
   fun h1 h2 => common_root h1 h2 hDD hR0
 have hsmall : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β ≠ 0 → #T ≤ 1 := fun hR =>
   (hS {-(b * Bc θ α + a * Bc θ β) / (b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β)} fun ℓ hℓ => by
     rw [mem_singleton, eq_div_iff hR]; linear_combination (hf ℓ hℓ).2.2.2.2.2.2.2.1).trans (by simp)
 have hempty : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0 → b * Bc θ α + a * Bc θ β ≠ 0 → #T = 0 :=
   fun hR hA => card_eq_zero.2 (eq_empty_of_forall_notMem fun ℓ hℓ =>
     hA (by simpa [hR] using (hf ℓ hℓ).2.2.2.2.2.2.2.1))
 refine ⟨?_, hsmall, hempty, fun hR hA hB hb => ?_⟩
 · by_cases hR : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0
   · by_cases hA : b * Bc θ α + a * Bc θ β = 0
     · obtain ⟨e, he⟩ := hex hR hA
       refine (hS (univ.erase e) fun ℓ hℓ => mem_erase.2 ⟨fun h => ?_, mem_univ _⟩).trans
         (by simp [card_erase_of_mem])
       exact (hf ℓ hℓ).2.2.2.2.2.2.2.2.2 (h ▸ he)
     · rw [hempty hR hA]; omega
   · have := hsmall hR; omega
 obtain ⟨e, he1, he2⟩ := hex hR hA
 set e1 := -(b * α 3 + a * β 3) / (b * Ac θ α + a * Ac θ β)
 have he : (b * Ac θ α + a * Ac θ β) * e1 + (b * α 3 + a * β 3) = 0 := by
   simp only [e1]; field_simp; ring
 have hne : e1 ≠ e := by
   rintro rfl
   obtain ⟨y, hy⟩ := card_pos.1 (by omega : 0 < #(BLs θ α β))
   have hyE := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy
   rw [mem_Zs, gv_expand, rr_pE, Ac_pE, Bc_pE, hE3, hR, hA] at hyE
   have hy2 : y.1 = e1 := mul_left_cancel₀ hB (by linear_combination hyE - he)
   obtain ⟨hyα, hyβ⟩ := mem_BLs.1 hy
   rw [gv_expand] at hyα hyβ
   obtain ⟨k, l, hkl, hdtk, hdtl⟩ := exists_two_dt_ne hndt
   obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 hkl hdtk hdtl
   have hsub : univ.image (fun p : F => (e1, p)) ⊆ Zs θ.1 θ.2 (tab x α β k) := by
     intro z hz
     obtain ⟨p, -, rfl⟩ := mem_image.1 hz
     rw [mem_Zs, gv_tab, gv_expand, gv_expand]
     linear_combination hyα + ((x 0 + x 1 + x 2 + x 3) - x k) * hyβ + (p - y.2) * he1 +
       ((x 0 + x 1 + x 2 + x 3) - x k) * (p - y.2) * he2 - (rr θ.1 θ.2 α * y.2 + Ac θ α +
       ((x 0 + x 1 + x 2 + x 3) - x k) * (rr θ.1 θ.2 β * y.2 + Ac θ β)) * hy2
   have := card_le_card hsub
   rw [card_image_of_injective _ fun p q h => congrArg Prod.snd h, card_univ, Zs_hyp hkrr hkdt] at this
   omega
 refine (hS ((univ.erase e1).erase e) fun ℓ hℓ => ?_).trans (by
   rw [card_erase_of_mem (mem_erase.2 ⟨hne.symm, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ]; omega)
 obtain ⟨-, hl, -, -, -, -, -, -, h3, hD⟩ := hf ℓ hℓ
 refine mem_erase.2 ⟨fun h => hD (h ▸ ⟨he1, he2⟩), mem_erase.2 ⟨fun h => ?_, mem_univ _⟩⟩
 rw [h, he] at h3
 exact mul_ne_zero hl hΔ h3.symm
attribute [local instance] Classical.propDecidable in
private theorem card_typeI_le (hx : Function.Injective x) (hInd : Ind α β) (hR0 : ¬ R0 θ α β)
   {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
   (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
   (κf lamf : (F × F) × (F × F) → F)
   (hids : ∀ ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s, FactIds x α β θ m n r s (κf ℓ) (lamf ℓ) ℓ) :
   (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 → #(typeISet x α β θ m n r s κf) = 0) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 → #(typeISet x α β θ m n r s κf) ≤ #(BLs θ α β) *
       (if Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) ≠ 0
         then qF - 2
        else if Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) = 0
         then 0 else qF - 1)) := by
 classical
 have hΔ := pDelta_ne hx hmn hmr hms hnr hns hrs
 have hDD := pDA_pDB_ne (x := x) (m := m) (n := n) (r := r) (s := s)
 rw [rr_pE, Ac_pE, Bc_pE]
 set a := pDA x m n r s
 set b := pDB x m n r s
 set K : F := if x m + x n = x r + x s then -rr θ.1 θ.2 α else rr θ.1 θ.2 β with hK
 have hab : (x m + x n = x r + x s → a = 1 ∧ b = 0) ∧ (¬ x m + x n = x r + x s → b = 1) :=
   ⟨fun h => by simp [a, b, pDA, pDB, h], fun h => by simp [b, pDB, h]⟩
 have hf : ∀ ℓ ∈ typeISet x α β θ m n r s κf, ℓ.1.2 ≠ 0 ∧ ℓ.2.2 ≠ 0 ∧
     b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0 ∧ κf ℓ = K * ℓ.1.2 * ℓ.2.2 ∧
     (b * Ac θ α + a * Ac θ β) * ℓ.1.2 + (b * Bc θ α + a * Bc θ β) * ℓ.2.2 =
       K * pDelta x m n r s * ℓ.1.2 * ℓ.2.2 ∧ pt ℓ (-lamf ℓ / κf ℓ) ∈ BLs θ α β ∧
     (rr θ.1 θ.2 α * (pt ℓ (-lamf ℓ / κf ℓ)).2 + Ac θ α) * ℓ.1.2 + (rr θ.1 θ.2 α *
       (pt ℓ (-lamf ℓ / κf ℓ)).1 + Bc θ α) * ℓ.2.2 = κf ℓ * (pCA x m n r s - a * (-lamf ℓ / κf ℓ)) ∧
     (rr θ.1 θ.2 β * (pt ℓ (-lamf ℓ / κf ℓ)).2 + Ac θ β) * ℓ.1.2 + (rr θ.1 θ.2 β *
       (pt ℓ (-lamf ℓ / κf ℓ)).1 + Bc θ β) * ℓ.2.2 = κf ℓ * (pCB x m n r s + b * (-lamf ℓ / κf ℓ)) := by
   intro ℓ hℓ
   obtain ⟨hI, hκ⟩ := mem_filter.1 hℓ
   obtain ⟨a0, a1, a2, b0, b1, b2⟩ := hids ℓ hI
   simp only [gvCoeff] at a0 a1 a2 b0 b1 b2
   rw [gv_expand] at a0 b0
   have ht : κf ℓ * (-lamf ℓ / κf ℓ) = -lamf ℓ := by field_simp
   have hv : ℓ.1.2 * ℓ.2.2 ≠ 0 := fun h => hDD ⟨(mul_eq_zero.1
     (by linear_combination a2 - rr θ.1 θ.2 α * h : κf ℓ * a = 0)).resolve_left hκ, (mul_eq_zero.1
     (by linear_combination -b2 + rr θ.1 θ.2 β * h : κf ℓ * b = 0)).resolve_left hκ⟩
   have hR : b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β = 0 :=
     (mul_eq_zero.1 (by linear_combination b * a2 + a * b2 :
       (b * rr θ.1 θ.2 α + a * rr θ.1 θ.2 β) * (ℓ.1.2 * ℓ.2.2) = 0)).resolve_right hv
   have hk : κf ℓ = K * ℓ.1.2 * ℓ.2.2 := by
     by_cases hc : x m + x n = x r + x s
     · rw [hK, if_pos hc]; linear_combination a2 - κf ℓ * (hab.1 hc).1
     · rw [hK, if_neg hc]; linear_combination -b2 - κf ℓ * hab.2 hc
   refine ⟨left_ne_zero_of_mul hv, right_ne_zero_of_mul hv, hR, hk, ?_, mem_BLs.2 ⟨?_, ?_⟩, ?_, ?_⟩
   · have hP : pDelta x m n r s = b * pCA x m n r s + a * pCB x m n r s := rfl
     linear_combination b * a1 + a * b1 - (ℓ.2.1 * ℓ.1.2 + ℓ.1.1 * ℓ.2.2) * hR +
       pDelta x m n r s * hk - κf ℓ * hP
   all_goals simp only [pt]
   · rw [gv_expand]; linear_combination a0 + (-lamf ℓ / κf ℓ) * a1 + (-lamf ℓ / κf ℓ) ^ 2 * a2 +
       (pCA x m n r s - a * (-lamf ℓ / κf ℓ)) * ht
   · rw [gv_expand]; linear_combination b0 + (-lamf ℓ / κf ℓ) * b1 + (-lamf ℓ / κf ℓ) ^ 2 * b2 +
       (pCB x m n r s + b * (-lamf ℓ / κf ℓ)) * ht
   · linear_combination a1 + 2 * (-lamf ℓ / κf ℓ) * a2 - a * ht
   · linear_combination b1 + 2 * (-lamf ℓ / κf ℓ) * b2 + b * ht
 refine ⟨fun hR => card_eq_zero.2 (eq_empty_of_forall_notMem fun ℓ hℓ => hR (hf ℓ hℓ).2.2.1),
   fun hR => ?_⟩
 have hK0 : K ≠ 0 := by
   rw [hK]; split_ifs with hc
   · exact neg_ne_zero.2 fun h => hR0 ⟨h, by simpa [(hab.1 hc).1, (hab.1 hc).2] using hR⟩
   · exact fun h => hR0 ⟨by simpa [hab.2 hc, h] using hR, h⟩
 refine (card_le_card_of_injOn (fun ℓ => (pt ℓ (-lamf ℓ / κf ℓ), (ℓ.1.2, ℓ.2.2)))
   (t := BLs θ α β ×ˢ univ.filter fun v : F × F => v.1 ≠ 0 ∧ v.2 ≠ 0 ∧
     (b * Ac θ α + a * Ac θ β) * v.1 + (b * Bc θ α + a * Bc θ β) * v.2 =
       K * pDelta x m n r s * v.1 * v.2) (fun ℓ hℓ => ?_) fun ℓ hℓ ℓ' hℓ' e => ?_).trans
   ((card_product _ _).le.trans (Nat.mul_le_mul_left _ (conic_count (mul_ne_zero hK0 hΔ))))
 · obtain ⟨h1, h2, -, -, h5, h6, -⟩ := hf ℓ hℓ
   exact mem_product.2 ⟨h6, mem_filter.2 ⟨mem_univ _, h1, h2, h5⟩⟩
 obtain ⟨-, -, -, k1, -, -, a7, b7⟩ := hf ℓ hℓ
 obtain ⟨-, -, -, k1', -, -, a7', b7'⟩ := hf ℓ' hℓ'
 simp only [Prod.mk.injEq] at e
 obtain ⟨hy, hv1, hv2⟩ := e
 have hk : κf ℓ = κf ℓ' := by rw [k1, k1', hv1, hv2]
 rw [← hy, ← hv1, ← hv2] at a7' b7'
 have hκ : κf ℓ ≠ 0 := (mem_filter.1 hℓ).2
 have ht : -lamf ℓ / κf ℓ = -lamf ℓ' / κf ℓ' := by
   rcases not_and_or.1 hDD with h | h
   · exact sub_eq_zero.1 ((mul_eq_zero.1 (mul_left_cancel₀ hκ (by linear_combination a7 - a7' + (pCA x m n r s - a * (-lamf ℓ' / κf ℓ')) * hk :
       κf ℓ * (a * (-lamf ℓ / κf ℓ - -lamf ℓ' / κf ℓ')) = κf ℓ * 0))).resolve_left h)
   · exact sub_eq_zero.1 ((mul_eq_zero.1 (mul_left_cancel₀ hκ (by linear_combination b7' - b7 - (pCB x m n r s + b * (-lamf ℓ' / κf ℓ')) * hk :
       κf ℓ * (b * (-lamf ℓ / κf ℓ - -lamf ℓ' / κf ℓ')) = κf ℓ * 0))).resolve_left h)
 have h1 := congrArg Prod.fst hy; have h2 := congrArg Prod.snd hy
 simp only [pt] at h1 h2
 exact Prod.ext (Prod.ext (by linear_combination h1 - (-lamf ℓ / κf ℓ) * hv1 - ℓ'.1.2 * ht) hv1)
   (Prod.ext (by linear_combination h2 - (-lamf ℓ / κf ℓ) * hv2 - ℓ'.2.2 * ht) hv2)
private theorem card_BLs_le_one_of_exactly_one (hx : Function.Injective x)
   (hInd : Ind α β) (hR0 : ¬ R0 θ α β)
   (hdtall : ∀ k : Fin 4, dt (tab x α β k) ≠ 0)
   {m n r s : Fin 4}
   (hR : rr θ.1 θ.2 (pE x α β m n r s) = 0)
   (hone : (Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
     (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) :
   #(BLs θ α β) ≤ 1 := by
 by_contra hb; push Not at hb
 obtain ⟨y1, hy1, y2, hy2, hyne⟩ := one_lt_card.1 hb
 obtain ⟨k, hkdt, hkrr⟩ := exists_dt_rr hx hR0 (by decide : (0 : Fin 4) ≠ 1) (hdtall 0) (hdtall 1)
 have hZ := Zs_hyp hkrr hkdt
 have h1 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy1
 have h2 := BLs_subset_pE (x := x) (m := m) (n := n) (r := r) (s := s) hy2
 rw [mem_Zs, gv_expand, hR] at h1 h2
 obtain ⟨a1, b1⟩ := mem_BLs.1 hy1; obtain ⟨a2, b2⟩ := mem_BLs.1 hy2
 rw [gv_expand] at a1 b1 a2 b2
 suffices ∃ L : F → F × F, Function.Injective L ∧ ∀ p, L p ∈ Zs θ.1 θ.2 (tab x α β k) by
   obtain ⟨L, hL, hLZ⟩ := this
   have := card_le_card (show univ.image L ⊆ _ from fun z hz => by
     obtain ⟨p, -, rfl⟩ := mem_image.1 hz; exact hLZ p)
   rw [card_image_of_injective _ hL, card_univ] at this
   have : 1 ≤ qF := Fintype.card_pos
   omega
 rcases hone with ⟨hA, hB⟩ | ⟨hA, hB⟩
 · have he : y2.2 = y1.2 := mul_left_cancel₀ hB (by linear_combination h2 - h1 - (y2.1 - y1.1) * hA)
   have hne : y1.1 - y2.1 ≠ 0 := sub_ne_zero.2 fun h => hyne (Prod.ext h he.symm)
   have hα := (mul_eq_zero.1 (by linear_combination a1 - a2 + (rr θ.1 θ.2 α * y2.1 + Bc θ α) * he :
     (y1.1 - y2.1) * (rr θ.1 θ.2 α * y1.2 + Ac θ α) = 0)).resolve_left hne
   have hβ := (mul_eq_zero.1 (by linear_combination b1 - b2 + (rr θ.1 θ.2 β * y2.1 + Bc θ β) * he :
     (y1.1 - y2.1) * (rr θ.1 θ.2 β * y1.2 + Ac θ β) = 0)).resolve_left hne
   refine ⟨fun p => (p, y1.2), fun p q h => congrArg Prod.fst h, fun p => ?_⟩
   rw [mem_Zs, gv_tab, gv_expand, gv_expand]
   linear_combination a1 + (p - y1.1) * hα + (x 0 + x 1 + x 2 + x 3 - x k) * (b1 + (p - y1.1) * hβ)
 · have he : y2.1 = y1.1 := mul_left_cancel₀ hA (by linear_combination h2 - h1 - (y2.2 - y1.2) * hB)
   have hne : y1.2 - y2.2 ≠ 0 := sub_ne_zero.2 fun h => hyne (Prod.ext he.symm h)
   have hα := (mul_eq_zero.1 (by linear_combination a1 - a2 + (rr θ.1 θ.2 α * y2.2 + Ac θ α) * he :
     (y1.2 - y2.2) * (rr θ.1 θ.2 α * y1.1 + Bc θ α) = 0)).resolve_left hne
   have hβ := (mul_eq_zero.1 (by linear_combination b1 - b2 + (rr θ.1 θ.2 β * y2.2 + Ac θ β) * he :
     (y1.2 - y2.2) * (rr θ.1 θ.2 β * y1.1 + Bc θ β) = 0)).resolve_left hne
   refine ⟨fun p => (y1.1, p), fun p q h => congrArg Prod.snd h, fun p => ?_⟩
   rw [mem_Zs, gv_tab, gv_expand, gv_expand]
   linear_combination a1 + (p - y1.2) * hα + (x 0 + x 1 + x 2 + x 3 - x k) * (b1 + (p - y1.2) * hβ)
attribute [local instance] Classical.propDecidable in
private theorem part_inter_cases (hx : Function.Injective x) (hInd : Ind α β)
   (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
   (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
   (rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 → #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤ #(BLs θ α β) + 2) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) ≠ 0 → Bc θ (pE x α β m n r s) ≠ 0 →
     #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤ #(BLs θ α β) * (qF - 1)) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 →
     ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
      (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) →
     #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
         #(BLs θ α β) * (qF - 1) + (qF - 1) + #(BLs θ α β) ∧
       (1 ≤ #(BLs θ α β) → #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤
           #(BLs θ α β) * (qF - 1) + (qF - 2) + #(BLs θ α β))) ∧
   (rr θ.1 θ.2 (pE x α β m n r s) = 0 → Ac θ (pE x α β m n r s) = 0 → Bc θ (pE x α β m n r s) = 0 →
     #(Ev x α β θ m n ∩ Ev x α β θ r s) ≤ 2 * qF - 2) := by
 classical
 obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
 have hb2 : #(BLs θ α β) ≤ 2 := card_BLs_le hx hInd hkdt
 have hex : ∀ ℓ : (F × F) × (F × F), ∃ κ lam : F,
     ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s → FactIds x α β θ m n r s κ lam ℓ := fun ℓ => by
   by_cases hℓ : ℓ ∈ Ev x α β θ m n ∩ Ev x α β θ r s
   · obtain ⟨κ, lam, h⟩ := factorisation hx hmn hmr hms hnr hns hrs (mem_inter.1 hℓ).1
       (mem_inter.1 hℓ).2
     exact ⟨κ, lam, fun _ => h⟩
   · exact ⟨0, 0, fun h => absurd h hℓ⟩
 choose κf lamf hids using hex
 have hcover : Ev x α β θ m n ∩ Ev x α β θ r s ⊆ constLines (BLs θ α β) ∪
     typeISet x α β θ m n r s κf ∪ typeHSet x α β θ m n r s κf lamf ∪
     typeVSet x α β θ m n r s κf lamf := by
   intro ℓ hℓ
   obtain ⟨a0, a1, a2, b0, b1, b2⟩ := hids ℓ hℓ
   simp only [mem_union, typeISet, typeHSet, typeVSet, mem_filter, hℓ, true_and]
   by_cases hκ : κf ℓ = 0
   swap; · exact Or.inl (Or.inl (Or.inr hκ))
   rw [hκ] at a1 a2 b1 b2
   by_cases hlam : lamf ℓ = 0
   · rw [hlam] at a0 a1 b0 b1
     simp only [zero_mul, sub_zero, neg_zero, add_zero] at a0 a1 a2 b0 b1 b2
     have hBL : ∀ t, pt ℓ t ∈ BLs θ α β := fun t =>
       mem_BLs.2 ⟨by rw [gv_pt, a0, a1, a2]; ring, by rw [gv_pt, b0, b1, b2]; ring⟩
     by_cases hc : ℓ.1.2 = 0 ∧ ℓ.2.2 = 0
     · refine Or.inl (Or.inl (Or.inl (mem_image.2 ⟨pt ℓ (x 0), hBL _, ?_⟩)))
       obtain ⟨⟨a1, b1⟩, a2, b2⟩ := ℓ
       obtain ⟨rfl, rfl⟩ := hc
       simp only [pt, zero_mul, add_zero]
     have := three_pt_le hx hc (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2)
       (by decide : (1 : Fin 4) ≠ 2) (hBL _) (hBL _) (hBL _)
     omega
   have : ℓ.1.2 = 0 ∨ ℓ.2.2 = 0 := by
     by_contra h; push Not at h
     simp only [gvCoeff, zero_mul, neg_zero] at a2 b2
     exact hR0 ⟨(mul_eq_zero.1 (by linear_combination a2 : rr θ.1 θ.2 α * (ℓ.1.2 * ℓ.2.2) = 0)).resolve_right
       (mul_ne_zero h.1 h.2), (mul_eq_zero.1 (by linear_combination b2 :
         rr θ.1 θ.2 β * (ℓ.1.2 * ℓ.2.2) = 0)).resolve_right (mul_ne_zero h.1 h.2)⟩
   rcases this with h | h
   · exact Or.inr ⟨hκ, hlam, h⟩
   · exact Or.inl (Or.inr ⟨hκ, hlam, h⟩)
 have hI := (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_right
   ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
 rw [card_constLines] at hI
 obtain ⟨hI1, hI2⟩ := card_typeI_le hx hInd hR0 hmn hmr hms hnr hns hrs κf lamf hids
 obtain ⟨hH, hH1, hH2, hH3⟩ := card_typeH_le hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs κf lamf hids
 obtain ⟨hV, hV1, hV2, hV3⟩ := card_typeV_le hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs κf lamf hids
 refine ⟨fun hR => ?_, fun hR hA hB => ?_, fun hR hone => ?_, fun hR hA hB => ?_⟩
 · have := hH1 hR; have := hV1 hR; rw [hI1 hR] at hI; omega
 · have h := hI2 hR; rw [if_pos ⟨hA, hB⟩] at h; rw [hH2 hR hA, hV2 hR hB] at hI
   generalize #(BLs θ α β) = b at *; interval_cases b <;> omega
 · have h := hI2 hR
   rcases hone with ⟨hA, hB⟩ | ⟨hA, hB⟩
   · rw [if_neg fun h => h.1 hA, if_neg fun h => hB h.2] at h; rw [hV2 hR hB] at hI
     exact ⟨by omega, fun hb => by have := hH3 hR hA hB hb; omega⟩
   · rw [if_neg fun h => h.2 hB, if_neg fun h => hA h.1] at h; rw [hH2 hR hA] at hI
     exact ⟨by omega, fun hb => by have := hV3 hR hB hA hb; omega⟩
 · have h := hI2 hR; rw [if_neg fun h => h.1 hA, if_pos ⟨hA, hB⟩] at h
   have : #(BLs θ α β) = 0 := by rw [BLs_eq_empty_of_pE hInd hR hA hB, card_empty]
   omega
private theorem pDelta_eq_factor (hx : Function.Injective x)
   {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
   (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s)
   (hcol : x m + x n ≠ x r + x s) :
   pDelta x m n r s = (pDeltaPar x m n r s + x m) * (pDeltaPar x m n r s + x n) ∧
   pDelta x m n r s = (pDeltaPar x m n r s + x r) * (pDeltaPar x m n r s + x s) := by
 set δ := pDeltaPar x m n r s with hδdef
 have hδ : ((x m + x n) - (x r + x s)) * δ = x r * x s - x m * x n := by
   rw [hδdef, pDeltaPar]
   field_simp
 have hS : (x m + x n) + (x r + x s) = x 0 + x 1 + x 2 + x 3 := by
   have hsum := sum_x_of_distinct (x := x) hmn hmr hms hnr hns hrs
   linear_combination hsum
 constructor
 · simp only [pDelta, pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
   linear_combination -δ * hS
 · simp only [pDelta, pDA, pDB, pCA, pCB, if_neg hcol, ← hδdef]
   linear_combination -δ * hS + hδ
private theorem eq_of_distinct {m n r s k : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r)
   (hms : m ≠ s) (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
   k = m ∨ k = n ∨ k = r ∨ k = s := by
 have hcard : #({m, n, r, s} : Finset (Fin 4)) = 4 := by
   rw [card_insert_of_notMem (by simp [hmn, hmr, hms]),
     card_insert_of_notMem (by simp [hnr, hns]), card_pair hrs]
 have huniv : ({m, n, r, s} : Finset (Fin 4)) = univ := eq_univ_of_card _ (by rw [hcard]; simp)
 have hk : k ∈ ({m, n, r, s} : Finset (Fin 4)) := by
   rw [huniv]; exact mem_univ k
 simp only [mem_insert, mem_singleton] at hk
 exact hk
private theorem no_large_of_rr_tab_zero (hx : Function.Injective x)
   (hR0 : ¬ R0 θ α β) {k : Fin 4} (hk : rr θ.1 θ.2 (tab x α β k) = 0)
   {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
   (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
   rr θ.1 θ.2 (pE x α β m n r s) ≠ 0 := by
 intro hlarge
 rw [rr_tab] at hk
 by_cases hcol : x m + x n = x r + x s
 · have hrrβ : rr θ.1 θ.2 β = 0 := by
     rw [rr_pE] at hlarge
     simp [pDA, pDB, hcol] at hlarge
     exact hlarge
   apply hR0
   constructor
   · rw [hrrβ] at hk
     simpa using hk
   · exact hrrβ
 · have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
     intro hrrβ
     apply hR0
     constructor
     · rw [hrrβ] at hk
       simpa using hk
     · exact hrrβ
   have hδk : pDeltaPar x m n r s + x k = 0 := by
     have h1 : rr θ.1 θ.2 α + (x 0 + x 1 + x 2 + x 3 + pDeltaPar x m n r s) * rr θ.1 θ.2 β = 0 := by
       rw [rr_pE] at hlarge
       simp only [pDA, pDB, if_neg hcol] at hlarge
       linear_combination hlarge
     have hmul : (pDeltaPar x m n r s + x k) * rr θ.1 θ.2 β = 0 := by
       linear_combination h1 - hk
     exact (mul_eq_zero.mp hmul).resolve_right hrrβ
   obtain ⟨hfact1, hfact2⟩ := pDelta_eq_factor hx hmn hmr hms hnr hns hrs hcol
   have hΔne := pDelta_ne hx hmn hmr hms hnr hns hrs
   rcases eq_of_distinct hmn hmr hms hnr hns hrs (k := k) with rfl | rfl | rfl | rfl
   · rw [hfact1, hδk] at hΔne
     simp at hΔne
   · rw [hfact1, hδk] at hΔne
     simp at hΔne
   · rw [hfact2, hδk] at hΔne
     simp at hΔne
   · rw [hfact2, hδk] at hΔne
     simp at hΔne
private theorem large_iff_of_noncoll {m n r s : Fin 4} (hcol : x m + x n ≠ x r + x s) :
   rr θ.1 θ.2 (pE x α β m n r s) = 0 ↔
     rr θ.1 θ.2 α + (x 0 + x 1 + x 2 + x 3 + pDeltaPar x m n r s) * rr θ.1 θ.2 β = 0 := by
 rw [rr_pE]
 simp only [pDA, pDB, if_neg hcol, one_mul, add_comm (rr θ.1 θ.2 α)]
private theorem large_iff_of_coll {m n r s : Fin 4} (hcol : x m + x n = x r + x s) :
   rr θ.1 θ.2 (pE x α β m n r s) = 0 ↔ rr θ.1 θ.2 β = 0 := by
 rw [rr_pE]
 simp [pDA, pDB, hcol]
private theorem not_large_of_delta_ne (hR0 : ¬ R0 θ α β) {m n r s m' n' r' s' : Fin 4}
   (hcol : x m + x n ≠ x r + x s) (hcol' : x m' + x n' ≠ x r' + x s')
   (hδ : pDeltaPar x m n r s ≠ pDeltaPar x m' n' r' s') :
   ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧ rr θ.1 θ.2 (pE x α β m' n' r' s') = 0) := by
 rintro ⟨h1, h2⟩
 rw [large_iff_of_noncoll hcol] at h1
 rw [large_iff_of_noncoll hcol'] at h2
 have hrrβ : rr θ.1 θ.2 β ≠ 0 := by
   intro hrrβ
   apply hR0
   constructor
   · rw [hrrβ] at h1
     simpa using h1
   · exact hrrβ
 have hmul : (pDeltaPar x m n r s - pDeltaPar x m' n' r' s') * rr θ.1 θ.2 β = 0 := by
   linear_combination h1 - h2
 exact hδ (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hrrβ))
private theorem delta01_eq_iff (hx : Function.Injective x)
   (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3) :
   pDeltaPar x 0 1 2 3 = pDeltaPar x 0 2 1 3 ↔ x 0 + x 3 = x 1 + x 2 := by
 have hdiff : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 2 1 3 =
     (-(x 0 - x 3) * (x 1 - x 2) * (x 0 - x 1 - x 2 + x 3)) /
       (((x 0 + x 1) - (x 2 + x 3)) * ((x 0 + x 2) - (x 1 + x 3))) := by
   unfold pDeltaPar
   field_simp
   ring
 constructor
 · intro heq
   have hnum : -(x 0 - x 3) * (x 1 - x 2) * (x 0 - x 1 - x 2 + x 3) = 0 := by
     have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 2 1 3 = 0 := by
       rw [heq]; ring
     rw [hdiff] at h0'
     exact (div_eq_zero_iff.mp h0').resolve_right
       (mul_ne_zero (sub_ne_zero.mpr h0) (sub_ne_zero.mpr h1))
   have h3 : x 0 - x 1 - x 2 + x 3 = 0 := by
     have h := (mul_eq_zero.mp hnum).resolve_left
       (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hx.ne (by decide))))
         (sub_ne_zero.mpr (hx.ne (by decide))))
     exact h
   linear_combination h3
 · intro hcol
   have h3 : x 0 - x 1 - x 2 + x 3 = 0 := by linear_combination hcol
   have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 2 1 3 = 0 := by
     rw [hdiff, h3]
     simp
   linear_combination h0'
private theorem delta02_eq_iff (hx : Function.Injective x)
   (h0 : x 0 + x 1 ≠ x 2 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2) :
   pDeltaPar x 0 1 2 3 = pDeltaPar x 0 3 1 2 ↔ x 0 + x 2 = x 1 + x 3 := by
 have hdiff : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 3 1 2 =
     (-(x 0 - x 2) * (x 1 - x 3) * (x 0 - x 1 + x 2 - x 3)) /
       (((x 0 + x 1) - (x 2 + x 3)) * ((x 0 + x 3) - (x 1 + x 2))) := by
   unfold pDeltaPar
   field_simp
   ring
 constructor
 · intro heq
   have hnum : -(x 0 - x 2) * (x 1 - x 3) * (x 0 - x 1 + x 2 - x 3) = 0 := by
     have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 3 1 2 = 0 := by
       rw [heq]; ring
     rw [hdiff] at h0'
     exact (div_eq_zero_iff.mp h0').resolve_right
       (mul_ne_zero (sub_ne_zero.mpr h0) (sub_ne_zero.mpr h2))
   have h3 : x 0 - x 1 + x 2 - x 3 = 0 := (mul_eq_zero.mp hnum).resolve_left
       (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hx.ne (by decide))))
         (sub_ne_zero.mpr (hx.ne (by decide))))
   linear_combination h3
 · intro hcol
   have h3 : x 0 - x 1 + x 2 - x 3 = 0 := by linear_combination hcol
   have h0' : pDeltaPar x 0 1 2 3 - pDeltaPar x 0 3 1 2 = 0 := by
     rw [hdiff, h3]
     simp
   linear_combination h0'
private theorem delta12_eq_iff (hx : Function.Injective x)
   (h1 : x 0 + x 2 ≠ x 1 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2) :
   pDeltaPar x 0 2 1 3 = pDeltaPar x 0 3 1 2 ↔ x 0 + x 1 = x 2 + x 3 := by
 have hdiff : pDeltaPar x 0 2 1 3 - pDeltaPar x 0 3 1 2 =
     (-(x 0 - x 1) * (x 2 - x 3) * (x 0 + x 1 - x 2 - x 3)) /
       (((x 0 + x 2) - (x 1 + x 3)) * ((x 0 + x 3) - (x 1 + x 2))) := by
   unfold pDeltaPar
   field_simp
   ring
 constructor
 · intro heq
   have hnum : -(x 0 - x 1) * (x 2 - x 3) * (x 0 + x 1 - x 2 - x 3) = 0 := by
     have h0' : pDeltaPar x 0 2 1 3 - pDeltaPar x 0 3 1 2 = 0 := by
       rw [heq]; ring
     rw [hdiff] at h0'
     exact (div_eq_zero_iff.mp h0').resolve_right
       (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))
   have h3 : x 0 + x 1 - x 2 - x 3 = 0 := (mul_eq_zero.mp hnum).resolve_left
       (mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (hx.ne (by decide))))
         (sub_ne_zero.mpr (hx.ne (by decide))))
   linear_combination h3
 · intro hcol
   have h3 : x 0 + x 1 - x 2 - x 3 = 0 := by linear_combination hcol
   have h0' : pDeltaPar x 0 2 1 3 - pDeltaPar x 0 3 1 2 = 0 := by
     rw [hdiff, h3]
     simp
   linear_combination h0'
private theorem coll_of_coll_coll (hx : Function.Injective x)
   (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3) :
   x 0 + x 3 = x 1 + x 2 := by
 have h2 : (2 : F) = 0 := by
   have hmul : (2 : F) * (x 1 - x 2) = 0 := by
     linear_combination h0 - h1
   exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hx.ne (by decide)))
 linear_combination h0 + (x 3 - x 1) * h2
private def nrr0 (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
 #(univ.filter fun k : Fin 4 => rr θ.1 θ.2 (tab x α β k) = 0)
private def ncross (x α β : Fin 4 → F) (θ : F × F) : ℕ := #(univ.filter fun k : Fin 4 =>
   dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0)
private theorem sum_pairs4 (f : Fin 4 × Fin 4 → ℤ) :
   ∑ p ∈ pairs4, f p = f (0, 1) + f (0, 2) + f (0, 3) + f (1, 2) + f (1, 3) + f (2, 3) := by
 rw [show pairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} from by decide]
 rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
   sum_insert (by decide), sum_singleton]
 ring
private theorem sum_Ev_lb (hx : Function.Injective x) (hInd : Ind α β)
   (hq : 4 ≤ qF) (hEmp : ∀ k : Fin 4, ¬ Emp θ.1 θ.2 (tab x α β k)) :
   (∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ)) ≥ 6 * ((qF : ℤ) - 1) ^ 2 +
       3 * ((qF : ℤ) - 1) * ((qF : ℤ) * ncross x α β θ + nrr0 x α β θ) := by
 classical
 set δ : Fin 4 → ℤ := fun k => if dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0 then
   qF else if rr θ.1 θ.2 (tab x α β k) = 0 then 1 else 0 with hδ
 have hz : ∀ k, (qF : ℤ) - 1 + δ k ≤ #(Zs θ.1 θ.2 (tab x α β k)) ∧ 0 ≤ δ k := fun k => by
   have h := Zs_tab_lb (x := x) (θ := θ) hInd k
   rw [if_neg (hEmp k)] at h
   simp only [hδ]
   split_ifs at h ⊢ <;> omega
 have hp : ∀ m n : Fin 4, m ≠ n → ((qF : ℤ) - 1) ^ 2 +
     ((qF : ℤ) - 1) * (δ m + δ n) ≤ #(Ev x α β θ m n) := fun m n h => by
   rw [card_Ev hx h]; push_cast
   obtain ⟨h1, h2⟩ := hz m; obtain ⟨h3, h4⟩ := hz n
   nlinarith [mul_le_mul h3 h1 (by omega) (by positivity), mul_nonneg h2 h4]
 have hs : ∑ k, δ k = (qF : ℤ) * ncross x α β θ + nrr0 x α β θ := by
   push_cast [ncross, nrr0, card_filter, mul_sum, ← sum_add_distrib]
   refine sum_congr rfl fun k _ => ?_
   simp only [hδ]; split_ifs <;> simp_all
 rw [sum_pairs4, ← hs, Fin.sum_univ_four]
 linarith [hp 0 1 (by decide), hp 0 2 (by decide), hp 0 3 (by decide), hp 1 2 (by decide),
   hp 1 3 (by decide), hp 2 3 (by decide)]
private theorem starSet_card_le' (hx : Function.Injective x) (hInd : Ind α β)
   (hBL : #(BLs θ α β) ≤ 2) (hq : 4 ≤ qF)
   (hEmp : ∀ k : Fin 4, ¬ Emp θ.1 θ.2 (tab x α β k)) :
   (#(starSet x α β θ) : ℤ) ≤ (2 * ncross x α β θ + nrr0 x α β θ) * #(BLs θ α β) *
       ((qF : ℤ) - 1) := by
 classical
 have hcentre : ∀ m : Fin 4, (#(centre x α β θ m) : ℤ) ≤
     (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then 2
      else if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) *
       #(BLs θ α β) * ((qF : ℤ) - 1) := by
   intro m
   have h := card_centre_le (θ := θ) hx hInd m
   by_cases hcross : dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
   · rw [if_pos hcross] at h
     rw [if_pos hcross]
     have h' : (#(centre x α β θ m) : ℤ) ≤ 2 * (#(BLs θ α β) : ℤ) * ((qF : ℤ) - 1) := by
       have h1 : 1 ≤ qF := by omega
       zify [h1] at h
       exact_mod_cast h
     linarith
   · rw [if_neg hcross] at h
     by_cases hrr : rr θ.1 θ.2 (tab x α β m) = 0
     · rw [if_pos ⟨hrr, hEmp m⟩] at h
       rw [if_neg hcross, if_pos hrr]
       have h' : (#(centre x α β θ m) : ℤ) ≤
           1 * (#(BLs θ α β) : ℤ) * ((qF : ℤ) - 1) := by
         have h1 : 1 ≤ qF := by omega
         zify [h1] at h
         exact_mod_cast h
       linarith
     · have hline : ¬ (rr θ.1 θ.2 (tab x α β m) = 0 ∧
           ¬ Emp θ.1 θ.2 (tab x α β m)) := fun h => hrr h.1
       rw [if_neg hline] at h
       rw [if_neg hcross, if_neg hrr]
       simp at h ⊢
       exact_mod_cast h
 have hcoeffsum : ∑ m : Fin 4, (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then (2 : ℤ)
      else if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) =
     2 * ncross x α β θ + nrr0 x α β θ := by
   have hsplit : ∀ m : Fin 4, (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0 then (2 : ℤ)
        else if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) =
       (if dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
         then 2 else 0) +
       (if rr θ.1 θ.2 (tab x α β m) = 0 then 1 else 0) := by
     intro m
     by_cases hcross : dt (tab x α β m) = 0 ∧ rr θ.1 θ.2 (tab x α β m) ≠ 0
     · rw [if_pos hcross, if_pos hcross, if_neg hcross.2]
       ring
     · rw [if_neg hcross, if_neg hcross]
       ring
   rw [sum_congr rfl (fun m _ => hsplit m), sum_add_distrib]
   congr 1
   · rw [← sum_filter]
     simp [ncross, sum_const, nsmul_eq_mul]
     ring
   · rw [← sum_filter]
     simp [nrr0]
 have hstar := card_starSet_le hx hBL
 have hstar' : (#(starSet x α β θ) : ℤ) ≤ ∑ m : Fin 4, (#(centre x α β θ m) : ℤ) := by
   have h : (#(starSet x α β θ) : ℤ) ≤
       ((∑ m : Fin 4, #(centre x α β θ m) : ℕ) : ℤ) := by exact_mod_cast hstar
   push_cast at h
   exact h
 refine hstar'.trans ?_
 rw [Fin.sum_univ_four] at hcoeffsum ⊢
 have h0 := hcentre 0
 have h1 := hcentre 1
 have h2 := hcentre 2
 have h3 := hcentre 3
 push_cast
 push_cast at hcoeffsum
 nlinarith [h0, h1, h2, h3, hcoeffsum, mul_nonneg (show (0 : ℤ) ≤ #(BLs θ α β) by positivity)
     (show (0 : ℤ) ≤ (qF : ℤ) - 1 by
       have h4 : (4 : ℤ) ≤ qF := by exact_mod_cast hq
       omega)]
private def largeCount (x α β : Fin 4 → F) (θ : F × F) : ℕ :=
 (if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 then 1 else 0) +
 (if rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 then 1 else 0) +
 (if rr θ.1 θ.2 (pE x α β 0 3 1 2) = 0 then 1 else 0)
private def badCount (x α β : Fin 4 → F) (θ : F × F) : ℕ := (if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 ∧
     (Ac θ (pE x α β 0 1 2 3) = 0 ∨ Bc θ (pE x α β 0 1 2 3) = 0)
   then 1 else 0) +
 (if rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 ∧ (Ac θ (pE x α β 0 2 1 3) = 0 ∨ Bc θ (pE x α β 0 2 1 3) = 0)
   then 1 else 0) +
 (if rr θ.1 θ.2 (pE x α β 0 3 1 2) = 0 ∧ (Ac θ (pE x α β 0 3 1 2) = 0 ∨ Bc θ (pE x α β 0 3 1 2) = 0)
   then 1 else 0)
private def extraCount (x α β : Fin 4 → F) (θ : F × F) : ℕ := (if rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 ∧
     ((Ac θ (pE x α β 0 1 2 3) = 0 ∧ Bc θ (pE x α β 0 1 2 3) ≠ 0) ∨
      (Ac θ (pE x α β 0 1 2 3) ≠ 0 ∧ Bc θ (pE x α β 0 1 2 3) = 0)) ∧
     #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0) +
 (if rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 ∧
     ((Ac θ (pE x α β 0 2 1 3) = 0 ∧ Bc θ (pE x α β 0 2 1 3) ≠ 0) ∨
      (Ac θ (pE x α β 0 2 1 3) ≠ 0 ∧ Bc θ (pE x α β 0 2 1 3) = 0)) ∧
     #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0) +
 (if rr θ.1 θ.2 (pE x α β 0 3 1 2) = 0 ∧
     ((Ac θ (pE x α β 0 3 1 2) = 0 ∧ Bc θ (pE x α β 0 3 1 2) ≠ 0) ∨
      (Ac θ (pE x α β 0 3 1 2) ≠ 0 ∧ Bc θ (pE x α β 0 3 1 2) = 0)) ∧
     #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0)
private theorem part_inter_bound (hx : Function.Injective x) (hInd : Ind α β)
   (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   {m n r s : Fin 4} (hmn : m ≠ n) (hmr : m ≠ r) (hms : m ≠ s)
   (hnr : n ≠ r) (hns : n ≠ s) (hrs : r ≠ s) :
   (#(Ev x α β θ m n ∩ Ev x α β θ r s) : ℤ) ≤ (#(BLs θ α β) + 2) +
       (if rr θ.1 θ.2 (pE x α β m n r s) = 0 then 1 else 0) *
         (#(BLs θ α β) * ((qF : ℤ) - 1) - (#(BLs θ α β) + 2)) +
       (if rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
           (Ac θ (pE x α β m n r s) = 0 ∨ Bc θ (pE x α β m n r s) = 0)
         then 1 else 0) *
         ((2 * qF - 2) - #(BLs θ α β) * ((qF : ℤ) - 1)) +
       (if rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧
           ((Ac θ (pE x α β m n r s) = 0 ∧ Bc θ (pE x α β m n r s) ≠ 0) ∨
            (Ac θ (pE x α β m n r s) ≠ 0 ∧ Bc θ (pE x α β m n r s) = 0)) ∧
           #(BLs θ α β) = 2 ∧ 0 < ndt0 x α β then 1 else 0) *
         qF := by
 classical
 obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
 have hb2 := card_BLs_le (θ := θ) hx hInd hkdt
 obtain ⟨h1, h2, h3, h4⟩ := part_inter_cases hx hInd hR0 hndt hq hmn hmr hms hnr hns hrs
 have h5 := fun hR hone (hd : ndt0 x α β = 0) => card_BLs_le_one_of_exactly_one (m := m) (n := n) (r := r) (s := s) hx hInd hR0
   (fun k hk => absurd (by unfold ndt0; exact card_pos.2 ⟨k, by simp [hk]⟩ : 0 < ndt0 x α β)
     (by omega)) hR hone
 generalize #(BLs θ α β) = b at *
 generalize #(Ev x α β θ m n ∩ Ev x α β θ r s) = I at *
 by_cases hR : rr θ.1 θ.2 (pE x α β m n r s) = 0 <;>
   by_cases hA : Ac θ (pE x α β m n r s) = 0 <;> by_cases hB : Bc θ (pE x α β m n r s) = 0 <;>
   simp only [hR, hA, hB, true_and, false_and, and_true, and_false, true_or, or_true, false_or,
     or_false, not_true_eq_false, not_false_eq_true, ne_eq, if_true, if_false, forall_const,
     true_implies, false_implies] at h1 h2 h3 h4 h5 ⊢ <;>
   interval_cases b <;> (try split_ifs) <;> push_cast <;> omega
private theorem Isum_le (hx : Function.Injective x) (hInd : Ind α β)
   (hR0 : ¬ R0 θ α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF) :
   (Isum x α β θ : ℤ) ≤ 3 * (#(BLs θ α β) + 2) + largeCount x α β θ *
         (#(BLs θ α β) * ((qF : ℤ) - 1) - (#(BLs θ α β) + 2)) +
       badCount x α β θ * ((2 * qF - 2) - #(BLs θ α β) * ((qF : ℤ) - 1)) +
       extraCount x α β θ * qF := by
 classical
 have h0 := part_inter_bound hx hInd hR0 hndt hq
   (m := 0) (n := 1) (r := 2) (s := 3) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)
 have h1 := part_inter_bound hx hInd hR0 hndt hq
   (m := 0) (n := 2) (r := 1) (s := 3) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)
 have h2 := part_inter_bound hx hInd hR0 hndt hq
   (m := 0) (n := 3) (r := 1) (s := 2) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)
 unfold Isum largeCount badCount extraCount
 push_cast
 push_cast at h0 h1 h2
 linarith
private theorem pta {q d c r b L bad extra loss : ℤ} (hq : 4 ≤ q)
   (hd : d = 0 ∨ d = 1 ∨ d = 2) (hc : c = 0 ∨ c = 1 ∨ c = 2) (hcd : c ≤ d)
   (hr : r = 0 ∨ r = 1) (hdcr : d ≤ c + r) (hb : b = 0 ∨ b = 1 ∨ b = 2)
   (hLr : L ≤ 3 * (1 - r)) (hbad0 : 0 ≤ bad) (hbadL : bad ≤ L)
   (hextra0 : 0 ≤ extra) (hextraL : extra ≤ L)
   (hextra1 : extra ≤ d * L) (hextra2 : extra ≤ (b - 1) ^ 2 * L)
   (h0 : b ≤ 1 + (q - 4) + d)
   (h1 : b ≤ 1 + (q - 4) + c + (1 - r) + (d - 1) ^ 2)
   (h2 : b ≤ 1 + (q - 4) + (3 - L) + (d - 1) ^ 2)
   (hcase : loss = 0 ∧ (L = 0 ∨ L = 1) ∨ L = 2 ∧ loss = max 0 (9 - q) ∨ L = 3 ∧ (loss = 0 ∧ 1 ≤ d ∨
     d = 0 ∧ (5 ≤ q ∧ loss = q + 3 ∨ q = 4 ∧ (loss = 5 ∨ bad = 0 ∧ loss = 0)))) :
   6 * (q - 1) ^ 2 + 3 * (q - 1) * (q * c + r) - (3 * (b + 2) + L * (b * (q - 1) - (b + 2)) +
       bad * ((2 * q - 2) - b * (q - 1)) + extra * q) -
     2 * ((2 * c + r) * b * (q - 1)) - 2 * b ≥
     6 * q ^ 2 - 17 * q + 11 - loss := by
 have : 9 * q - 20 ≤ q ^ 2 := by obtain rfl | h := hq.eq_or_lt <;> nlinarith
 have q0 : 0 ≤ q := by omega
 have := mul_le_mul_of_nonneg_right hbadL (by omega : (0:ℤ) ≤ q - 1)
 have := mul_le_mul_of_nonneg_right hextra1 q0
 have := mul_le_mul_of_nonneg_right hextra2 q0
 have := mul_nonneg hbad0 (by omega : (0:ℤ) ≤ q - 1)
 have := mul_nonneg hextra0 q0
 rcases hd with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
   rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
   rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, hd0⟩ | ⟨hd0, ⟨hq4, rfl⟩ | ⟨rfl, ⟨rfl | ⟨rfl, rfl⟩⟩⟩⟩⟩ <;>
   (try simp only [max_def]) <;> (try split_ifs) <;> linarith
private theorem largeCount_le_three : largeCount x α β θ ≤ 3 := by
 unfold largeCount
 split_ifs <;> omega
private theorem badCount_le_largeCount : badCount x α β θ ≤ largeCount x α β θ := by
 unfold badCount largeCount
 split_ifs <;> first | omega | (exfalso; tauto)
private theorem extraCount_le_largeCount : extraCount x α β θ ≤ largeCount x α β θ := by
 unfold extraCount largeCount
 split_ifs <;> first | omega | (exfalso; tauto)
private theorem extraCount_eq_zero_of_ndt0_eq_zero (hd : ndt0 x α β = 0) : extraCount x α β θ = 0 := by
 unfold extraCount
 split_ifs with h1 h2 h3 <;> first | omega | (exfalso; omega)
private theorem extraCount_eq_zero_of_bl_ne_two (hb : #(BLs θ α β) ≠ 2) : extraCount x α β θ = 0 := by
 unfold extraCount
 split_ifs with h1 h2 h3 <;> first | omega | (exfalso; tauto)
private theorem nrr0_le_one (hx : Function.Injective x) (hR0 : ¬ R0 θ α β) : nrr0 x α β θ ≤ 1 := by
 classical
 by_contra h
 push Not at h
 obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.mp h
 simp only [nrr0, mem_filter, mem_univ, true_and] at hk hl
 rw [rr_tab] at hk hl
 apply hR0
 have hτ : (x 0 + x 1 + x 2 + x 3 - x k) ≠ (x 0 + x 1 + x 2 + x 3 - x l) := by
   intro hτ
   apply hkl
   apply hx
   linear_combination -hτ
 have hrrβ : rr θ.1 θ.2 β = 0 := by
   have hmul : ((x 0 + x 1 + x 2 + x 3 - x k) -
       (x 0 + x 1 + x 2 + x 3 - x l)) * rr θ.1 θ.2 β = 0 := by
     linear_combination hk - hl
   exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hτ)
 constructor
 · rw [hrrβ] at hk
   simpa using hk
 · exact hrrβ
private theorem ncross_le_ndt0 : ncross x α β θ ≤ ndt0 x α β := by
 unfold ncross ndt0
 apply card_le_card
 intro k hk
 simp only [mem_filter, mem_univ, true_and] at hk ⊢
 exact hk.1
private theorem ndt0_le_ncross_add_nrr0 : ndt0 x α β ≤ ncross x α β θ + nrr0 x α β θ := by
 classical
 unfold ndt0 ncross nrr0
 refine (card_le_card ?_).trans (card_union_le _ _)
 intro k hk
 simp only [mem_filter, mem_univ, true_and, mem_union] at hk ⊢
 by_cases hrr : rr θ.1 θ.2 (tab x α β k) = 0
 · exact Or.inr hrr
 · exact Or.inl ⟨hk, hrr⟩
private theorem largeCount_eq_zero_of_nrr0_pos (hx : Function.Injective x)
   (hR0 : ¬ R0 θ α β) (hr : 0 < nrr0 x α β θ) :
   largeCount x α β θ = 0 := by
 classical
 obtain ⟨k, hk⟩ := card_pos.mp hr
 simp only [nrr0, mem_filter, mem_univ, true_and] at hk
 have h0 := no_large_of_rr_tab_zero hx hR0 hk
   (m := 0) (n := 1) (r := 2) (s := 3) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)
 have h1 := no_large_of_rr_tab_zero hx hR0 hk
   (m := 0) (n := 2) (r := 1) (s := 3) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)
 have h2 := no_large_of_rr_tab_zero hx hR0 hk
   (m := 0) (n := 3) (r := 1) (s := 2) (by decide) (by decide) (by decide)
   (by decide) (by decide) (by decide)
 unfold largeCount
 rw [if_neg h0, if_neg h1, if_neg h2]
private theorem largeCount_le_one_of_no_coll (hx : Function.Injective x) (hR0 : ¬ R0 θ α β)
   (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3)
   (h2 : x 0 + x 3 ≠ x 1 + x 2) :
   largeCount x α β θ ≤ 1 := by
 classical
 have hδ01 : pDeltaPar x 0 1 2 3 ≠ pDeltaPar x 0 2 1 3 := by
   intro hδ
   exact h2 ((delta01_eq_iff hx h0 h1).mp hδ)
 have hδ02 : pDeltaPar x 0 1 2 3 ≠ pDeltaPar x 0 3 1 2 := by
   intro hδ
   exact h1 ((delta02_eq_iff hx h0 h2).mp hδ)
 have hδ12 : pDeltaPar x 0 2 1 3 ≠ pDeltaPar x 0 3 1 2 := by
   intro hδ
   exact h0 ((delta12_eq_iff hx h1 h2).mp hδ)
 have hnot01 := not_large_of_delta_ne hR0 h0 h1 hδ01
 have hnot02 := not_large_of_delta_ne hR0 h0 h2 hδ02
 have hnot12 := not_large_of_delta_ne hR0 h1 h2 hδ12
 unfold largeCount
 split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)
private theorem not_large_coll_and_noncoll (hR0 : ¬ R0 θ α β) {m n r s m' n' r' s' : Fin 4}
   (hcol : x m + x n = x r + x s) (hcol' : x m' + x n' ≠ x r' + x s') :
   ¬ (rr θ.1 θ.2 (pE x α β m n r s) = 0 ∧ rr θ.1 θ.2 (pE x α β m' n' r' s') = 0) := by
 rintro ⟨h1, h2⟩
 rw [large_iff_of_coll hcol] at h1
 rw [large_iff_of_noncoll hcol'] at h2
 apply hR0
 constructor
 · rw [h1] at h2
   simpa using h2
 · exact h1
private theorem largeCount_le_two_of_coll0 (hR0 : ¬ R0 θ α β)
   (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3)
   (h2 : x 0 + x 3 ≠ x 1 + x 2) :
   largeCount x α β θ ≤ 2 := by
 classical
 have hnot1 := not_large_coll_and_noncoll hR0 h0 h1
 have hnot2 := not_large_coll_and_noncoll hR0 h0 h2
 unfold largeCount
 split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)
private theorem largeCount_le_two_of_coll1 (hR0 : ¬ R0 θ α β)
   (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3)
   (h2 : x 0 + x 3 ≠ x 1 + x 2) :
   largeCount x α β θ ≤ 2 := by
 classical
 have hnot0 := not_large_coll_and_noncoll hR0 h1 h0
 have hnot2 := not_large_coll_and_noncoll hR0 h1 h2
 unfold largeCount
 split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)
private theorem largeCount_le_two_of_coll2 (hR0 : ¬ R0 θ α β)
   (h0 : x 0 + x 1 ≠ x 2 + x 3) (h1 : x 0 + x 2 ≠ x 1 + x 3)
   (h2 : x 0 + x 3 = x 1 + x 2) :
   largeCount x α β θ ≤ 2 := by
 classical
 have hnot0 := not_large_coll_and_noncoll hR0 h2 h0
 have hnot1 := not_large_coll_and_noncoll hR0 h2 h1
 unfold largeCount
 split_ifs with g0 g1 g2 <;> first | omega | (exfalso; tauto)
private theorem largeCount_eq_zero_or_three_of_all_coll
   (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3)
   (h2 : x 0 + x 3 = x 1 + x 2) :
   largeCount x α β θ = 0 ∨ largeCount x α β θ = 3 := by
 classical
 by_cases hrrβ : rr θ.1 θ.2 β = 0
 · right
   unfold largeCount
   rw [if_pos ((large_iff_of_coll h0).mpr hrrβ), if_pos ((large_iff_of_coll h1).mpr hrrβ),
     if_pos ((large_iff_of_coll h2).mpr hrrβ)]
 · left
   unfold largeCount
   rw [if_neg (fun h => hrrβ ((large_iff_of_coll h0).mp h)),
     if_neg (fun h => hrrβ ((large_iff_of_coll h1).mp h)),
     if_neg (fun h => hrrβ ((large_iff_of_coll h2).mp h))]
private theorem pE_of_coll {m n r s : Fin 4} (hcol : x m + x n = x r + x s) : pE x α β m n r s = β := by
 unfold pE pDA pDB
 rw [if_pos hcol, if_pos hcol]
 simp
private theorem badCount_eq_zero_of_all_coll (h0 : x 0 + x 1 = x 2 + x 3) (h1 : x 0 + x 2 = x 1 + x 3)
   (h2 : x 0 + x 3 = x 1 + x 2)
   (hA : Ac θ β ≠ 0) (hB : Bc θ β ≠ 0) :
   badCount x α β θ = 0 := by
 classical
 unfold badCount
 rw [pE_of_coll h0, pE_of_coll h1, pE_of_coll h2]
 split_ifs with g0 g1 g2 <;> first | rfl | (exfalso; tauto)
private theorem coll_of_coll_coll' (hx : Function.Injective x)
   (h0 : x 0 + x 1 = x 2 + x 3) (h2 : x 0 + x 3 = x 1 + x 2) :
   x 0 + x 2 = x 1 + x 3 := by
 have h2' : (2 : F) = 0 := by
   have hmul : (2 : F) * (x 1 - x 3) = 0 := by
     linear_combination h0 - h2
   exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hx.ne (by decide)))
 linear_combination h0 + (x 2 - x 1) * h2'
private theorem coll_of_coll_coll'' (hx : Function.Injective x)
   (h1 : x 0 + x 2 = x 1 + x 3) (h2 : x 0 + x 3 = x 1 + x 2) :
   x 0 + x 1 = x 2 + x 3 := by
 have h2' : (2 : F) = 0 := by
   have hmul : (2 : F) * (x 2 - x 3) = 0 := by
     linear_combination h1 - h2
   exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hx.ne (by decide)))
 linear_combination h1 + (x 1 - x 2) * h2'
private def perThetaLoss (x α β : Fin 4 → F) (θ : F × F) : ℤ :=
 if ndt0 x α β = 0 ∧ x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
     x 0 + x 3 = x 1 + x 2 ∧ largeCount x α β θ = 3 ∧
     Fintype.card F ≠ 4 then
   (Fintype.card F : ℤ) + 3
 else if ndt0 x α β = 0 ∧ x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
     x 0 + x 3 = x 1 + x 2 ∧ largeCount x α β θ = 3 ∧
     Fintype.card F = 4 ∧ (Ac θ β = 0 ∨ Bc θ β = 0) then
   5
 else if ((x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧ x 0 + x 3 ≠ x 1 + x 2) ∨
     (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 ≠ x 1 + x 2) ∨
     (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧
       x 0 + x 3 = x 1 + x 2)) ∧ largeCount x α β θ = 2 then
   max 0 (9 - (Fintype.card F : ℤ))
 else
   0
private theorem per_theta_ge (hx : Function.Injective x) (hInd : Ind α β)
   (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   (hR0 : ¬ R0 θ α β) (hEmp : ∀ k : Fin 4, ¬ Emp θ.1 θ.2 (tab x α β k))
   (hq4C : qF = 4 → ndt0 x α β = 0 → #(BLs θ α β) ≤ 1)
   (hq4B1 : qF = 4 → ndt0 x α β = 1 → ncross x α β θ = 0 →
     nrr0 x α β θ = 1 → #(BLs θ α β) ≤ 1)
   (hq4B2 : qF = 4 → ndt0 x α β = 1 → x 0 + x 1 = x 2 + x 3 → x 0 + x 2 = x 1 + x 3 →
     x 0 + x 3 = x 1 + x 2 → rr θ.1 θ.2 β = 0 → #(BLs θ α β) ≤ 1) :
   (#(goodUnion x α β θ) : ℤ) ≥ 6 * (qF : ℤ) ^ 2 - 17 * qF + 11 -
       perThetaLoss x α β θ := by
 classical
 obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
 have hb2 : #(BLs θ α β) ≤ 2 := card_BLs_le hx hInd hkdt
 have hS1 := sum_Ev_lb hx hInd hq hEmp
 have hN3 := starSet_card_le' hx hInd hb2 hq hEmp
 have hIsum := Isum_le hx hInd hR0 hndt hq
 have hdef := deficit_eq hx hb2
 have hcd := ncross_le_ndt0 (x := x) (α := α) (β := β) (θ := θ)
 have hdcr := ndt0_le_ncross_add_nrr0 (x := x) (α := α) (β := β) (θ := θ)
 have hr1 := nrr0_le_one hx hR0
 have hL3 := largeCount_le_three (x := x) (α := α) (β := β) (θ := θ)
 have hbL := badCount_le_largeCount (x := x) (α := α) (β := β) (θ := θ)
 have heL := extraCount_le_largeCount (x := x) (α := α) (β := β) (θ := θ)
 have hLr : nrr0 x α β θ = 0 ∨ largeCount x α β θ = 0 :=
   (Nat.eq_zero_or_pos _).imp_right (largeCount_eq_zero_of_nrr0_pos hx hR0)
 have he1 : (extraCount x α β θ : ℤ) ≤ ndt0 x α β * largeCount x α β θ := by
   rcases Nat.eq_zero_or_pos (ndt0 x α β) with h | h
   · simp [extraCount_eq_zero_of_ndt0_eq_zero (θ := θ) h, h]
   · push_cast; nlinarith
 have he2 : (extraCount x α β θ : ℤ) ≤ ((#(BLs θ α β) : ℤ) - 1) ^ 2 * largeCount x α β θ := by
   by_cases h : #(BLs θ α β) = 2
   · simp only [h]; push_cast; linarith
   · simp [extraCount_eq_zero_of_bl_ne_two (x := x) (θ := θ) h]; positivity
 have hP : (largeCount x α β θ = 3 → x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
     x 0 + x 3 = x 1 + x 2) ∧ (largeCount x α β θ = 2 →
     (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧ x 0 + x 3 ≠ x 1 + x 2) ∨
     (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 ≠ x 1 + x 2) ∨
     (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧ x 0 + x 3 = x 1 + x 2)) := by
   by_cases h0 : x 0 + x 1 = x 2 + x 3 <;> by_cases h1 : x 0 + x 2 = x 1 + x 3 <;>
     by_cases h2 : x 0 + x 3 = x 1 + x 2
   · have := largeCount_eq_zero_or_three_of_all_coll (θ := θ) (α := α) (β := β) h0 h1 h2
     exact ⟨fun _ => ⟨h0, h1, h2⟩, fun h => by omega⟩
   · exact absurd (coll_of_coll_coll hx h0 h1) h2
   · exact absurd (coll_of_coll_coll' hx h0 h2) h1
   · have := largeCount_le_two_of_coll0 (θ := θ) (α := α) hR0 h0 h1 h2
     exact ⟨fun h => by omega, fun _ => .inl ⟨h0, h1, h2⟩⟩
   · exact absurd (coll_of_coll_coll'' hx h1 h2) h0
   · have := largeCount_le_two_of_coll1 (θ := θ) (α := α) hR0 h0 h1 h2
     exact ⟨fun h => by omega, fun _ => .inr (.inl ⟨h0, h1, h2⟩)⟩
   · have := largeCount_le_two_of_coll2 (θ := θ) (α := α) hR0 h0 h1 h2
     exact ⟨fun h => by omega, fun _ => .inr (.inr ⟨h0, h1, h2⟩)⟩
   · have := largeCount_le_one_of_no_coll (θ := θ) (α := α) hx hR0 h0 h1 h2
     exact ⟨fun h => by omega, fun h => by omega⟩
 have hB2 : qF = 4 → ndt0 x α β = 1 → largeCount x α β θ = 3 → #(BLs θ α β) ≤ 1 := by
   intro hq4 hd1 hL
   obtain ⟨h0, h1, h2⟩ := hP.1 hL
   refine hq4B2 hq4 hd1 h0 h1 h2 ((large_iff_of_coll (α := α) h0).mp (by_contra fun h => ?_))
   unfold largeCount at hL
   rw [if_neg h] at hL
   split_ifs at hL <;> omega
 have hcase : perThetaLoss x α β θ = 0 ∧ (largeCount x α β θ = 0 ∨ largeCount x α β θ = 1) ∨
     largeCount x α β θ = 2 ∧ perThetaLoss x α β θ = max 0 (9 - (qF : ℤ)) ∨
     largeCount x α β θ = 3 ∧ (perThetaLoss x α β θ = 0 ∧ 1 ≤ ndt0 x α β ∨ ndt0 x α β = 0 ∧
       (5 ≤ qF ∧ perThetaLoss x α β θ = qF + 3 ∨
         qF = 4 ∧ (perThetaLoss x α β θ = 5 ∨
           badCount x α β θ = 0 ∧ perThetaLoss x α β θ = 0))) := by
   unfold perThetaLoss
   split_ifs with c1 c2 c3
   · exact .inr (.inr ⟨c1.2.2.2.2.1, .inr ⟨c1.1, .inl ⟨by omega, rfl⟩⟩⟩)
   · exact .inr (.inr ⟨c2.2.2.2.2.1, .inr ⟨c2.1, .inr ⟨c2.2.2.2.2.2.1, .inl rfl⟩⟩⟩)
   · exact .inr (.inl ⟨c3.2, rfl⟩)
   · rcases (by omega : largeCount x α β θ ≤ 1 ∨ largeCount x α β θ = 2 ∨
       largeCount x α β θ = 3) with h | h | h
     · exact .inl ⟨rfl, by omega⟩
     · exact absurd ⟨hP.2 h, h⟩ c3
     · obtain ⟨h0, h1, h2⟩ := hP.1 h
       refine .inr (.inr ⟨h, ?_⟩)
       by_cases hd : ndt0 x α β = 0
       · have hq4 : qF = 4 := by_contra fun hq4 => c1 ⟨hd, h0, h1, h2, h, hq4⟩
         have hab : ¬ (Ac θ β = 0 ∨ Bc θ β = 0) := fun hab => c2 ⟨hd, h0, h1, h2, h, hq4, hab⟩
         push_neg at hab
         exact .inr ⟨hd, .inr ⟨hq4, .inr ⟨badCount_eq_zero_of_all_coll h0 h1 h2 hab.1 hab.2, rfl⟩⟩⟩
       · exact .inl ⟨rfl, by omega⟩
 have := pta (q := qF) (d := ndt0 x α β) (c := ncross x α β θ) (r := nrr0 x α β θ)
   (b := #(BLs θ α β)) (L := largeCount x α β θ) (bad := badCount x α β θ)
   (extra := extraCount x α β θ) (loss := perThetaLoss x α β θ) (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
   (by omega) (by omega) he1 he2 (by omega) ?_ ?_ (by push_cast; omega)
 · linarith only [this, hS1, hN3, hIsum, hdef]
 · rcases (by omega : ndt0 x α β = 0 ∨ ndt0 x α β = 1 ∨ ndt0 x α β = 2) with h | h | h <;>
     simp only [h] <;> push_cast <;> omega
 · rcases (by omega : ndt0 x α β = 0 ∨ ndt0 x α β = 1 ∨ ndt0 x α β = 2) with h | h | h <;>
     simp only [h] <;> push_cast <;> omega
private theorem Ev_subset_goodUnion (hx : Function.Injective x) {m n : Fin 4} (hmn : m ≠ n) :
   Ev x α β θ m n ⊆ goodUnion x α β θ := by
 rw [goodUnion_eq_biUnion]
 rcases hmn.lt_or_gt with h | h
 · exact subset_biUnion_of_mem (fun p : Fin 4 × Fin 4 => Ev x α β θ p.1 p.2) (x := (m, n)) (by simp [pairs4, h])
 · rw [Ev_symm]; exact subset_biUnion_of_mem (fun p : Fin 4 × Fin 4 => Ev x α β θ p.1 p.2) (x := (n, m)) (by simp [pairs4, h])
private theorem goodUnion_card_ge_of_R0 (hx : Function.Injective x)
   (hInd : Ind α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   (hR0 : R0 θ α β) :
   (#(goodUnion x α β θ) : ℤ) ≥ (qF : ℤ) ^ 2 := by
 obtain ⟨m, n, hmn, hmdt, hndt'⟩ := exists_two_dt_ne hndt
 have hz : ∀ k : Fin 4, dt (tab x α β k) ≠ 0 →
     (qF : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β k)) := by
   intro k hkdt
   have hrr : rr θ.1 θ.2 (tab x α β k) = 0 := by
     rw [rr_tab, hR0.1, hR0.2]
     ring
   have hEmp : ¬ Emp θ.1 θ.2 (tab x α β k) := by
     intro hEmp
     obtain ⟨h1, h2, h3⟩ := hEmp
     have hdt : dt (tab x α β k) = 0 := by
       have h := dt_eq θ.1 θ.2 (tab x α β k)
       rw [h3] at h
       have h1' : (tab x α β k) 2 + θ.1 * (tab x α β k) 3 = 0 := h1
       have h2' : (tab x α β k) 1 + θ.2 * (tab x α β k) 3 = 0 := h2
       rw [h1', h2'] at h
       simpa using h.symm
     exact hkdt hdt
   have h := Zs_tab_lb (x := x) (θ := θ) hInd k
   rw [if_neg hEmp] at h
   have hcross : ¬ (dt (tab x α β k) = 0 ∧ rr θ.1 θ.2 (tab x α β k) ≠ 0) := fun hc => hkdt hc.1
   rw [if_neg hcross, if_pos hrr] at h
   exact_mod_cast h
 have hEv : (#(Ev x α β θ m n) : ℤ) ≥ (qF : ℤ) ^ 2 := by
   rw [card_Ev hx hmn]
   push_cast
   have hm := hz m hmdt
   have hn := hz n hndt'
   nlinarith [mul_le_mul hm hn (by positivity : (0 : ℤ) ≤ qF)
     (by positivity : (0 : ℤ) ≤ #(Zs θ.1 θ.2 (tab x α β m)))]
 have hsub := card_le_card (Ev_subset_goodUnion (α := α) (β := β) (θ := θ) hx hmn)
 have hsub' : (#(Ev x α β θ m n) : ℤ) ≤ #(goodUnion x α β θ) := by
   exact_mod_cast hsub
 linarith
private theorem pairs_lb {z : Fin 4 → ℤ} {k l : Fin 4} {a c : ℤ} (hlk : l ≠ k) (hk : z k = 0)
   (ha : 0 ≤ a) (hac : a ≤ c) (hz : ∀ m, m ≠ k → a ≤ z m) (hl : c ≤ z l) :
   2 * c * a + a ^ 2 ≤ z 1 * z 0 + z 2 * z 0 + z 3 * z 0 + z 2 * z 1 + z 3 * z 1 + z 3 * z 2 := by
 have h0 := hz 0; have h1 := hz 1; have h2 := hz 2; have h3 := hz 3
 fin_cases k <;> fin_cases l <;> simp at * <;> rw [hk] <;> nlinarith
private theorem goodUnion_card_ge_of_emp (hx : Function.Injective x)
   (hInd : Ind α β) (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   (hR0 : ¬ R0 θ α β) {k : Fin 4} (hk : Emp θ.1 θ.2 (tab x α β k)) :
   (#(goodUnion x α β θ) : ℤ) ≥ 3 * ((qF : ℤ) - 1) ^ 2 - 6 ∧
   (ndt0 x α β = 2 → (#(goodUnion x α β θ) : ℤ) ≥ 5 * (qF : ℤ) ^ 2 -
       8 * qF - 3) := by
 classical
 have hb0 : #(BLs θ α β) = 0 := by
   have := card_le_card (BLs_subset_tab (x := x) (α := α) (β := β) (θ := θ) k)
   rw [Zs_emp_card hInd hk] at this; omega
 have hdef := deficit_eq hx (by omega : #(BLs θ α β) ≤ 2)
 have hL0 : largeCount x α β θ = 0 :=
   largeCount_eq_zero_of_nrr0_pos hx hR0 (card_pos.2 ⟨k, by simp [hk.2.2]⟩)
 have hI := Isum_le hx hInd hR0 hndt hq
 have h1 := badCount_le_largeCount (x := x) (α := α) (β := β) (θ := θ)
 have h2 := extraCount_le_largeCount (x := x) (α := α) (β := β) (θ := θ)
 rw [hL0, Nat.le_zero] at h1 h2
 rw [hb0, hL0, h1, h2] at hI
 have hN3 := card_starSet_le (θ := θ) hx (by omega : #(BLs θ α β) ≤ 2)
 have hc := fun m => card_centre_le (θ := θ) hx hInd m
 simp only [hb0, mul_zero, zero_mul, nonpos_iff_eq_zero] at hc
 simp only [Fin.sum_univ_four, hc, add_zero, nonpos_iff_eq_zero] at hN3
 rw [hN3, hb0] at hdef
 push_cast at hI hdef
 have hz : ∀ l, l ≠ k → ((qF : ℤ) - 1 ≤ #(Zs θ.1 θ.2 (tab x α β l))) ∧
     (dt (tab x α β l) = 0 → 2 * (qF : ℤ) - 1 ≤ #(Zs θ.1 θ.2 (tab x α β l))) := by
   intro l hl
   have h := Zs_tab_lb (x := x) (θ := θ) hInd l
   have hrr : rr θ.1 θ.2 (tab x α β l) ≠ 0 := fun hrr => by
     have := nrr0_le_one hx hR0
     have : ({k, l} : Finset (Fin 4)) ⊆ univ.filter fun j => rr θ.1 θ.2 (tab x α β j) = 0 := by
       intro j hj; simp only [mem_insert, mem_singleton] at hj; rcases hj with rfl | rfl <;> simp [hk.2.2, hrr]
     have := card_le_card this; rw [card_pair (Ne.symm hl)] at this; unfold nrr0 at *; omega
   rw [if_neg fun hE => emp_unique hx hInd (Ne.symm hl) hk hE] at h
   by_cases h1 : dt (tab x α β l) = 0
   · rw [if_pos ⟨h1, hrr⟩] at h; exact ⟨by omega, fun _ => by omega⟩
   · rw [if_neg fun h' => h1 h'.1, if_neg hrr] at h; exact ⟨by omega, fun h' => absurd h' h1⟩
 have hS : ∀ l c, l ≠ k → (qF : ℤ) - 1 ≤ c → c ≤ #(Zs θ.1 θ.2 (tab x α β l)) →
     2 * c * ((qF : ℤ) - 1) + ((qF : ℤ) - 1) ^ 2 ≤
       ∑ p ∈ pairs4, (#(Ev x α β θ p.1 p.2) : ℤ) := fun l c hl h1 h2 => by
   rw [sum_pairs4]; simp only [card_Ev hx (by decide : (0 : Fin 4) ≠ 1), card_Ev hx (by decide : (0 : Fin 4) ≠ 2),
     card_Ev hx (by decide : (0 : Fin 4) ≠ 3), card_Ev hx (by decide : (1 : Fin 4) ≠ 2),
     card_Ev hx (by decide : (1 : Fin 4) ≠ 3), card_Ev hx (by decide : (2 : Fin 4) ≠ 3)]
   push_cast
   exact pairs_lb (z := fun m => (#(Zs θ.1 θ.2 (tab x α β m)) : ℤ)) hl (by simp [Zs_emp_card hInd hk])
     (by omega) h1 (fun m hm => (hz m hm).1) h2
 obtain ⟨l, hl⟩ := exists_ne k
 refine ⟨by nlinarith [hS l _ hl le_rfl (hz l hl).1], fun hd2 => ?_⟩
 obtain ⟨l, hl, hldt⟩ : ∃ l : Fin 4, l ≠ k ∧ dt (tab x α β l) = 0 := by
   by_contra hcon
   push Not at hcon
   have : (univ.filter fun j : Fin 4 => dt (tab x α β j) = 0) ⊆ {k} := fun j hj => by
     by_contra hjk; exact hcon j (by simpa using hjk) (by simpa using hj)
   have := card_le_card this; unfold ndt0 at hd2; simp at this; omega
 nlinarith [hS l _ hl (by omega) ((hz l hl).2 hldt)]
private theorem all_coll_of_card_four (hx : Function.Injective x) (hqq : qF = 4) :
   x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 = x 1 + x 2 := by
 classical
 have h2 : (2 : F) = 0 := by
   obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
   rw [hqq] at hcard
   have hn : 1 ≤ (n : ℕ) := n.2
   have hp_le : p ≤ 4 := by
     calc p = p ^ 1 := by ring
     _ ≤ p ^ (n : ℕ) := Nat.pow_le_pow_right hp.pos hn
     _ = 4 := hcard.symm
   have hp2 : p = 2 := by
     have hp2le : 2 ≤ p := hp.two_le
     interval_cases p
     · rfl
     · exfalso
       have hdvd : 3 ∣ (3 : ℕ) ^ (n : ℕ) := dvd_pow_self 3 (by omega)
       rw [← hcard] at hdvd
       norm_num at hdvd
     · exact absurd hp (by norm_num)
   rw [hp2] at hchar
   exact CharP.cast_eq_zero F 2
 have hbij : Function.Bijective x :=
   (Fintype.bijective_iff_injective_and_card x).mpr ⟨hx, by simp [hqq]⟩
 have hS : x 0 + x 1 + x 2 + x 3 = 0 := by
   have hsum : ∑ i : Fin 4, x i = ∑ y : F, y := by
     exact Fintype.sum_bijective x hbij (fun i => x i) (fun y => y) (fun i => rfl)
   rw [Fin.sum_univ_four] at hsum
   rw [hsum]
   obtain ⟨a, ha0, ha1⟩ : ∃ a : F, a ≠ 0 ∧ a ≠ 1 := by
     by_contra hcon
     push Not at hcon
     have hsub : (univ : Finset F) ⊆ {0, 1} := by
       intro y _
       by_cases hy0 : y = 0
       · simp [hy0]
       · have : y = 1 := hcon y hy0
         simp [this]
     have hcard := card_le_card hsub
     simp [hqq] at hcard
   have hmul : a * (∑ y : F, y) = ∑ y : F, y := by
     rw [mul_sum]
     apply sum_bij (fun y _ => a * y)
     · intro y _
       exact mem_univ _
     · intro y _ z _ hyz
       exact mul_left_cancel₀ ha0 hyz
     · intro y _
       exact ⟨a⁻¹ * y, mem_univ _, by field_simp⟩
     · intro y _
       rfl
   have : (a - 1) * (∑ y : F, y) = 0 := by
     linear_combination hmul
   exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ha1)
 refine ⟨?_, ?_, ?_⟩
 · linear_combination -hS + (x 0 + x 1) * h2
 · linear_combination -hS + (x 0 + x 2) * h2
 · linear_combination -hS + (x 0 + x 3) * h2
private theorem perThetaLoss_nonneg : 0 ≤ perThetaLoss x α β θ := by
 unfold perThetaLoss
 split_ifs
 · have : (0 : ℤ) ≤ qF := by positivity
   omega
 · norm_num
 · exact le_max_left 0 _
 · norm_num
private theorem card_rr_zero_le_two_mul {E : Fin 4 → F} (hE : E ≠ 0) :
   #(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) ≤ 2 * qF := by
 have h := card_rr_zero E hE
 split_ifs at h <;> omega
private theorem sum_indicator_le {E : Fin 4 → F} (hE : E ≠ 0) {c : ℤ} (hc : 0 ≤ c) :
   (∑ θ : F × F, if rr θ.1 θ.2 E = 0 then c else 0) ≤ 2 * qF * c := by
 classical
 rw [← sum_filter, sum_const, nsmul_eq_mul]
 have hcard := card_rr_zero_le_two_mul hE
 have hcard' : ((#(univ.filter fun θ : F × F => rr θ.1 θ.2 E = 0) : ℕ) : ℤ) ≤
     2 * qF := by exact_mod_cast hcard
 nlinarith [mul_le_mul_of_nonneg_right hcard' hc]
private theorem rr_shared_coll0 (h0 : x 0 + x 1 = x 2 + x 3)
   (h1 : x 0 + x 2 ≠ x 1 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2)
   (hL : largeCount x α β θ = 2) :
   rr θ.1 θ.2 (pE x α β 0 2 1 3) = 0 := by
 classical
 by_cases hR0 : R0 θ α β
 · rw [rr_pE, hR0.1, hR0.2]
   ring
 · have hnot1 := not_large_coll_and_noncoll hR0 h0 h1
   have hnot2 := not_large_coll_and_noncoll hR0 h0 h2
   by_contra hnot
   unfold largeCount at hL
   rw [if_neg hnot] at hL
   split_ifs at hL with g0 g2 <;> first | omega | (exfalso; tauto)
private theorem rr_shared_coll1 (h0 : x 0 + x 1 ≠ x 2 + x 3)
   (h1 : x 0 + x 2 = x 1 + x 3) (h2 : x 0 + x 3 ≠ x 1 + x 2)
   (hL : largeCount x α β θ = 2) :
   rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
 classical
 by_cases hR0 : R0 θ α β
 · rw [rr_pE, hR0.1, hR0.2]
   ring
 · have hnot0 := not_large_coll_and_noncoll hR0 h1 h0
   have hnot2 := not_large_coll_and_noncoll hR0 h1 h2
   by_contra hnot
   unfold largeCount at hL
   rw [if_neg hnot] at hL
   split_ifs at hL with g1 g2 <;> first | omega | (exfalso; tauto)
private theorem rr_shared_coll2 (h0 : x 0 + x 1 ≠ x 2 + x 3)
   (h1 : x 0 + x 2 ≠ x 1 + x 3) (h2 : x 0 + x 3 = x 1 + x 2)
   (hL : largeCount x α β θ = 2) :
   rr θ.1 θ.2 (pE x α β 0 1 2 3) = 0 := by
 classical
 by_cases hR0 : R0 θ α β
 · rw [rr_pE, hR0.1, hR0.2]
   ring
 · have hnot0 := not_large_coll_and_noncoll hR0 h2 h0
   have hnot1 := not_large_coll_and_noncoll hR0 h2 h1
   by_contra hnot
   unfold largeCount at hL
   rw [if_neg hnot] at hL
   split_ifs at hL with g1 g2 <;> first | omega | (exfalso; tauto)
private theorem sum_perThetaLoss_le (hx : Function.Injective x) (hInd : Ind α β) (hq : 4 ≤ qF) :
   (∑ θ : F × F, perThetaLoss x α β θ) ≤ if (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
           x 0 + x 3 = x 1 + x 2) ∧ ndt0 x α β = 0 ∧
         qF ≠ 4 then
       2 * (qF : ℤ) * ((qF : ℤ) + 3)
     else if (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧
           x 0 + x 3 = x 1 + x 2) ∧ ndt0 x α β = 0 ∧
         qF = 4 then
       40
     else if (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧ x 0 + x 3 ≠ x 1 + x 2) ∨
         (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 ≠ x 1 + x 2) ∨
         (x 0 + x 1 ≠ x 2 + x 3 ∧ x 0 + x 2 ≠ x 1 + x 3 ∧ x 0 + x 3 = x 1 + x 2) then
       2 * (qF : ℤ) * max 0 (9 - (qF : ℤ))
     else
       0 := by
 classical
 have key : ∀ {E : Fin 4 → F} {c : ℤ}, E ≠ 0 → 0 ≤ c → (∀ θ : F × F,
     perThetaLoss x α β θ ≤ if rr θ.1 θ.2 E = 0 then c else 0) →
     ∑ θ : F × F, perThetaLoss x α β θ ≤ 2 * qF * c :=
   fun hE hc h => (sum_le_sum fun θ _ => h θ).trans (sum_indicator_le hE hc)
 have hm : (0 : ℤ) ≤ max 0 (9 - (qF : ℤ)) := le_max_left _ _
 have hL : ∀ θ : F × F, (x 0 + x 1 = x 2 + x 3 ∧ x 0 + x 2 = x 1 + x 3 ∧ x 0 + x 3 = x 1 + x 2) →
     largeCount x α β θ ≠ 0 → rr θ.1 θ.2 β = 0 := fun θ ⟨h0, h1, h2⟩ h => by
   unfold largeCount at h
   simp only [pE_of_coll h0, pE_of_coll h1, pE_of_coll h2] at h
   by_contra h'; simp [h'] at h
 split_ifs with c1 c2 c3
 · refine (key hInd.ne_zero_right (by omega) fun θ => ?_)
   have h3 : largeCount x α β θ = 3 → rr θ.1 θ.2 β = 0 := fun h => hL θ c1.1 (by omega)
   have h2 : largeCount x α β θ = 2 → rr θ.1 θ.2 β = 0 := fun h => hL θ c1.1 (by omega)
   unfold perThetaLoss
   simp only [c1.1.1, c1.1.2.1, c1.1.2.2, c1.2.1, c1.2.2, ne_eq, not_false_eq_true, not_true_eq_false, and_false, false_and, and_true,
     true_and, or_false, false_or, ite_false, ite_true, and_self, not_and, imp_false]
   split_ifs with g g' <;> first | omega | exact absurd (h3 g) g' | exact absurd (h2 g) g' | exact absurd (h3 g.1) g'
 · refine (key hInd.ne_zero_right (by omega) fun θ => ?_).trans_eq (by rw [c2.2.2]; norm_num)
   have h3 : largeCount x α β θ = 3 → rr θ.1 θ.2 β = 0 := fun h => hL θ c2.1 (by omega)
   have h2 : largeCount x α β θ = 2 → rr θ.1 θ.2 β = 0 := fun h => hL θ c2.1 (by omega)
   unfold perThetaLoss
   simp only [c2.1.1, c2.1.2.1, c2.1.2.2, c2.2.1, c2.2.2, ne_eq, not_false_eq_true, not_true_eq_false, and_false, false_and, and_true,
     true_and, or_false, false_or, ite_false, ite_true, and_self, not_and, imp_false]
   split_ifs with g g' <;> first | omega | exact absurd (h3 g) g' | exact absurd (h2 g) g' | exact absurd (h3 g.1) g'
 · rcases c3 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
   · refine key (pE_ne hInd (x := x) (m := 0) (n := 2) (r := 1) (s := 3)) hm fun θ => ?_
     unfold perThetaLoss
     have := fun h => rr_shared_coll0 (θ := θ) (α := α) (β := β) h0 h1 h2 h
     simp only [h0, h1, h2, ne_eq, not_false_eq_true, not_true_eq_false, and_false, false_and, and_true,
     true_and, or_false, false_or, ite_false, ite_true, and_self, not_and, imp_false]
     split_ifs with g g' <;> first | omega | exact absurd (this g) g'
   · refine key (pE_ne hInd (x := x) (m := 0) (n := 1) (r := 2) (s := 3)) hm fun θ => ?_
     unfold perThetaLoss
     have := fun h => rr_shared_coll1 (θ := θ) (α := α) (β := β) h0 h1 h2 h
     simp only [h0, h1, h2, ne_eq, not_false_eq_true, not_true_eq_false, and_false, false_and, and_true,
     true_and, or_false, false_or, ite_false, ite_true, and_self, not_and, imp_false]
     split_ifs with g g' <;> first | omega | exact absurd (this g) g'
   · refine key (pE_ne hInd (x := x) (m := 0) (n := 1) (r := 2) (s := 3)) hm fun θ => ?_
     unfold perThetaLoss
     have := fun h => rr_shared_coll2 (θ := θ) (α := α) (β := β) h0 h1 h2 h
     simp only [h0, h1, h2, ne_eq, not_false_eq_true, not_true_eq_false, and_false, false_and, and_true,
     true_and, or_false, false_or, ite_false, ite_true, and_self, not_and, imp_false]
     split_ifs with g g' <;> first | omega | exact absurd (this g) g'
 · refine sum_nonpos fun θ _ => ?_
   unfold perThetaLoss
   split_ifs with g1 g2 g3
   · exact absurd ⟨⟨g1.2.1, g1.2.2.1, g1.2.2.2.1⟩, g1.1, g1.2.2.2.2.2⟩ c1
   · exact absurd ⟨⟨g2.2.1, g2.2.2.1, g2.2.2.2.1⟩, g2.1, g2.2.2.2.2.2.1⟩ c2
   · exact absurd g3.1 c3
   · rfl
private theorem assembly_arith (q d emploss exc : ℤ) (hq : 4 ≤ q) (hd : d = 0 ∨ d = 1 ∨ d = 2)
   (hemp : emploss = if d = 2 then max 0 (q ^ 2 - 9 * q + 14)
     else max 0 (3 * q ^ 2 - 11 * q + 14))
   (hexc : exc ≤ 0 ∨ (d = 0 ∧ q = 4 ∧ exc ≤ 40) ∨ (d = 0 ∧ q ≠ 4 ∧ exc ≤ 2 * q * (q + 3)) ∨
     (q ≠ 4 ∧ exc ≤ 2 * q * max 0 (9 - q))) :
   q ^ 2 * (6 * q ^ 2 - 17 * q + 11) -
     (2 * ((6 * q ^ 2 - 17 * q + 11) - q ^ 2) + d * emploss + exc) ≥
     6 * q ^ 4 - 22 * q ^ 3 + 28 * q ^ 2 - 11 * q := by
 have hmax1 : max 0 (3 * q ^ 2 - 11 * q + 14) ≤ 3 * q ^ 2 - 11 * q + 14 :=
   max_le (by nlinarith [hq, sq_nonneg (q - 4)]) le_rfl
 have hmax2 : max 0 (q ^ 2 - 9 * q + 14) ≤ q ^ 2 - 9 * q + 20 :=
   max_le (by nlinarith [hq, sq_nonneg (q - 4)]) (by omega)
 have hmax3 : 2 * q * max 0 (9 - q) ≤ 40 := by
   by_cases hq9 : q ≤ 9
   · have h : max 0 (9 - q) = 9 - q := max_eq_right (by omega)
     rw [h]
     by_cases hq4 : q = 4
     · rw [hq4]; norm_num
     · nlinarith [mul_nonneg (show (0:ℤ) ≤ q - 4 by omega) (show (0:ℤ) ≤ q - 5 by omega)]
   · have h : max 0 (9 - q) = 0 := max_eq_left (by omega)
     rw [h]
     norm_num
 suffices h : 0 ≤ 5 * q ^ 3 - 27 * q ^ 2 + 45 * q - 22 - d * emploss - exc by
   linarith only [h]
 by_cases hq4eq : q = 4
 · subst hq4eq
   rcases hd with rfl | rfl | rfl <;> rcases hexc with
     hexc | ⟨hd0, -, hexc⟩ | ⟨hd0, hq4, hexc⟩ | ⟨hq4, hexc⟩ <;>
     rw [hemp] <;> norm_num at * <;> omega
 · have hq5 : 5 ≤ q := by omega
   rcases hd with rfl | rfl | rfl <;> rcases hexc with
     hexc | ⟨hd0, hq4, hexc⟩ | ⟨hd0, hq4, hexc⟩ | ⟨hq4, hexc⟩ <;>
     rw [hemp] <;> split_ifs <;>
     nlinarith [hq5, hexc, hmax1, hmax2, hmax3, sq_nonneg (q - 5),
       mul_nonneg (show (0:ℤ) ≤ q - 5 by omega) (sq_nonneg (q - 5)),
       mul_nonneg (show (0:ℤ) ≤ q by omega) (sq_nonneg (q - 5))]
private theorem assembly_BC (hx : Function.Injective x) (hInd : Ind α β)
   (hndt : ndt0 x α β ≤ 2) (hq : 4 ≤ qF)
   (hq4C : ∀ θ : F × F, qF = 4 → ndt0 x α β = 0 → #(BLs θ α β) ≤ 1)
   (hq4B1 : ∀ θ : F × F, qF = 4 → ndt0 x α β = 1 →
     ncross x α β θ = 0 → nrr0 x α β θ = 1 → #(BLs θ α β) ≤ 1)
   (hq4B2 : ∀ θ : F × F, qF = 4 → ndt0 x α β = 1 →
     x 0 + x 1 = x 2 + x 3 → x 0 + x 2 = x 1 + x 3 →
     x 0 + x 3 = x 1 + x 2 → rr θ.1 θ.2 β = 0 → #(BLs θ α β) ≤ 1) :
   Gq (qF) ≤ ∑ θ : F × F, #(goodUnion x α β θ) := by
 classical
 set q : ℤ := (qF : ℤ) with hqd
 have hq' : 4 ≤ q := by omega
 set T : ℤ := 6 * q ^ 2 - 17 * q + 11 with hTd
 set e : ℤ := if (ndt0 x α β : ℤ) = 2 then max 0 (q ^ 2 - 9 * q + 14)
   else max 0 (3 * q ^ 2 - 11 * q + 14) with he
 have he0 : 0 ≤ e := by rw [he]; split_ifs <;> exact le_max_left _ _
 have hT : 0 ≤ T - q ^ 2 := by nlinarith
 have key : ∀ (P : F × F → Prop) [DecidablePred P] (c : ℤ) (n : ℕ), 0 ≤ c →
     #(univ.filter P) ≤ n → ∑ θ : F × F, (if P θ then c else 0) ≤ n * c := fun P _ c n hc hn => by
   rw [← sum_filter, sum_const, nsmul_eq_mul]
   exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hc
 obtain ⟨k, -, -, hkdt, -⟩ := exists_two_dt_ne hndt
 have h1 := key _ _ _ hT (card_R0_le hx hInd hkdt)
 have h2 := key _ _ _ he0 (card_emp_le (x := x) hInd)
 have h3 : ∑ _θ : F × F, T = q ^ 2 * T := by
   rw [sum_const, card_univ, Fintype.card_prod, nsmul_eq_mul]; push_cast; ring
 have hsum := sum_le_sum fun θ (_ : θ ∈ univ) => show T - ((if R0 θ α β then T - q ^ 2 else 0) +
     (if ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k) then e else 0) + perThetaLoss x α β θ) ≤
     #(goodUnion x α β θ) by
   have hl := perThetaLoss_nonneg (x := x) (α := α) (β := β) (θ := θ)
   by_cases hR0 : R0 θ α β
   · have := goodUnion_card_ge_of_R0 hx hInd hndt hq hR0
     rw [if_pos hR0]; split_ifs <;> linarith
   by_cases hE : ∃ k : Fin 4, Emp θ.1 θ.2 (tab x α β k)
   · obtain ⟨k, hk⟩ := hE
     obtain ⟨h1, h2⟩ := goodUnion_card_ge_of_emp hx hInd hndt hq hR0 hk
     rw [if_neg hR0, if_pos ⟨k, hk⟩, he]
     split_ifs with hd
     · linarith [h2 (by exact_mod_cast hd), le_max_right (0 : ℤ) (q ^ 2 - 9 * q + 14)]
     · nlinarith [le_max_right (0 : ℤ) (3 * q ^ 2 - 11 * q + 14)]
   · rw [if_neg hR0, if_neg hE]
     linarith [per_theta_ge hx hInd hndt hq hR0 (fun k hk => hE ⟨k, hk⟩) (hq4C θ) (hq4B1 θ) (hq4B2 θ)]
 simp only [sum_sub_distrib, sum_add_distrib, h3] at hsum
 have hExc := sum_perThetaLoss_le hx hInd hq
 have := assembly_arith q (ndt0 x α β) e (∑ θ : F × F, perThetaLoss x α β θ) hq' (by omega) rfl (by
   split_ifs at hExc with c1 c2 c3
   · obtain ⟨-, hd, hq4⟩ := c1; exact .inr (.inr (.inl ⟨by simp [hd], by omega, hExc⟩))
   · obtain ⟨-, hd, hq4⟩ := c2; exact .inr (.inl ⟨by simp [hd], by omega, hExc⟩)
   · refine .inr (.inr (.inr ⟨fun h => ?_, hExc⟩))
     obtain ⟨h0, h1, h2⟩ := all_coll_of_card_four hx (by omega)
     rcases c3 with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact h (by assumption)
   · exact .inl hExc)
 have hG := Gq_cast hq
 rw [← hqd] at hG
 rw [hTd] at hsum h1
 push_cast at h1
 have : ((Gq (qF) : ℕ) : ℤ) ≤ ((∑ θ : F × F, #(goodUnion x α β θ) : ℕ) : ℤ) := by
   push_cast; linarith
 exact_mod_cast this
end S4
end FoldD1
