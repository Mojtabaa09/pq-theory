-- Gate53 r2 (Muse 4, on gate51 + gate50-fix base, r1 log fixes): InterPc2Exact, exact Lambda of interleaved pcCode 2 H,
-- all H, every radius. UNCOMPILED draft for Muse 1/Claude to compile as one
-- module; author has no Lean toolchain (compilation via Muse 1/Claude only).
-- Imports are exactly the four #4831 imports (Claude gate 51: the former 5th
-- import Mathlib.NumberTheory.LegendreSymbol.Complex is not in the build and
-- is REMOVED). The additive character is now constructed elementarily below
-- (IsPrimChar / exists_primitive): no AddChar API is used anywhere.
-- lambda_eq (centre reduction, #4831 pattern) is proved, not a placeholder:
-- grep count of the placeholder token in this file is 0 (see gate53-note.md).
-- r2: no LegendreSymbol import; every variable named with the lambda
-- symbol renamed (Lean 4 keyword); r1 errors (51, checkpoint600) fixed.
import ArkLib.Data.CodingTheory.Basic.ParityCheck
import ArkLib.Data.CodingTheory.ListDecodability
import ArkLib.Data.CodingTheory.InterleavedCode
import Mathlib.Tactic

namespace InterPc2Exact
open Finset Polynomial
variable {F ι : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  {t e : ℕ} {H : Fin 2 → Module.Dual F (ι → F)}
private abbrev Mat (F : Type) (t : ℕ) := Fin 2 → Fin t → F
private abbrev qC (F : Type) [Fintype F] : ℂ := Fintype.card F
private abbrev Qc (F : Type) [Fintype F] (t : ℕ) : ℂ := (Fintype.card F : ℂ) ^ t
private def det (a b : Fin 2 → F) : F := a 0 * b 1 - a 1 * b 0
private def perp (a : Fin 2 → F) : Fin 2 → F := ![-a 1, a 0]
private def col (H : Fin 2 → Module.Dual F (ι → F)) (i : ι) : Fin 2 → F := ![H 0 (Pi.single i 1), H 1 (Pi.single i 1)]
private def syn (H : Fin 2 → Module.Dual F (ι → F)) (D : ι → Fin t → F) : Mat F t := fun r k => H r (fun i => D i k)
private def wt (D : ι → Fin t → F) : ℕ := (univ.filter fun i => D i ≠ 0).card
private def Ncnt (H : Fin 2 → Module.Dual F (ι → F)) (e : ℕ) (S : Mat F t) : ℕ :=
  (univ.filter fun D => wt D ≤ e ∧ syn H D = S).card
private def dot {κ : Type} [Fintype κ] (x y : κ → F) : F := ∑ k, x k * y k
private def dotMat (U S : Mat F t) : F := ∑ r, dot (U r) (S r)
private def orth (a : Fin 2 → F) (U : Mat F t) : Prop := ∀ k, a 0 * U 0 k + a 1 * U 1 k = 0
private def gOf (H : Fin 2 → Module.Dual F (ι → F)) (u : Fin 2 → F) : ℕ := (univ.filter fun i => det (col H i) u = 0).card
private def zOf (H : Fin 2 → Module.Dual F (ι → F)) : ℕ := (univ.filter fun i => col H i = 0).card
private instance decidableOrth (a : Fin 2 → F) (U : Mat F t) : Decidable (orth a U) :=
  Fintype.decidableForallFintype
private def gU (H : Fin 2 → Module.Dual F (ι → F)) (U : Mat F t) : ℕ := (univ.filter fun i => orth (col H i) U).card
private def gSt (H : Fin 2 → Module.Dual F (ι → F)) (u : Fin 2 → F) : ℕ :=
  (univ.filter fun i => H 0 (Pi.single i 1) * u 1 = H 1 (Pi.single i 1) * u 0).card
private def zSt (H : Fin 2 → Module.Dual F (ι → F)) : ℕ :=
  (univ.filter fun i => H 0 (Pi.single i 1) = 0 ∧ H 1 (Pi.single i 1) = 0).card
private def Pg (Q : ℤ) (n e g : ℕ) : ℤ := ∑ a ∈ range (e + 1), ∑ b ∈ range (a + 1),
  (g.choose b : ℤ) * (Q - 1) ^ b * ((n - g).choose (a - b) : ℤ) * (-1 : ℤ) ^ (a - b)
private def PgC (F ι : Type) [Fintype F] [Fintype ι] (t e g : ℕ) : ℂ :=
  (Pg ((Fintype.card F : ℤ) ^ t) (Fintype.card ι) e g : ℂ)
private def Aprime (t e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℂ := ∑ a ∈ univ.filter (· ≠ 0), PgC F ι t e (gOf H a)
private def Adef (Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℤ := ∑ u ∈ univ.filter (· ≠ 0), Pg Q n e (gSt H u)
private def M0def (q Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℤ :=
  (q - 1) * Pg Q n e n + (Q - 1) * Adef Q n e H + (q - 1) * (Q - 1) * (Q - q) * Pg Q n e (zSt H)
private def M1def (q Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) (u : Fin 2 → F) : ℤ :=
  (q - 1) * Pg Q n e n - Adef Q n e H + (q - 1) * Q * Pg Q n e (gSt H u) + (q - 1) * (q - Q) * Pg Q n e (zSt H)
private def M2def (q Q : ℤ) (n e : ℕ) (H : Fin 2 → Module.Dual F (ι → F)) : ℤ :=
  (q - 1) * Pg Q n e n - Adef Q n e H + (q - 1) * q * Pg Q n e (zSt H)
private def Ddef (q Q : ℤ) : ℤ := (q - 1) * Q ^ 2
private def outer (a : Fin 2 → F) (w : Fin t → F) : Mat F t := fun r k => a r * w k
private def wOf (a : Fin 2 → F) (U : Mat F t) : Fin t → F := fun k => if a 0 ≠ 0 then U 1 k / a 0 else -U 0 k / a 1
private def PhiVal (t : ℕ) (a : Fin 2 → F) (S : Mat F t) : ℂ := if ∀ k, det a (fun r => S r k) = 0 then Qc F t - 1 else -1

private lemma col_apply (r : Fin 2) (i : ι) : col H i r = H r (Pi.single i 1) := by
  fin_cases r <;> simp [col]
private lemma gSt_eq (u : Fin 2 → F) : gSt H u = gOf H u := by
  unfold gSt gOf; congr 1; ext i; simp [det, col, sub_eq_zero]
private lemma zSt_eq : zSt H = zOf H := by
  unfold zSt zOf; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; constructor
  · rintro ⟨h0, h1⟩; funext r; fin_cases r <;> simp [col, h0, h1]
  · intro h; have h0 := congrFun h 0; have h1 := congrFun h 1; simp [col] at h0 h1; exact ⟨h0, h1⟩
private lemma syn_eq_sum (D : ι → Fin t → F) (r : Fin 2) (k : Fin t) : syn H D r k = ∑ i, D i k * col H i r := by
  have hD : (fun i => D i k) = ∑ i, D i k • Pi.single i (1 : F) := by
    ext j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' univ j (fun i => D i k)]
    simp
  simp only [syn, hD, map_sum, map_smul, smul_eq_mul, ← col_apply]
private lemma dotMat_syn (U : Mat F t) (D : ι → Fin t → F) :
    dotMat U (syn H D) = ∑ i, dot (fun k => col H i 0 * U 0 k + col H i 1 * U 1 k) (D i) := by
  calc dotMat U (syn H D) = ∑ r, ∑ k, ∑ i, U r k * (D i k * col H i r) := by
        simp [dotMat, dot, syn_eq_sum, mul_sum]
    _ = ∑ r, ∑ i, ∑ k, U r k * (D i k * col H i r) := sum_congr rfl fun r _ => sum_comm
    _ = ∑ i, ∑ r, ∑ k, U r k * (D i k * col H i r) := sum_comm
    _ = ∑ i, ∑ k, ∑ r, U r k * (D i k * col H i r) := sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, dot (fun k => col H i 0 * U 0 k + col H i 1 * U 1 k) (D i) := by
        apply sum_congr rfl; intro i _; unfold dot; apply sum_congr rfl; intro k _; rw [Fin.sum_univ_two]; ring
private lemma dotMat_sub (U S T : Mat F t) : dotMat U (S - T) = dotMat U S - dotMat U T := by
  simp [dotMat, dot, Pi.sub_apply, mul_sub, sum_sub_distrib]
private lemma wt_eq_sum (D : ι → Fin t → F) : wt D = ∑ i, if D i = 0 then 0 else 1 := by
  unfold wt; rw [card_filter]; apply sum_congr rfl; intro i _; by_cases h : D i = 0 <;> simp [h]
private lemma gU_zero : gU H (0 : Mat F t) = Fintype.card ι := by
  unfold gU
  rw [Finset.filter_true_of_mem (s := univ)
      (p := fun i => orth (col H i) (0 : Mat F t)) (fun i _ k => by simp), card_univ]
private lemma orth_zero_right (x : Fin 2 → F) : orth x (0 : Mat F t) := by
  intro k; simp
private lemma exists_coord_ne {a : Fin 2 → F} (ha : a ≠ 0) : ∃ r, a r ≠ 0 := by
  by_contra hc; apply ha; funext r; by_contra hr; exact hc ⟨r, hr⟩

private lemma det_self (a : Fin 2 → F) : det a a = 0 := by unfold det; ring
private lemma det_neg_comm (x y : Fin 2 → F) : det x y = -det y x := by
  unfold det; ring
private lemma exists_smul {x a : Fin 2 → F} (ha : a ≠ 0) (h : det x a = 0) : ∃ c : F, x = c • a := by
  by_cases h0 : a 0 ≠ 0
  · refine ⟨x 0 / a 0, ?_⟩; funext r; fin_cases r
    · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]
    · simp only [det] at h; simp [Pi.smul_apply, smul_eq_mul]; field_simp [h0]; linear_combination -h
  · have h1 : a 1 ≠ 0 := by
      intro hh; apply ha; funext r; fin_cases r <;> simp_all
    refine ⟨x 1 / a 1, ?_⟩; funext r; fin_cases r
    · simp only [det] at h; simp [Pi.smul_apply, smul_eq_mul]; field_simp [h1]; linear_combination h
    · simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h1]
private lemma det_eq_zero_of_orth {x y : Fin 2 → F} {U : Mat F t} (hU : U ≠ 0)
    (hx : orth x U) (hy : orth y U) : det x y = 0 := by
  obtain ⟨r, k, hrk⟩ : ∃ r k, U r k ≠ 0 := by
    by_contra hc; apply hU; funext r k; by_contra hr; exact hc ⟨r, k, hr⟩
  have e0 : det x y * U 0 k = 0 := by
    unfold det; linear_combination (y 1) * (hx k) - (x 1) * (hy k)
  have e1 : det x y * U 1 k = 0 := by
    unfold det; linear_combination (x 0) * (hy k) - (y 0) * (hx k)
  fin_cases r
  · exact (mul_eq_zero.mp e0).resolve_right (by simpa using hrk)
  · exact (mul_eq_zero.mp e1).resolve_right (by simpa using hrk)
private lemma det_trans {x a b : Fin 2 → F} (ha : a ≠ 0) (h1 : det x a = 0) (h2 : det b a = 0) : det x b = 0 := by
  obtain ⟨c, rfl⟩ := exists_smul ha h1; obtain ⟨d, rfl⟩ := exists_smul ha h2; simp [det, Pi.smul_apply, smul_eq_mul]; ring
private lemma orth_smul {a : Fin 2 → F} {U : Mat F t} (c : F) (h : orth a U) : orth (c • a) U := by
  intro k; simp [Pi.smul_apply, smul_eq_mul]; linear_combination c * (h k)
private lemma card_parallel {a₀ : Fin 2 → F} (ha₀ : a₀ ≠ 0) :
    (univ.filter fun a => a ≠ 0 ∧ det a a₀ = 0).card = Fintype.card F - 1 := by
  have hset : univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0) = (univ.erase 0).image (fun c : F => c • a₀) := by
    ext a; simp only [mem_filter, mem_univ, true_and, mem_image, mem_erase, ne_eq]; constructor
    · rintro ⟨ha, hd⟩; obtain ⟨c, rfl⟩ := exists_smul ha₀ hd; refine ⟨c, ⟨?_, mem_univ c⟩, rfl⟩
      intro hc; apply ha; simp [hc]
    · rintro ⟨c, ⟨hc, -⟩, rfl⟩; refine ⟨fun h => ha₀ ((smul_eq_zero.mp h).resolve_left hc), ?_⟩
      simp [det, Pi.smul_apply, smul_eq_mul]; ring
  rw [hset, card_image_of_injective]
  · simp [card_erase_of_mem (mem_univ (0 : F))]
  · intro c d h; obtain ⟨r, hr⟩ := exists_coord_ne ha₀; have hr' := congrFun h r
    simp [Pi.smul_apply, smul_eq_mul] at hr'; exact mul_right_cancel₀ hr hr'
private lemma gOf_inv {a a₀ : Fin 2 → F} (ha : a ≠ 0) (ha₀ : a₀ ≠ 0) (hd : det a a₀ = 0) : gOf H a = gOf H a₀ := by
  unfold gOf; congr 1; ext i; simp only [mem_filter, mem_univ, true_and]; constructor
  · intro h; exact det_trans ha h (by rw [det_neg_comm, hd, neg_zero])
  · intro h; exact det_trans ha₀ h hd
private lemma card_ne_zero_C : ((univ.filter (· ≠ (0 : Fin 2 → F))).card : ℂ) = qC F ^ 2 - 1 := by
  have h1 : (univ.filter (· ≠ (0 : Fin 2 → F))) = univ.erase 0 := by
    ext a; simp [and_comm]
  have h2 : Fintype.card (Fin 2 → F) = Fintype.card F ^ 2 := by simp [Fintype.card_fun]
  rw [h1, card_erase_of_mem (mem_univ 0), card_univ, h2]
  have hq : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos; rw [Nat.cast_sub hq]; push_cast; ring

-- A primitive additive character, as a plain function: the only properties
-- the Fourier argument uses. (Replaces AddChar/IsPrimitive, gate 51.)
private def IsPrimChar (χ : F → ℂ) : Prop :=
  χ 0 = 1 ∧ (∀ a b, χ (a + b) = χ a * χ b) ∧ ∃ a, χ a ≠ 1
-- Existence, elementarily (gate51): F is a vector space over its prime field
-- ZMod p (p = char F, prime as F is finite); take a basis coordinate
-- functional φ : F → ZMod p and χ x = ζ ^ (φ x).val for a primitive p-th
-- root of unity ζ in ℂ. UNVERIFIED at the pin (no local toolchain): the
-- reachability under the four imports above, and exact signatures, of
-- CharP.exists, CharP.char_is_prime, ZMod.algebra, Module.Free.chooseBasis
-- (+ its Nonempty index instance for nontrivial F; freeness of a vector
-- space over the field ZMod p), Basis.repr_self, Complex.isPrimitiveRoot_exp,
-- IsPrimitiveRoot.pow_eq_one / .ne_one, ZMod.val_add / val_zero /
-- val_natCast_of_lt. Each is isolated in this one lemma; see gate51-note.md
-- for the #check list. No other lemma uses character API beyond IsPrimChar.
private lemma exists_primitive : ∃ χ : F → ℂ, IsPrimChar χ := by
  obtain ⟨p, hpchar⟩ := CharP.exists F
  haveI : CharP F p := hpchar
  have hp : Nat.Prime p := CharP.char_prime_of_ne_zero F (CharP.char_ne_zero_of_finite F p)
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.pos.ne'⟩
  letI : Algebra (ZMod p) F := ZMod.algebra _ _
  haveI : Module.Free (ZMod p) F := Module.Free.of_divisionRing (ZMod p) F
  let b := Module.Free.chooseBasis (ZMod p) F
  obtain ⟨i₀⟩ := b.index_nonempty
  -- coordinate functional at i₀, as a plain function
  set φ : F → ZMod p := fun x => b.repr x i₀ with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hφadd : ∀ x y, φ (x + y) = φ x + φ y := by
    intro x y; simp [hφ, map_add]
  have hφb : φ (b i₀) = 1 := by simp [hφ, Module.Basis.repr_self]
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζdef
  have hζ : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.pos.ne'
  have hmod : ∀ s : ℕ, ζ ^ (s % p) = ζ ^ s := by
    intro s
    conv_rhs => rw [← Nat.mod_add_div s p]
    rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  refine ⟨fun x => ζ ^ (φ x).val, ?_, ?_, ?_⟩
  · show ζ ^ (φ 0).val = 1
    simp [hφ0, ZMod.val_zero]
  · intro x y
    show ζ ^ (φ (x + y)).val = ζ ^ (φ x).val * ζ ^ (φ y).val
    rw [hφadd, ZMod.val_add, hmod, pow_add]
  · refine ⟨b i₀, ?_⟩
    show ζ ^ (φ (b i₀)).val ≠ 1
    have hval : (1 : ZMod p).val = 1 := by
      rw [show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by simp, ZMod.val_natCast_of_lt hp.one_lt]
    rw [hφb, hval, pow_one]
    exact hζ.ne_one hp.one_lt
private lemma chi_sum (χ : F → ℂ) (hχ : IsPrimChar χ) {κ : Type} [Fintype κ] [DecidableEq κ]
    (f : κ → F) : χ (∑ k, f k) = ∏ k, χ (f k) := by
  have key : ∀ s : Finset κ, χ (∑ k ∈ s, f k) = ∏ k ∈ s, χ (f k) := by
    intro s; induction s using Finset.induction with
    | empty => simp [hχ.1]
    | insert a s has ih =>
        rw [sum_insert has, prod_insert has, hχ.2.1, ih]
  exact key univ
private lemma sum_chi_eq_zero (χ : F → ℂ) (hχ : IsPrimChar χ) : ∑ v : F, χ v = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, χ a ≠ 1 := hχ.2.2
  have hshift : χ a * ∑ v : F, χ v = ∑ v : F, χ v := by
    rw [mul_sum]
    have hterm : (∑ v : F, χ a * χ v) = ∑ v : F, χ (a + v) :=
      sum_congr rfl fun v _ => by rw [← hχ.2.1]
    rw [hterm]
    exact Fintype.sum_equiv (Equiv.addLeft a) (fun v => χ (a + v)) χ (fun v => rfl)
  have hzero : (χ a - 1) * ∑ v : F, χ v = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ha)
private lemma orth_one (χ : F → ℂ) (hχ : IsPrimChar χ) (s : F) :
    (∑ u : F, χ (u * s)) = if s = 0 then qC F else 0 := by
  by_cases hs : s = 0
  · simp [hs, hχ.1]
  · rw [if_neg hs]; exact (Fintype.sum_equiv (Equiv.mulRight₀ s hs) (fun u => χ (u * s)) χ
      (fun u => rfl)).trans (sum_chi_eq_zero χ hχ)
private lemma orth_sum (χ : F → ℂ) (hχ : IsPrimChar χ) {κ : Type} [Fintype κ] [DecidableEq κ] (T : κ → F) :
    (∑ x : κ → F, χ (dot x T)) = if T = 0 then (qC F) ^ Fintype.card κ else 0 := by
  have hfactor : ∀ x : κ → F, χ (dot x T) = ∏ k, χ (x k * T k) := fun x => chi_sum χ hχ (fun k => x k * T k)
  rw [sum_congr rfl (fun x _ => hfactor x), ← Fintype.prod_sum (fun k u => χ (u * T k))]; simp_rw [orth_one χ hχ]; by_cases hT : T = 0
  · simp [hT]
  · rw [if_neg hT]; obtain ⟨k, hk⟩ : ∃ k, T k ≠ 0 := by
      by_contra hc; apply hT; funext k; by_contra hr; exact hc ⟨k, hr⟩
    exact prod_eq_zero (mem_univ k) (if_neg hk)
private lemma orth_vec (χ : F → ℂ) (hχ : IsPrimChar χ) (v : Fin t → F) :
    (∑ w : Fin t → F, χ (dot w v)) = if v = 0 then Qc F t else 0 := by
  have h := orth_sum χ hχ v; simpa using h
private lemma orth_vec_neg (χ : F → ℂ) (hχ : IsPrimChar χ) (v : Fin t → F) :
    (∑ w : Fin t → F, χ (-dot w v)) = if v = 0 then Qc F t else 0 := by
  have hneg : ∀ w : Fin t → F, -dot w v = dot w (-v) := by
    intro w; simp [dot, mul_neg, sum_neg_distrib]
  rw [sum_congr rfl (fun w _ => by rw [hneg w]), orth_vec χ hχ]; simp
private lemma sum_ne_chi (χ : F → ℂ) (hχ : IsPrimChar χ) (v : Fin t → F) :
    (∑ w ∈ univ.erase (0 : Fin t → F), χ (dot w v)) = if v = 0 then Qc F t - 1 else -1 := by
  have htot := orth_vec χ hχ v; rw [← add_sum_erase univ (fun w => χ (dot w v)) (mem_univ 0)] at htot
  have h0 : χ (dot (0 : Fin t → F) v) = 1 := by simp [dot, hχ.1]
  rw [h0] at htot
  by_cases hv : v = 0
  · rw [if_pos hv] at htot ⊢; linear_combination htot
  · rw [if_neg hv] at htot ⊢; linear_combination htot
private lemma orth_mat (χ : F → ℂ) (hχ : IsPrimChar χ) (S : Mat F t) :
    (∑ U : Mat F t, χ (-dotMat U S)) = if S = 0 then Qc F t ^ 2 else 0 := by
  have hfactor : ∀ U : Mat F t, χ (-dotMat U S) = ∏ r, χ (-dot (U r) (S r)) := by
    intro U; unfold dotMat; rw [← sum_neg_distrib]; exact chi_sum χ hχ (fun r => -dot (U r) (S r))
  rw [sum_congr rfl (fun U _ => hfactor U), ← Fintype.prod_sum (fun r w => χ (-dot w (S r)))]; simp_rw [orth_vec_neg χ hχ]; by_cases hS : S = 0
  · simp [hS, Fin.prod_univ_two, pow_two]
  · rw [if_neg hS]; obtain ⟨r, hr⟩ : ∃ r, S r ≠ 0 := by
      by_contra hc; apply hS; funext r; by_contra hr; exact hc ⟨r, hr⟩
    exact prod_eq_zero (mem_univ r) (if_neg hr)
private lemma orth_mat_pos (χ : F → ℂ) (hχ : IsPrimChar χ) (T : Mat F t) :
    (∑ U : Mat F t, χ (dotMat U T)) = if T = 0 then Qc F t ^ 2 else 0 := by
  have h := orth_mat χ hχ (-T); have hneg : ∀ U : Mat F t, -dotMat U (-T) = dotMat U T := by
    intro U; simp [dotMat, dot, Pi.neg_apply, mul_neg, sum_neg_distrib]
  rw [sum_congr rfl (fun U _ => by rw [hneg U])] at h; simpa using h

private lemma coeff_one_add (c : ℤ) (g b : ℕ) : ((1 + C c * X) ^ g : ℤ[X]).coeff b = g.choose b * c ^ b := by
  induction g generalizing b with
  | zero => cases b with
    | zero => simp
    | succ b => simp [coeff_one]
  | succ g ih =>
    cases b with
    | zero => rw [coeff_zero_eq_eval_zero]; simp
    | succ b =>
      rw [pow_succ', add_mul, one_mul, coeff_add, mul_assoc, coeff_C_mul,
        coeff_X_mul, ih (b + 1), ih b, Nat.choose_succ_succ]; push_cast; ring
private lemma Pg_eq_coeff (Q : ℤ) (n e g : ℕ) : Pg Q n e g = ∑ a ∈ range (e + 1),
      ((1 + C (Q - 1) * X) ^ g * (1 - X) ^ (n - g) : ℤ[X]).coeff a := by
  have h1 : (1 - X : ℤ[X]) = 1 + C (-1) * X := by simp; ring
  unfold Pg; apply sum_congr rfl; intro a _
  rw [h1, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ((1 + C (Q - 1) * X) ^ g).coeff i * ((1 + C (-1) * X) ^ (n - g)).coeff j) a]
  apply sum_congr rfl; intro b _
  rw [coeff_one_add, coeff_one_add]; ring
private lemma gen_id (φ : ι → (Fin t → F) → ℂ) (hφ : ∀ i, φ i 0 = 1) :
    (∑ D : ι → Fin t → F, C (∏ i, φ i (D i)) * X ^ wt D) = ∏ i, (1 + C (∑ d ∈ univ.erase 0, φ i d) * X) := by
  symm
  calc ∏ i, (1 + C (∑ d ∈ univ.erase 0, φ i d) * X) = ∏ i, ∑ d, C (φ i d) * X ^ (if d = 0 then 0 else 1) := by
        apply prod_congr rfl; intro i _
        rw [← add_sum_erase univ (fun d => C (φ i d) * X ^ (if d = 0 then 0 else 1)) (mem_univ 0)]
        have herase : (∑ d ∈ univ.erase (0 : Fin t → F), C (φ i d) * X ^ (if d = 0 then 0 else 1))
            = C (∑ d ∈ univ.erase 0, φ i d) * X := by
          calc (∑ d ∈ univ.erase (0 : Fin t → F), C (φ i d) * X ^ (if d = 0 then 0 else 1))
                = ∑ d ∈ univ.erase (0 : Fin t → F), C (φ i d) * X :=
              sum_congr rfl fun d hd => by simp [mem_erase.mp hd |>.1]
            _ = C (∑ d ∈ univ.erase 0, φ i d) * X := by
              rw [← sum_mul, ← map_sum Polynomial.C (fun d => φ i d) (univ.erase 0)]
        rw [herase]; simp [hφ i]
    _ = ∑ D : ι → Fin t → F, ∏ i, C (φ i (D i)) * X ^ (if D i = 0 then 0 else 1) := Fintype.prod_sum _
    _ = ∑ D : ι → Fin t → F, C (∏ i, φ i (D i)) * X ^ wt D := by
        apply sum_congr rfl; intro D _; rw [prod_mul_distrib, ← map_prod Polynomial.C (fun i => φ i (D i)) univ, prod_pow_eq_pow_sum, ← wt_eq_sum]
private lemma coeff_sum_extract (φ : ι → (Fin t → F) → ℂ) : (∑ a ∈ range (e + 1),
      (∑ D : ι → Fin t → F, C (∏ i, φ i (D i)) * X ^ wt D).coeff a)
      = ∑ D ∈ univ.filter (fun D => wt D ≤ e), ∏ i, φ i (D i) := by
  simp_rw [finsetSum_coeff, coeff_C_mul_X_pow]; rw [sum_comm, sum_filter]; apply sum_congr rfl; intro D _; by_cases h : wt D ≤ e
  · rw [if_pos h, sum_ite_eq]; simp [mem_range.mpr (Nat.lt_succ_iff.mpr h)]
  · rw [if_neg h]; apply sum_eq_zero; intro a ha; rw [if_neg]; intro heq; apply h; rw [← heq]
    exact Nat.lt_succ.mp (mem_range.mp ha)
private lemma inner_eq_P (χ : F → ℂ) (hχ : IsPrimChar χ) (U : Mat F t) :
    (∑ D ∈ univ.filter (fun D => wt D ≤ e), χ (dotMat U (syn H D))) = PgC F ι t e (gU H U) := by
  set w : ι → Fin t → F := fun i k => col H i 0 * U 0 k + col H i 1 * U 1 k with hw
  set φ : ι → (Fin t → F) → ℂ := fun i d => χ (dot (w i) d) with hφdef; have hφ0 : ∀ i, φ i 0 = 1 := by
    intro i; simp [hφdef, dot, hχ.1]
  have hphase : ∀ D : ι → Fin t → F, χ (dotMat U (syn H D)) = ∏ i, φ i (D i) := by
    intro D; rw [dotMat_syn, chi_sum χ hχ]
  have hc : ∀ i, (∑ d ∈ univ.erase 0, φ i d) = if orth (col H i) U then Qc F t - 1 else -1 := by
    intro i; rw [show (∑ d ∈ univ.erase 0, φ i d)
        = ∑ d ∈ univ.erase 0, χ (dot (w i) d) from rfl, sum_ne_chi χ hχ]; by_cases ho : orth (col H i) U
    · rw [if_pos ho, if_pos]; funext k; exact ho k
    · rw [if_neg ho, if_neg]; intro hw0; apply ho; intro k; have := congrFun hw0 k; simpa [hw] using this
  have hprod : (∏ i, (1 + C (∑ d ∈ univ.erase 0, φ i d) * X)) = (1 + C (Qc F t - 1) * X) ^ gU H U
        * (1 - X) ^ (Fintype.card ι - gU H U) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i => orth (col H i) U) (fun i => 1 + C (∑ d ∈ univ.erase 0, φ i d) * X)]
    have hgood : (∏ i ∈ univ.filter (fun i => orth (col H i) U), (1 + C (∑ d ∈ univ.erase 0, φ i d) * X))
        = (1 + C (Qc F t - 1) * X) ^ gU H U := by
      unfold gU; rw [prod_congr rfl (fun i hi => by
        rw [hc i, if_pos (mem_filter.mp hi).2] : ∀ i ∈ univ.filter (fun i => orth (col H i) U),
          (1 + C (∑ d ∈ univ.erase 0, φ i d) * X) = 1 + C (Qc F t - 1) * X), prod_const]
    have hbad : (∏ i ∈ univ.filter (fun i => ¬ orth (col H i) U), (1 + C (∑ d ∈ univ.erase 0, φ i d) * X))
        = (1 - X) ^ (Fintype.card ι - gU H U) := by
      have hcard : (univ.filter (fun i => ¬ orth (col H i) U)).card = Fintype.card ι - gU H U := by
        have hsplit := card_filter_add_card_filter_not univ (fun i => orth (col H i) U)
        simp only [card_univ] at hsplit; unfold gU; omega
      rw [prod_congr rfl (fun i hi => by
        rw [hc i, if_neg (mem_filter.mp hi).2]; simp : ∀ i ∈ univ.filter (fun i => ¬ orth (col H i) U),
          (1 + C (∑ d ∈ univ.erase 0, φ i d) * X) = 1 - X), prod_const, hcard]
    rw [hgood, hbad]
  have hcoeff : PgC F ι t e (gU H U) = ∑ a ∈ range (e + 1), ((1 + C (Qc F t - 1) * X) ^ gU H U
          * (1 - X) ^ (Fintype.card ι - gU H U) : ℂ[X]).coeff a := by
    unfold PgC; rw [Pg_eq_coeff]; rw [Int.cast_sum]; apply sum_congr rfl; intro a _
    have hmap : ((1 + C (Qc F t - 1) * X) ^ gU H U * (1 - X) ^ (Fintype.card ι - gU H U) : ℂ[X])
        = (((1 + C (((Fintype.card F : ℤ) ^ t) - 1) * X) ^ gU H U
          * (1 - X) ^ (Fintype.card ι - gU H U) : ℤ[X]).map (Int.castRingHom ℂ)) := by
      simp [map_mul, map_pow, map_add, map_sub, map_one, map_X, map_C]
    simp [hmap]
  rw [hcoeff, ← hprod, ← gen_id φ hφ0, coeff_sum_extract φ]; apply sum_congr rfl; intro D _; exact hphase D

private def R1 (U : Mat F t) : Prop := U ≠ 0 ∧ ∃ a ≠ 0, orth a U
private def R2 (U : Mat F t) : Prop := U ≠ 0 ∧ ∀ a ≠ 0, ¬ orth a U
private instance decidableR1 (U : Mat F t) : Decidable (R1 U) :=
  inferInstanceAs (Decidable (U ≠ 0 ∧ ∃ a, a ≠ 0 ∧ orth a U))
private instance decidableR2 (U : Mat F t) : Decidable (R2 U) :=
  inferInstanceAs (Decidable (U ≠ 0 ∧ ∀ a, a ≠ 0 → ¬ orth a U))
private lemma orth_of_det {a a₀ : Fin 2 → F} {U : Mat F t} (ha₀ : a₀ ≠ 0)
    (hd : det a a₀ = 0) (h : orth a₀ U) : orth a U := by
  obtain ⟨c, rfl⟩ := exists_smul ha₀ hd; exact orth_smul c h
private lemma swap_count (G : Mat F t → ℂ) : (∑ a ∈ univ.filter (· ≠ 0),
      ∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), G U) = (qC F - 1) * ∑ U ∈ univ.filter R1, G U := by
  have key : ∀ U : Mat F t, (∑ a : Fin 2 → F, if a ≠ 0 ∧ U ≠ 0 ∧ orth a U then G U else 0)
      = if R1 U then (qC F - 1) * G U else 0 := by
    intro U; by_cases hU : R1 U
    · rw [if_pos hU, ← sum_filter]; obtain ⟨hUne, a₀, ha₀, horth⟩ := hU
      have hset : univ.filter (fun a => a ≠ 0 ∧ U ≠ 0 ∧ orth a U) = univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0) := by
        ext a; simp only [mem_filter, mem_univ, true_and]; constructor
        · rintro ⟨ha, -, ho⟩; exact ⟨ha, det_eq_zero_of_orth hUne ho horth⟩
        · rintro ⟨ha, hd⟩; exact ⟨ha, hUne, orth_of_det ha₀ hd horth⟩
      rw [hset, sum_const, card_parallel ha₀, nsmul_eq_mul]; have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      rw [Nat.cast_sub hq]; push_cast; ring
    · rw [if_neg hU]; apply sum_eq_zero; intro a _; rw [if_neg]; rintro ⟨ha, hUne, ho⟩; exact hU ⟨hUne, a, ha, ho⟩
  calc (∑ a ∈ univ.filter (· ≠ 0), ∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), G U)
      = ∑ a : Fin 2 → F, ∑ U : Mat F t, if a ≠ 0 ∧ U ≠ 0 ∧ orth a U then G U else 0 := by
        simp only [sum_filter]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro U _
        by_cases ha : a ≠ 0 <;> by_cases hU : U ≠ 0 ∧ orth a U <;> simp [ha, hU, and_assoc]
    _ = ∑ U : Mat F t, ∑ a : Fin 2 → F, if a ≠ 0 ∧ U ≠ 0 ∧ orth a U then G U else 0 := sum_comm
    _ = ∑ U : Mat F t, if R1 U then (qC F - 1) * G U else 0 := sum_congr rfl fun U _ => key U
    _ = (qC F - 1) * ∑ U ∈ univ.filter R1, G U := by
        rw [mul_sum, sum_filter]; apply sum_congr rfl; intro U _; by_cases hU : R1 U <;> simp [hU]
private lemma perp_ne {a : Fin 2 → F} (ha : a ≠ 0) : perp a ≠ 0 := by
  intro h; apply ha; funext r; fin_cases r
  · have := congrFun h 1; simpa [perp] using this
  · have := congrFun h 0; simpa [perp] using this
private lemma a1_ne_of_a0_eq {a : Fin 2 → F} (ha : a ≠ 0) (h0 : ¬ a 0 ≠ 0) : a 1 ≠ 0 := by
  intro hh; apply ha; funext r; fin_cases r <;> simp_all
private lemma outer_wOf {a : Fin 2 → F} (ha : a ≠ 0) {U : Mat F t} (hU : orth a U) : outer (perp a) (wOf a U) = U := by
  funext r k; fin_cases r <;> simp only [outer, perp, wOf, Fin.mk_zero, Fin.mk_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  · by_cases h0 : a 0 ≠ 0
    · rw [if_pos h0]; field_simp [h0]; linear_combination -(hU k)
    · rw [if_neg h0, neg_div, neg_mul_neg, mul_div_cancel₀ _ (a1_ne_of_a0_eq ha h0)]
  · by_cases h0 : a 0 ≠ 0
    · rw [if_pos h0]; field_simp [h0]
    · rw [if_neg h0]; simp only [not_not] at h0; have hk := hU k; rw [h0, zero_mul, zero_add] at hk
      rw [h0, zero_mul]; exact ((mul_eq_zero.mp hk).resolve_left (a1_ne_of_a0_eq ha (by simp [h0]))).symm
private lemma wOf_outer {a : Fin 2 → F} (ha : a ≠ 0) (w : Fin t → F) : wOf a (outer (perp a) w) = w := by
  funext k; simp only [wOf, outer, perp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; by_cases h0 : a 0 ≠ 0
  · rw [if_pos h0, mul_div_cancel_left₀ _ h0]
  · rw [if_neg h0]; field_simp [a1_ne_of_a0_eq ha h0]
private lemma orth_outer {a : Fin 2 → F} (w : Fin t → F) : orth a (outer (perp a) w) := by
  intro k; simp [outer, perp]; ring
private lemma dotMat_outer (a : Fin 2 → F) (w : Fin t → F) (S : Mat F t) :
    dotMat (outer (perp a) w) S = dot w (fun k => det a (fun r => S r k)) := by
  unfold dotMat dot det; rw [Fin.sum_univ_two, ← sum_add_distrib]; apply sum_congr rfl; intro k _; simp [outer, perp]; ring
private lemma Phi (χ : F → ℂ) (hχ : IsPrimChar χ) {a : Fin 2 → F} (ha : a ≠ 0) (S : Mat F t) :
    (∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), χ (-dotMat U S)) = PhiVal t a S := by
  have hbij : (∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), χ (-dotMat U S)) = ∑ w ∈ univ.filter (· ≠ 0),
          χ (-dot w (fun k => det a (fun r => S r k))) := by
    apply sum_bij' (fun U _ => wOf a U) (fun w _ => outer (perp a) w)
    · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU ⊢; intro hw; apply hU.1
      have h1 : outer (perp a) (wOf a U) = 0 := by rw [hw]; funext r k; simp [outer]
      rw [outer_wOf ha hU.2] at h1; exact h1
    · intro w hw; simp only [mem_filter, mem_univ, true_and] at hw ⊢; refine ⟨?_, orth_outer w⟩
      intro houter; apply hw; have := congrArg (wOf a) houter; rw [wOf_outer ha] at this
      funext k; have hk := congrFun this k; by_cases h0 : a 0 ≠ 0 <;> simpa [wOf, h0] using hk
    · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU; exact outer_wOf ha hU.2
    · intro w _; exact wOf_outer ha w
    · intro U hU; simp only [mem_filter, mem_univ, true_and] at hU
      nth_rw 1 [← outer_wOf ha hU.2]; rw [dotMat_outer]
  rw [hbij]; have hfilter : univ.filter (· ≠ (0 : Fin t → F)) = univ.erase 0 := by
    ext w; simp [and_comm]
  rw [hfilter]; have hneg : ∀ w : Fin t → F, -dot w (fun k => det a (fun r => S r k))
        = dot w (-(fun k => det a (fun r => S r k))) := by
    intro w; simp [dot, mul_neg, sum_neg_distrib]
  simp_rw [hneg]; rw [sum_ne_chi χ hχ]; unfold PhiVal
  by_cases hv : ∀ k, det a (fun r => S r k) = 0
  · rw [if_pos hv, if_pos]; funext k; simp [hv k]
  · rw [if_neg hv, if_neg]; intro hzero; apply hv; intro k; have := congrFun hzero k; simpa using this
private lemma gU_eq_gOf {a : Fin 2 → F} (ha : a ≠ 0) {U : Mat F t} (hU : U ≠ 0) (horth : orth a U) : gU H U = gOf H a := by
  have hset : univ.filter (fun i => orth (col H i) U) = univ.filter (fun i => det (col H i) a = 0) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; constructor
    · intro ho; exact det_eq_zero_of_orth hU ho horth
    · intro hd; exact orth_of_det ha hd horth
  unfold gU gOf; rw [hset]
private lemma gU_eq_zOf {U : Mat F t} (hU : ∀ a ≠ 0, ¬ orth a U) : gU H U = zOf H := by
  have hset : univ.filter (fun i => orth (col H i) U) = univ.filter (fun i => col H i = 0) := by
    ext i; simp only [mem_filter, mem_univ, true_and]; constructor
    · intro ho; by_contra hc; exact hU (col H i) hc ho
    · intro hc; rw [hc]; intro k; simp [orth]
  unfold gU zOf; rw [hset]

private lemma fourier (χ : F → ℂ) (hχ : IsPrimChar χ) (S : Mat F t) : Qc F t ^ 2 * (Ncnt H e S : ℂ)
      = ∑ U, χ (-dotMat U S) * PgC F ι t e (gU H U) := by
  symm
  calc ∑ U, χ (-dotMat U S) * PgC F ι t e (gU H U) = ∑ U, ∑ D ∈ univ.filter (fun D => wt D ≤ e),
          χ (dotMat U (syn H D - S)) := by
        apply sum_congr rfl; intro U _; rw [← inner_eq_P (H := H) (e := e) χ hχ U, mul_sum]
        apply sum_congr rfl; intro D _; have harg : -dotMat U S + dotMat U (syn H D)
            = dotMat U (syn H D - S) := by rw [dotMat_sub]; ring
        rw [← hχ.2.1, harg]
    _ = ∑ D ∈ univ.filter (fun D => wt D ≤ e), ∑ U, χ (dotMat U (syn H D - S)) := sum_comm
    _ = ∑ D ∈ univ.filter (fun D => wt D ≤ e), if syn H D = S then Qc F t ^ 2 else 0 := by
        apply sum_congr rfl; intro D _; rw [orth_mat_pos χ hχ]; by_cases h : syn H D = S <;> simp [h, sub_eq_zero]
    _ = Qc F t ^ 2 * (Ncnt H e S : ℂ) := by
        have hsum : (∑ D ∈ univ.filter (fun D => wt D ≤ e), if syn H D = S then Qc F t ^ 2 else 0)
            = ∑ D ∈ univ.filter (fun D => wt D ≤ e ∧ syn H D = S), Qc F t ^ 2 := by
          simp only [sum_filter]; apply sum_congr rfl; intro D _
          by_cases h1 : wt D ≤ e <;> by_cases h2 : syn H D = S <;> simp [h1, h2]
        rw [hsum, sum_const, nsmul_eq_mul]; exact mul_comm _ _
private lemma part_sum (f : Mat F t → ℂ) : ∑ U, f U = f 0 + ∑ U ∈ univ.filter R1, f U + ∑ U ∈ univ.filter R2, f U := by
  calc ∑ U, f U = ∑ U, ((if U = 0 then f U else 0) + (if R1 U then f U else 0) + (if R2 U then f U else 0)) := by
        apply sum_congr rfl; intro U _; by_cases h0 : U = 0
        · simp [h0, R1, R2]
        · by_cases h1 : ∃ a ≠ 0, orth a U
          · obtain ⟨a, ha, ho⟩ := h1; have hR2 : ¬ R2 U := fun h => h.2 a ha ho; simp [h0, R1, h1, hR2]
          · have hR2 : R2 U := ⟨h0, fun a ha ho => h1 ⟨a, ha, ho⟩⟩; simp [h0, R1, h1, hR2]
    _ = f 0 + ∑ U ∈ univ.filter R1, f U + ∑ U ∈ univ.filter R2, f U := by
        rw [sum_add_distrib, sum_add_distrib, sum_ite_eq, ← sum_filter, ← sum_filter]; simp
private lemma expand (χ : F → ℂ) (hχ : IsPrimChar χ) (S : Mat F t) :
    (qC F - 1) * (Qc F t ^ 2 * (Ncnt H e S : ℂ)) = (qC F - 1) * PgC F ι t e (Fintype.card ι)
        + ∑ a ∈ univ.filter (· ≠ 0), PgC F ι t e (gOf H a) * PhiVal t a S + (qC F - 1) * PgC F ι t e (zOf H)
          * ∑ U ∈ univ.filter R2, χ (-dotMat U S) := by
  have hF := fourier (H := H) (e := e) χ hχ S; have hpart := part_sum (fun U => χ (-dotMat U S) * PgC F ι t e (gU H U))
  have hf0 : χ (-dotMat (0 : Mat F t) S) * PgC F ι t e (gU H 0) = PgC F ι t e (Fintype.card ι) := by
    simp [gU_zero, dotMat, dot, hχ.1]
  have hR2 : (∑ U ∈ univ.filter R2, χ (-dotMat U S) * PgC F ι t e (gU H U))
      = PgC F ι t e (zOf H) * ∑ U ∈ univ.filter R2, χ (-dotMat U S) := by
    rw [mul_sum]; apply sum_congr rfl; intro U hU; rw [gU_eq_zOf (mem_filter.mp hU).2.2]; ring
  have hA : (∑ a ∈ univ.filter (· ≠ 0), PgC F ι t e (gOf H a) * PhiVal t a S) = ∑ a ∈ univ.filter (· ≠ 0),
          ∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), χ (-dotMat U S) * PgC F ι t e (gU H U) := by
    apply sum_congr rfl; intro a ha; rw [← Phi χ hχ (mem_filter.mp ha).2 S, mul_sum]
    apply sum_congr rfl; intro U hU; obtain ⟨hUne, ho⟩ := (mem_filter.mp hU).2; rw [gU_eq_gOf (mem_filter.mp ha).2 hUne ho]; ring
  have hswap := swap_count (fun U => χ (-dotMat U S) * PgC F ι t e (gU H U))
  linear_combination (qC F - 1) * hF + (qC F - 1) * hpart + (qC F - 1) * hf0 - hswap - hA + (qC F - 1) * hR2
private lemma r2phase (χ : F → ℂ) (hχ : IsPrimChar χ) (S : Mat F t) :
    (qC F - 1) * ∑ U ∈ univ.filter R2, χ (-dotMat U S) = (qC F - 1) * ((if S = 0 then Qc F t ^ 2 else 0) - 1)
        - ∑ a ∈ univ.filter (· ≠ 0), PhiVal t a S := by
  have htot := orth_mat χ hχ S; have hpart := part_sum (fun U => χ (-dotMat U S))
  have hf0 : χ (-dotMat (0 : Mat F t) S) = 1 := by
    simp [dotMat, dot, hχ.1]
  have hPhi : (∑ a ∈ univ.filter (· ≠ 0), PhiVal t a S)
      = ∑ a ∈ univ.filter (· ≠ 0), ∑ U ∈ univ.filter (fun U => U ≠ 0 ∧ orth a U), χ (-dotMat U S) :=
    sum_congr rfl fun a ha => (Phi χ hχ (mem_filter.mp ha).2 S).symm
  have hswap := swap_count (fun U => χ (-dotMat U S)); linear_combination (qC F - 1) * htot - (qC F - 1) * hpart
    - (qC F - 1) * hf0 + hswap + hPhi
private lemma M0_cast : ((M0def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) (Fintype.card ι) e H : ℤ) : ℂ)
      = (qC F - 1) * PgC F ι t e (Fintype.card ι) + (Qc F t - 1) * Aprime t e H
        + (qC F - 1) * (Qc F t - 1) * (Qc F t - qC F) * PgC F ι t e (zOf H) := by
  simp only [M0def, Adef, Aprime, PgC, gSt_eq, zSt_eq]; push_cast; ring
private lemma M1_cast (a : Fin 2 → F) : ((M1def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)
        (Fintype.card ι) e H a : ℤ) : ℂ) = (qC F - 1) * PgC F ι t e (Fintype.card ι) - Aprime t e H
        + (qC F - 1) * Qc F t * PgC F ι t e (gOf H a) + (qC F - 1) * (qC F - Qc F t) * PgC F ι t e (zOf H) := by
  simp only [M1def, Adef, Aprime, PgC, gSt_eq, zSt_eq]; push_cast; ring
private lemma M2_cast : ((M2def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) (Fintype.card ι) e H : ℤ) : ℂ)
      = (qC F - 1) * PgC F ι t e (Fintype.card ι) - Aprime t e H + (qC F - 1) * qC F * PgC F ι t e (zOf H) := by
  simp only [M2def, Adef, Aprime, PgC, gSt_eq, zSt_eq]; push_cast; ring
private lemma split_parallel {a₀ : Fin 2 → F} (ha₀ : a₀ ≠ 0) (f : (Fin 2 → F) → ℂ) :
    ∑ a ∈ univ.filter (· ≠ 0), f a = ∑ a ∈ univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0), f a
        + ∑ a ∈ univ.filter (fun a => a ≠ 0 ∧ ¬ det a a₀ = 0), f a := by
  have h1 : univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0)
      = (univ.filter (· ≠ 0)).filter (fun a => det a a₀ = 0) := by
    ext a; simp only [mem_filter, mem_univ, true_and]
  have h2 : univ.filter (fun a => a ≠ 0 ∧ ¬ det a a₀ = 0)
      = (univ.filter (· ≠ 0)).filter (fun a => ¬ det a a₀ = 0) := by
    ext a; simp only [mem_filter, mem_univ, true_and]
  rw [h1, h2, sum_filter_add_sum_filter_not]
private lemma card_parallel_C {a₀ : Fin 2 → F} (ha₀ : a₀ ≠ 0) :
    ((univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0)).card : ℂ) = qC F - 1 := by
  rw [card_parallel ha₀, Nat.cast_sub Fintype.card_pos]; push_cast; ring
private lemma card_comp_C {a₀ : Fin 2 → F} (ha₀ : a₀ ≠ 0) :
    ((univ.filter (fun a => a ≠ 0 ∧ ¬ det a a₀ = 0)).card : ℂ) = qC F ^ 2 - qC F := by
  have h := split_parallel ha₀ (fun _ => (1 : ℂ)); simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [card_ne_zero_C, card_parallel_C ha₀] at h; linear_combination -h
private lemma eval0 (χ : F → ℂ) (hχ : IsPrimChar χ) {S : Mat F t} (hS : S = 0) :
    (qC F - 1) * (Qc F t ^ 2 * (Ncnt H e S : ℂ)) = ((M0def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)
          (Fintype.card ι) e H : ℤ) : ℂ) := by
  rw [M0_cast]; have hPhi : ∀ a ∈ univ.filter (· ≠ 0), PhiVal t a S = Qc F t - 1 := by
    intro a _; unfold PhiVal; rw [if_pos]; intro k; simp [hS, det]
  have hsum1 : (∑ a ∈ univ.filter (· ≠ 0), PgC F ι t e (gOf H a) * PhiVal t a S) = (Qc F t - 1) * Aprime t e H := by
    unfold Aprime; rw [mul_sum]; apply sum_congr rfl; intro a ha; rw [hPhi a ha]; ring
  have hsum2 : (∑ a ∈ univ.filter (· ≠ 0), PhiVal t a S) = (qC F ^ 2 - 1) * (Qc F t - 1) := by
    rw [sum_congr rfl hPhi, sum_const, nsmul_eq_mul, card_ne_zero_C]
  have hexp := expand (H := H) (e := e) χ hχ S; have hr2 := r2phase χ hχ S; rw [if_pos hS] at hr2
  linear_combination hexp + hsum1 + PgC F ι t e (zOf H) * hr2 - PgC F ι t e (zOf H) * hsum2
private lemma eval1 (χ : F → ℂ) (hχ : IsPrimChar χ)
    {a₀ : Fin 2 → F} (ha₀ : a₀ ≠ 0) {S : Mat F t} (hS : S ≠ 0) (hdir : ∀ k, det a₀ (fun r => S r k) = 0) :
    (qC F - 1) * (Qc F t ^ 2 * (Ncnt H e S : ℂ)) = ((M1def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)
          (Fintype.card ι) e H a₀ : ℤ) : ℂ) := by
  rw [M1_cast]; have hPhi_par : ∀ a ∈ univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0), PhiVal t a S = Qc F t - 1 := by
    intro a ha; unfold PhiVal; rw [if_pos]; intro k; obtain ⟨c, rfl⟩ := exists_smul ha₀ (mem_filter.mp ha).2.2
    have hd := hdir k; simp only [det, Pi.smul_apply, smul_eq_mul] at hd ⊢; linear_combination c * hd
  have hPhi_comp : ∀ a ∈ univ.filter (fun a => a ≠ 0 ∧ ¬ det a a₀ = 0), PhiVal t a S = -1 := by
    intro a ha; unfold PhiVal; rw [if_neg]; intro hall; apply (mem_filter.mp ha).2.2
    obtain ⟨k, hk⟩ : ∃ k, (fun r => S r k) ≠ 0 := by
      by_contra hc; apply hS; funext r k; by_contra hr; exact hc ⟨k, fun hcol => hr (congrFun hcol r)⟩
    exact det_trans hk (hall k) (hdir k)
  have hsumPhi : (∑ a ∈ univ.filter (· ≠ 0), PhiVal t a S) = (qC F - 1) * (Qc F t - 1) - (qC F ^ 2 - qC F) := by
    rw [split_parallel ha₀, sum_congr rfl hPhi_par, sum_congr rfl hPhi_comp, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, card_parallel_C ha₀, card_comp_C ha₀]; ring
  have hsumPgPhi : (∑ a ∈ univ.filter (· ≠ 0), PgC F ι t e (gOf H a) * PhiVal t a S)
      = -Aprime t e H + (qC F - 1) * Qc F t * PgC F ι t e (gOf H a₀) := by
    have hA : Aprime t e H = (qC F - 1) * PgC F ι t e (gOf H a₀)
        + ∑ a ∈ univ.filter (fun a => a ≠ 0 ∧ ¬ det a a₀ = 0), PgC F ι t e (gOf H a) := by
      unfold Aprime; rw [split_parallel ha₀]; congr 1; rw [sum_congr rfl (fun a ha => by
        rw [gOf_inv (mem_filter.mp ha).2.1 ha₀ (mem_filter.mp ha).2.2] :
        ∀ a ∈ univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0), PgC F ι t e (gOf H a) = PgC F ι t e (gOf H a₀)),
        sum_const, nsmul_eq_mul, card_parallel_C ha₀]
    have hpar : (∑ a ∈ univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0), PgC F ι t e (gOf H a) * PhiVal t a S)
        = (qC F - 1) * (Qc F t - 1) * PgC F ι t e (gOf H a₀) := by
      rw [sum_congr rfl (fun a ha => by
        rw [hPhi_par a ha, gOf_inv (mem_filter.mp ha).2.1 ha₀ (mem_filter.mp ha).2.2]; ring :
        ∀ a ∈ univ.filter (fun a => a ≠ 0 ∧ det a a₀ = 0), PgC F ι t e (gOf H a) * PhiVal t a S
            = (Qc F t - 1) * PgC F ι t e (gOf H a₀)), sum_const, nsmul_eq_mul, card_parallel_C ha₀]; ring
    have hcomp : (∑ a ∈ univ.filter (fun a => a ≠ 0 ∧ ¬ det a a₀ = 0), PgC F ι t e (gOf H a) * PhiVal t a S)
        = -∑ a ∈ univ.filter (fun a => a ≠ 0 ∧ ¬ det a a₀ = 0), PgC F ι t e (gOf H a) := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro a ha; rw [hPhi_comp a ha]; ring
    rw [split_parallel ha₀]; linear_combination hpar + hcomp + hA
  have hexp := expand (H := H) (e := e) χ hχ S; have hr2 := r2phase χ hχ S; rw [if_neg hS] at hr2
  linear_combination hexp + hsumPgPhi + PgC F ι t e (zOf H) * hr2 - PgC F ι t e (zOf H) * hsumPhi
private lemma eval2 (χ : F → ℂ) (hχ : IsPrimChar χ) {S : Mat F t} (hS : ∀ a ≠ 0, ∃ k, det a (fun r => S r k) ≠ 0) :
    (qC F - 1) * (Qc F t ^ 2 * (Ncnt H e S : ℂ)) = ((M2def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)
          (Fintype.card ι) e H : ℤ) : ℂ) := by
  rw [M2_cast]; have hSne : S ≠ 0 := by
    intro h; obtain ⟨k, hk⟩ := hS ![1, 0] (by intro h; have h0 := congrFun h 0; simp at h0); exact hk (by simp [h, det])
  have hPhi : ∀ a ∈ univ.filter (· ≠ 0), PhiVal t a S = -1 := by
    intro a ha; unfold PhiVal; rw [if_neg]; push_neg; exact hS a (mem_filter.mp ha).2
  have hsumPhi : (∑ a ∈ univ.filter (· ≠ 0), PhiVal t a S) = -(qC F ^ 2 - 1) := by
    rw [sum_congr rfl hPhi, sum_const, nsmul_eq_mul, card_ne_zero_C]; ring
  have hsumPgPhi : (∑ a ∈ univ.filter (· ≠ 0), PgC F ι t e (gOf H a) * PhiVal t a S) = -Aprime t e H := by
    unfold Aprime; rw [← sum_neg_distrib]; apply sum_congr rfl; intro a ha; rw [hPhi a ha]; ring
  have hexp := expand (H := H) (e := e) χ hχ S; have hr2 := r2phase χ hχ S; rw [if_neg hSne] at hr2
  linear_combination hexp + hsumPgPhi + PgC F ι t e (zOf H) * hr2 - PgC F ι t e (zOf H) * hsumPhi
private lemma syn_sub (X Y : ι → Fin t → F) :
    syn H (X - Y) = syn H X - syn H Y := by
  funext r k
  simp only [syn, Pi.sub_apply]
  rw [← map_sub (H r) (fun i => X i k) (fun i => Y i k)]
  congr 1
  funext i
  rfl

-- Membership in the interleaved pcCode is vanishing syndrome.
-- INTERFACE I3/I4: relies on both defs unfolding (default transparency) to
-- `∀ k, (fun i => X i k) ∈ pcCode 2 H` and `∀ r, H r c = 0` respectively,
-- so that `hX k r` / `intro k r` typecheck. See notes.md fallbacks.
private lemma mem_code_iff (X : ι → Fin t → F) :
    X ∈ ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
        (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) ↔ syn H X = 0 := by
  constructor
  · intro hX
    funext r k
    exact hX k r
  · intro hX k r
    exact congrFun (congrFun hX r) k

-- Relative distance to centre Y at radius e/n is column weight of Y - X ≤ e.
-- INTERFACE I2: `Code.relHammingDist X Y = (hammingDist X Y : ℝ) / card ι`
-- by unfolding. The hammingDist = wt step is pure Mathlib.
private lemma relDist_le_iff (hn : 1 ≤ Fintype.card ι) (X Y : ι → Fin t → F) :
    Code.relHammingDist X Y ≤ (e : ℝ) / Fintype.card ι ↔ wt (Y - X) ≤ e := by
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hham : hammingDist X Y = wt (Y - X) := by
    unfold hammingDist wt
    congr 1
    ext i
    simp [Pi.sub_apply, sub_ne_zero, ne_comm]
  have hrel : Code.relHammingDist X Y
      = (wt (Y - X) : ℝ) / Fintype.card ι := by
    unfold Code.relHammingDist
    rw [hham] <;> simp
  rw [hrel, div_le_div_right hn']
  exact Nat.cast_le

-- Centre reduction: the point list at Y is counted by Ncnt at syndrome syn Y,
-- via the bijection D ↦ Y - D from error words to close codewords.
-- INTERFACE I1: `Code.mem_closeCodewordsRel_iff` shape
-- `X ∈ closeCodewordsRel C Y δ ↔ X ∈ C ∧ Code.relHammingDist X Y ≤ δ`.
private lemma list_eq (hn : 1 ≤ Fintype.card ι) (Y : ι → Fin t → F) :
    (Code.closeCodewordsRel ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
        (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) Y
        ((e : ℝ) / Fintype.card ι)).encard = (Ncnt H e (syn H Y) : ℕ∞) := by
  have hinj : Function.Injective (fun D : ι → Fin t → F => Y - D) := by
    intro a b hab
    have h := congrArg (fun D : ι → Fin t → F => Y - D) hab
    have ha : Y - (Y - a) = a := by abel
    have hb : Y - (Y - b) = b := by abel
    rw [ha, hb] at h
    exact h
  have himg : Code.closeCodewordsRel
        ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) Y
        ((e : ℝ) / Fintype.card ι)
      = (fun D => Y - D) '' ↑(univ.filter
          fun D => wt D ≤ e ∧ syn H D = syn H Y) := by
    ext X
    rw [Code.mem_closeCodewordsRel_iff]
    constructor
    · rintro ⟨hXC, hdist⟩
      refine ⟨Y - X, ?_, by abel⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      exact ⟨(relDist_le_iff hn X Y).mp hdist,
        by rw [syn_sub, (mem_code_iff X).mp hXC, sub_zero]⟩
    · rintro ⟨D, hD, rfl⟩
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hD
      obtain ⟨hwt, hsyn⟩ := hD
      refine ⟨?_, ?_⟩
      · rw [mem_code_iff, syn_sub, hsyn, sub_self]
      · rw [relDist_le_iff hn]
        have hDD : Y - (Y - D) = D := by abel
        rw [hDD]
        exact hwt
  calc (Code.closeCodewordsRel ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) Y
          ((e : ℝ) / Fintype.card ι)).encard
      = ((univ.filter fun D => wt D ≤ e ∧ syn H D = syn H Y).card : ℕ∞) := by
        rw [himg, hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
    _ = (Ncnt H e (syn H Y) : ℕ∞) := rfl

-- INTERFACE I0: `Code.Lambda C δ` unfolds (defeq, for `show`) to
-- `⨆ Y, (Code.closeCodewordsRel C Y δ).encard`.
private lemma lambda_eq (ht : 1 ≤ t) (hn : 1 ≤ Fintype.card ι) :
    Code.Lambda ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
        (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) ((e : ℝ) / Fintype.card ι)
      = ⨆ S : Mat F t, (Ncnt H e S : ℕ∞) := by
  clear ht
  show (⨆ Y : ι → Fin t → F,
      (Code.closeCodewordsRel ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
          (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) Y
          ((e : ℝ) / Fintype.card ι)).encard) = _
  apply le_antisymm
  · apply iSup_le
    intro Y
    rw [list_eq hn Y]
    exact le_iSup _ (syn H Y)
  · apply iSup_le
    intro S
    by_cases hS : Ncnt H e S = 0
    · simp [hS]
    · obtain ⟨D, hD⟩ :
          (univ.filter fun D => wt D ≤ e ∧ syn H D = S).Nonempty :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hS)
      simp only [mem_filter, mem_univ, true_and] at hD
      have hlist : (Ncnt H e S : ℕ∞)
          = (Code.closeCodewordsRel
              ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
                (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) D
              ((e : ℝ) / Fintype.card ι)).encard := by
        rw [list_eq hn D, hD.2]
      rw [hlist]
      exact le_iSup _ D
private lemma toInt {S : Mat F t} {M : ℤ} (h : (qC F - 1) * (Qc F t ^ 2 * (Ncnt H e S : ℂ)) = (M : ℂ)) :
    Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) * (Ncnt H e S : ℤ) = M := by
  apply Int.cast_injective (R := ℂ); unfold Ddef; push_cast; linear_combination h
private lemma ncnt_eq {S : Mat F t} {M : ℤ} (h : Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)
      * (Ncnt H e S : ℤ) = M) : Ncnt H e S = (M / Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)).toNat := by
  have hq : (2 : ℤ) ≤ Fintype.card F := by
    exact_mod_cast Fintype.one_lt_card
  have hD : 0 < Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) := by
    unfold Ddef; apply mul_pos
    · linarith
    · apply pow_pos; exact_mod_cast Fintype.card_pos
  have hdiv : M / Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) = (Ncnt H e S : ℤ) := by
    rw [← h, Int.mul_ediv_cancel_left _ (ne_of_gt hD)]
  rw [hdiv, Int.toNat_natCast]
theorem result {F ι : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (t : ℕ) (ht : 1 ≤ t)
    (H : Fin 2 → Module.Dual F (ι → F)) (e : ℕ) (hn : 1 ≤ Fintype.card ι) :
    let q : ℤ := Fintype.card F
    let Q : ℤ := q ^ t
    let n : ℕ := Fintype.card ι
    let P : ℕ → ℤ := fun g => ∑ a ∈ Finset.range (e + 1),
      ∑ b ∈ Finset.range (a + 1), (g.choose b : ℤ) * (Q - 1) ^ b *
        ((n - g).choose (a - b) : ℤ) * (-1 : ℤ) ^ (a - b)
    let g : (Fin 2 → F) → ℕ := fun u => (Finset.univ.filter fun i =>
      H 0 (Pi.single i 1) * u 1 = H 1 (Pi.single i 1) * u 0).card
    let z : ℕ := (Finset.univ.filter fun i =>
      H 0 (Pi.single i 1) = 0 ∧ H 1 (Pi.single i 1) = 0).card
    let A : ℤ := ∑ u ∈ Finset.univ.filter (· ≠ 0), P (g u)
    let D : ℤ := (q - 1) * Q ^ 2
    let M0 : ℤ := (q - 1) * P n + (Q - 1) * A +
      (q - 1) * (Q - 1) * (Q - q) * P z
    let M1 : (Fin 2 → F) → ℤ := fun u => (q - 1) * P n - A +
      (q - 1) * Q * P (g u) + (q - 1) * (q - Q) * P z
    let M2 : ℤ := (q - 1) * P n - A + (q - 1) * q * P z
    Code.Lambda ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
        (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) ((e : ℝ) / n)
      = ((max (max (M0 / D).toNat
          ((Finset.univ.filter (· ≠ 0)).sup fun u => (M1 u / D).toNat))
          (if 2 ≤ t then (M2 / D).toNat else 0) : ℕ) : ℕ∞) := by
  show Code.Lambda ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
        (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) ((e : ℝ) / Fintype.card ι)
      = ((max (max (M0def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) (Fintype.card ι) e H
            / Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)).toNat
          ((Finset.univ.filter (· ≠ 0)).sup fun u => (M1def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)
              (Fintype.card ι) e H u / Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)).toNat))
          (if 2 ≤ t then (M2def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) (Fintype.card ι) e H
              / Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)).toNat else 0) : ℕ) : ℕ∞)
  obtain ⟨χ, hχ⟩ := exists_primitive (F := F); rw [lambda_eq ht hn]; have hle : ∀ {S : Mat F t} {M : ℤ},
      (qC F - 1) * (Qc F t ^ 2 * (Ncnt H e S : ℂ)) = (M : ℂ) → ((M / Ddef (Fintype.card F : ℤ)
          ((Fintype.card F : ℤ) ^ t)).toNat : ℕ∞) ≤ ⨆ S : Mat F t, (Ncnt H e S : ℕ∞) := by
    intro S M h; rw [← ncnt_eq (toInt h)]; exact le_iSup _ S
  apply le_antisymm
  · apply iSup_le; intro S; by_cases hS : S = 0
    · rw [ncnt_eq (toInt (eval0 (H := H) (e := e) χ hχ hS))]; exact_mod_cast le_max_of_le_left (le_max_left _ _)
    by_cases hdir : ∃ a₀ ≠ 0, ∀ k, det a₀ (fun r => S r k) = 0
    · obtain ⟨a₀, ha₀, hd⟩ := hdir; rw [ncnt_eq (toInt (eval1 (H := H) (e := e) χ hχ ha₀ hS hd))]
      exact_mod_cast le_max_of_le_left (le_max_of_le_right (le_sup (mem_filter.mpr ⟨mem_univ a₀, ha₀⟩)))
    · have hS2 : ∀ a ≠ 0, ∃ k, det a (fun r => S r k) ≠ 0 := by
        intro a ha; by_contra hc; push_neg at hc; exact hdir ⟨a, ha, hc⟩
      have ht2 : 2 ≤ t := by
        by_contra hlt; push_neg at hlt; have ht1 : t = 1 := by omega
        subst ht1; obtain ⟨r, k, hrk⟩ : ∃ r k, S r k ≠ 0 := by
          by_contra hc; apply hS; funext r k; by_contra hr; exact hc ⟨r, k, hr⟩
        have hk : k = 0 := Fin.eq_zero k; have ha₀ : (fun r => S r 0) ≠ 0 := by
          intro hcol; apply hrk; rw [hk]; exact congrFun hcol r
        exact hdir ⟨fun r => S r 0, ha₀, fun k => by
          rw [Fin.eq_zero k]; exact det_self _⟩
      rw [ncnt_eq (toInt (eval2 (H := H) (e := e) χ hχ hS2)), if_pos ht2]; exact_mod_cast le_max_right _ _
  · rw [Nat.cast_max, Nat.cast_max]; apply max_le
    · apply max_le
      · exact hle (eval0 (H := H) (e := e) χ hχ (S := 0) rfl)
      · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (univ.filter (· ≠ 0))
          (fun u => (M1def (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t) (Fintype.card ι) e H u
            / Ddef (Fintype.card F : ℤ) ((Fintype.card F : ℤ) ^ t)).toNat) ⟨![1, 0], by simp only [mem_filter, mem_univ, true_and]; intro h; have h0 := congrFun h 0; simp at h0⟩
        have ha0 : a ≠ 0 := (mem_filter.mp ha).2
        refine le_trans (by exact_mod_cast Finset.sup_le hmax)
          (hle (S := outer a (Pi.single ⟨0, ht⟩ (1 : F))) (eval1 (H := H) (e := e) χ hχ ha0 ?_ ?_))
        · intro houter; obtain ⟨r, hr⟩ := exists_coord_ne ha0; have hentry := congrFun (congrFun houter r) ⟨0, ht⟩
          simp [outer, Pi.single_apply] at hentry; exact hr hentry
        · intro k; simp only [outer, det]; ring
    · by_cases ht2 : 2 ≤ t
      · rw [if_pos ht2]; refine hle (S := fun r k => if r.val = k.val then (1 : F) else 0)
          (eval2 (H := H) (e := e) χ hχ ?_); intro a ha; by_cases ha0 : a 0 ≠ 0
        · exact ⟨⟨1, ht2⟩, by simp [det, ha0]⟩
        · have ha1 : a 1 ≠ 0 := a1_ne_of_a0_eq ha ha0; exact ⟨⟨0, ht⟩, by simp [det, ha1]⟩
      · rw [if_neg ht2]; simp

end InterPc2Exact
