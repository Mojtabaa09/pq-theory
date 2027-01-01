import ArkLib.Data.CodingTheory.ProximityGap.Errors
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-!
# Affine-space correlated agreement with proximity loss, for every code length

Setting of pq-theory record #3158: a linear code `C ⊆ F^n` over a finite field with `q` elements
and distance `d`, ArkLib's affine-space generator `x ↦ (1, x)` with `ℓ ≥ 1` free seeds, and radii
with `e = ⌊δ_fld n⌋₊ < t = ⌊δ_int n⌋₊`, `(ℓ + 2) e < d`, `2t + 2 ≤ d`. Under `n ≤ q`, #3158
proves `caError = min(⌊(t+1)/(t+1-e)⌋, q)/q` and leaves `n > q` open.

`AffineLossLong.result` has no hypothesis on `n`. With `ε = caError (AffineSpaceGenerator F ℓ) C
δ_fld δ_int`:
1. `ε` is the largest fraction of points of `F^ℓ` on at least `t + 1 - e` of `t + 1` affine
   hyperplanes (repeats allowed): the code and its length drop out;
2. `min(⌊(t+1)/(t+1-e)⌋, q)/q ≤ ε`;
3. `ε ≤ (t+1)/((t+1-e) q)`;
4. `ε = min(⌊(t+1)/(t+1-e)⌋, q)/q` if `ℓ = 1`, or `t + 1 ≤ q`, or `t + 1 - e` divides `t + 1`;
5. `ε > min(⌊(t+1)/(t+1-e)⌋, q)/q` if `ℓ ≥ 2` and `t + 2 = q (t + 1 - e)`;
6. `ε = (q+1)/(2q)` if `ℓ ≥ 2`, `2 = 0` in `F`, `t = q` and `e = q - 1`.

## Proof map
* `witness`: a family of `t + 1` nonzero affine forms is carried by a stack supported on `t + 1`
  coordinates (row `i` holds the `i`-th coefficients); it has no joint agreement since
  `2t + 2 ≤ d`, and a seed is close as soon as `t + 1 - e` forms vanish at it.
* `forcing` (the argument of #3158 and #2722, proved again here): if the close seeds do not lie
  in a hyperplane, their codewords lie on one affine map with codeword coefficients.
* `upper`: without joint agreement that map differs from the stack on at least `t + 1`
  coordinates; each gives a nonzero affine form, and a close seed is a zero of all but `e`.
* `char_eq`: part 1, from `upper` and `witness`.
* `dc_bound` (double counting, part 3), `trans_bound` with `exists_dir` (a direction transversal
  to at most `q` hyperplanes: the slicing of #3158, now needing only `t + 1 ≤ q`), `par_family`
  (parallel classes, part 2), `pencil_family` (part 5), `oval_family` (part 6: the lines
  `z₁ = 0` and `z₀ + s z₁ = s²` meet every point zero or two times when `2 = 0`).
* `exists_code`: the hypotheses hold for a repetition code at every field size and all `e`, `t`.
-/

open Finset CoreDefinitions ProximityGap

namespace AffineLossLong

variable {ι : Type} [Fintype ι] {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### Bridges to the pinned definitions -/

omit [Fintype ι] [Field F] [Fintype F] [DecidableEq F] in
theorem floor_coe (δ : NNReal) (n : ℕ) : ⌊δ * (n : NNReal)⌋₊ = ⌊(δ : ℝ) * n⌋₊ := by
  refine eq_of_forall_le_iff fun k => ?_
  rw [Nat.le_floor_iff (by positivity), Nat.le_floor_iff (by positivity), ← NNReal.coe_le_coe]
  push_cast
  rfl

omit [Field F] [Fintype F] in
theorem close_iff [Nonempty ι] (C : Set (ι → F)) (w : ι → F) (δ : NNReal) :
    Code.relDistFromCode w C ≤ δ ↔ ∃ v ∈ C, hammingDist w v ≤ ⌊(δ : ℝ) * Fintype.card ι⌋₊ := by
  rw [Code.relDistFromCode_le_iff_distFromCode_le, floor_coe,
    Code.closeToCode_iff_closeToCodeword_of_minDist]

omit [Fintype ι] [Field F] [Fintype F] [DecidableEq F] in
theorem size_iff (δ : NNReal) (s n : ℕ) :
    ((s : NNReal) ≥ (1 - δ) * n) ↔ n - s ≤ ⌊(δ : ℝ) * n⌋₊ := by
  rw [ge_iff_le, ← Code.relDist_floor_bound_iff_complement_bound, floor_coe]
  omega

omit [Fintype F] in
/-- A codeword that vanishes off a set of fewer than `d` coordinates is zero. -/
theorem eq_zero_of_support (C : LinearCode ι F) {w : ι → F} (hw : w ∈ C) (T : Finset ι)
    (hT : ∀ j, j ∉ T → w j = 0) (h : #T < Code.dist (C : Set (ι → F))) : w = 0 := by
  refine Code.eq_of_lt_dist (C := (C : Set (ι → F))) hw C.zero_mem (lt_of_le_of_lt ?_ h)
  refine card_le_card fun j hj => ?_
  by_contra hjT
  simp [hT j hjT] at hj

/-- The affine combination `u₀ + ∑ₖ zₖ • uₖ₊₁` of a stack. -/
def comb (ℓ : ℕ) (u : Fin (ℓ + 1) → ι → F) (z : Fin ℓ → F) : ι → F :=
  u 0 + ∑ k, z k • u k.succ

omit [Fintype ι] [Fintype F] [DecidableEq F] in
theorem gen_eq (ℓ : ℕ) (u : Fin (ℓ + 1) → ι → F) (x : Fin ℓ → F) :
    ∑ j, AffineSpaceGenerator F ℓ x j • u j = comb ℓ u x := by
  simp [AffineSpaceGenerator, Fin.sum_univ_succ, comb]

omit [Fintype ι] [Fintype F] [DecidableEq F] in
theorem comb_apply (ℓ : ℕ) (u : Fin (ℓ + 1) → ι → F) (z : Fin ℓ → F) (j : ι) :
    comb ℓ u z j = u 0 j + ∑ k, z k * u k.succ j := by
  simp [comb, Finset.sum_apply]

/-! ### Lower bound: a stack that carries a given family of affine forms -/

omit [Fintype F] in
/-- **Witness.** Given `t + 1` nonzero affine forms on the seed space, there is a stack with no
joint agreement at radius `δ_int` whose combination is `δ_fld`-close at every seed where at least
`t + 1 - e` of the forms vanish. The stack lives on `t + 1` coordinates, one per form. -/
theorem witness [Nonempty ι] (C : LinearCode ι F) (δf δi : NNReal) (ℓ e t : ℕ)
    (he : e = ⌊(δf : ℝ) * Fintype.card ι⌋₊) (ht : t = ⌊(δi : ℝ) * Fintype.card ι⌋₊)
    (hd2 : 2 * t + 2 ≤ Code.dist (C : Set (ι → F)))
    (a : Fin (t + 1) → Fin ℓ → F) (b : Fin (t + 1) → F) (ha : ∀ i, a i ≠ 0) :
    ∃ U : Fin (ℓ + 1) → ι → F, ¬ Code.jointAgreement (C : Set (ι → F)) δi U ∧
      ∀ z : Fin ℓ → F, t + 1 - e ≤ #{i | a i ⬝ᵥ z = b i} →
        Code.relDistFromCode (comb ℓ U z) (C : Set (ι → F)) ≤ δf := by
  classical
  have hdn : Code.dist (C : Set (ι → F)) ≤ Fintype.card ι := Code.dist_le_card _
  obtain ⟨g⟩ : Nonempty (Fin (t + 1) ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  let coef : Fin (t + 1) → Fin (ℓ + 1) → F := fun s => Fin.cons (-(b s)) (a s)
  let U : Fin (ℓ + 1) → ι → F := fun i j => ∑ s, if g s = j then coef s i else 0
  have hUg : ∀ i s, U i (g s) = coef s i := by
    intro i s
    show (∑ s', if g s' = g s then coef s' i else 0) = coef s i
    rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hne
      exact ite_eq_right (fun h => hne (g.injective h))
    · simp
  have hU0 : ∀ i j, j ∉ Set.range g → U i j = 0 := by
    intro i j hj
    show (∑ s, if g s = j then coef s i else 0) = 0
    refine Finset.sum_eq_zero fun s _ => ?_
    refine ite_eq_right ?_
    rintro rfl
    exact hj ⟨s, rfl⟩
  have hcomb : ∀ z s, comb ℓ U z (g s) = a s ⬝ᵥ z - b s := by
    intro z s
    rw [comb_apply, hUg]
    simp only [hUg, coef, Fin.cons_zero, Fin.cons_succ, dotProduct]
    rw [neg_add_eq_sub]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hcomb0 : ∀ z j, j ∉ Set.range g → comb ℓ U z j = 0 := by
    intro z j hj
    rw [comb_apply, hU0 _ _ hj]
    simp [hU0 _ _ hj]
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨S, hS, v, hv⟩
    rw [size_iff, ← ht] at hS
    have hv0 : ∀ i, v i = 0 := by
      intro i
      refine eq_zero_of_support C (hv i).1 (Sᶜ ∪ univ.map g) (fun j hj => ?_) ?_
      · simp only [mem_union, mem_compl, mem_map, mem_univ, true_and, not_or, not_not,
          not_exists] at hj
        have h1 := (hv i).2 hj.1
        simp only [mem_filter, mem_univ, true_and] at h1
        rw [h1]
        exact hU0 i j (by rintro ⟨s, rfl⟩; exact hj.2 s rfl)
      · calc #(Sᶜ ∪ univ.map g) ≤ #Sᶜ + #(univ.map g) := card_union_le _ _
          _ ≤ t + (t + 1) := by
              rw [card_compl, card_map, card_univ, Fintype.card_fin]; omega
          _ < _ := by omega
    have hout : ∀ s, g s ∉ S := by
      intro s hs
      obtain ⟨k, hk⟩ : ∃ k, a s k ≠ 0 := by
        by_contra h
        push Not at h
        exact ha s (funext h)
      have h1 := (hv k.succ).2 hs
      simp only [mem_filter, mem_univ, true_and] at h1
      rw [hv0, hUg] at h1
      simp only [coef, Fin.cons_succ, Pi.zero_apply] at h1
      exact hk h1.symm
    have h2 : #(univ.map g) ≤ #Sᶜ := card_le_card fun j hj => by
      simp only [mem_map, mem_univ, true_and] at hj
      obtain ⟨s, rfl⟩ := hj
      simpa using hout s
    rw [card_map, card_univ, Fintype.card_fin, card_compl] at h2
    omega
  · intro z hz
    rw [close_iff, ← he]
    refine ⟨0, C.zero_mem, ?_⟩
    have hsub : (univ.filter fun j => comb ℓ U z j ≠ (0 : ι → F) j) ⊆
        (univ.filter fun s => ¬ (a s ⬝ᵥ z = b s)).map g := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and, Pi.zero_apply] at hj
      by_cases hr : j ∈ Set.range g
      · obtain ⟨s, rfl⟩ := hr
        simp only [mem_map, mem_filter, mem_univ, true_and]
        refine ⟨s, fun h => hj ?_, rfl⟩
        rw [hcomb, h, sub_self]
      · exact absurd (hcomb0 z j hr) hj
    have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (t + 1))))
      (fun s => a s ⬝ᵥ z = b s)
    rw [card_univ, Fintype.card_fin] at hsplit
    calc hammingDist (comb ℓ U z) 0
        ≤ #((univ.filter fun s => ¬ (a s ⬝ᵥ z = b s)).map g) := card_le_card hsub
      _ = #(univ.filter fun s => ¬ (a s ⬝ᵥ z = b s)) := card_map _
      _ ≤ e := by omega

/-! ### Upper bound: forcing one affine codeword map, then reading off the forms -/

/-- **Forcing** (the argument of #3158 and #2722). If the differences of the close seeds span the
seed space and `(ℓ + 2) e < d`, the codewords of all close seeds lie on one affine map with codeword
coefficients. -/
theorem forcing (C : LinearCode ι F) (ℓ : ℕ) (u : Fin (ℓ + 1) → ι → F) (e : ℕ)
    (Z : Finset (Fin ℓ → F)) (c : (Fin ℓ → F) → ι → F)
    (hc : ∀ z ∈ Z, c z ∈ C)
    (hcd : ∀ z ∈ Z, hammingDist (comb ℓ u z) (c z) ≤ e)
    (hd : (ℓ + 2) * e < Code.dist (C : Set (ι → F)))
    (z0 : Fin ℓ → F) (hz0 : z0 ∈ Z)
    (hspan : Submodule.span F ((fun z => z - z0) '' (Z : Set (Fin ℓ → F))) = ⊤) :
    ∃ w : Fin (ℓ + 1) → ι → F, (∀ i, w i ∈ C) ∧ ∀ z ∈ Z, c z = comb ℓ w z := by
  classical
  obtain ⟨b, hbs, hbspan, hli⟩ :=
    exists_linearIndependent F ((fun z => z - z0) '' (Z : Set (Fin ℓ → F)))
  rw [hspan] at hbspan
  have : Fintype b := Fintype.ofFinite b
  let B : Module.Basis b F (Fin ℓ → F) :=
    Module.Basis.mk hli (by rw [Subtype.range_coe]; exact hbspan.ge)
  have hcard : Fintype.card b = ℓ := by
    have h := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  have hbZ : ∀ x : b, x.1 + z0 ∈ Z := by
    intro x
    obtain ⟨z, hz, hzx⟩ := hbs x.2
    have h1 : x.1 + z0 = z := by rw [← hzx]; simp
    rw [h1]; exact hz
  let L : (Fin ℓ → F) →ₗ[F] (ι → F) := Fintype.linearCombination F (fun k => u k.succ)
  have hL : ∀ z, comb ℓ u z = u 0 + L z := by
    intro z
    simp [comb, L, Fintype.linearCombination_apply]
  let φ : (Fin ℓ → F) →ₗ[F] (ι → F) := B.constr F (fun x : b => c (x.1 + z0) - c z0)
  have hφ : ∀ y, φ y = ∑ x : b, B.equivFun y x • (c (x.1 + z0) - c z0) :=
    fun y => Module.Basis.constr_apply_fintype F B _ y
  have hφC : ∀ y, φ y ∈ C := by
    intro y
    rw [hφ]
    exact C.sum_mem fun x _ => C.smul_mem _ (C.sub_mem (hc _ (hbZ x)) (hc _ hz0))
  let w : Fin (ℓ + 1) → ι → F :=
    Fin.cons (c z0 - φ z0) (fun k => φ (fun j => if k = j then 1 else 0))
  have hwcomb : ∀ z, comb ℓ w z = c z0 + φ (z - z0) := by
    intro z
    have hz' : φ z = ∑ k, z k • φ (fun j => if k = j then 1 else 0) := by
      conv_lhs => rw [pi_eq_sum_univ z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
    simp only [comb, w, Fin.cons_zero, Fin.cons_succ]
    rw [← hz', map_sub]
    abel
  refine ⟨w, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact C.sub_mem (hc _ hz0) (hφC z0)
    · exact hφC _
  · intro z hz
    rw [hwcomb]
    have hΔC : c z - (c z0 + φ (z - z0)) ∈ C :=
      C.sub_mem (hc z hz) (C.add_mem (hc _ hz0) (hφC _))
    let supp : (Fin ℓ → F) → Finset ι := fun z' => univ.filter fun j => comb ℓ u z' j ≠ c z' j
    have hsupp : ∀ z' ∈ Z, #(supp z') ≤ e := fun z' hz' => hcd z' hz'
    let T : Finset ι := supp z ∪ supp z0 ∪ univ.biUnion fun x : b => supp (x.1 + z0)
    have hT : #T ≤ (ℓ + 2) * e := by
      have h1 : #(univ.biUnion fun x : b => supp (x.1 + z0)) ≤ ℓ * e := by
        refine card_biUnion_le.trans ?_
        calc ∑ x : b, #(supp (x.1 + z0)) ≤ ∑ _x : b, e :=
              Finset.sum_le_sum fun x _ => hsupp _ (hbZ x)
          _ = ℓ * e := by rw [Finset.sum_const, card_univ, hcard, smul_eq_mul]
      have h2 := hsupp z hz
      have h3 := hsupp z0 hz0
      have h4 : #T ≤ #(supp z) + #(supp z0) + #(univ.biUnion fun x : b => supp (x.1 + z0)) :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have h5 : (ℓ + 2) * e = e + e + ℓ * e := by ring
      omega
    have hvan : ∀ j, j ∉ T → (c z - (c z0 + φ (z - z0))) j = 0 := by
      intro j hj
      simp only [T, supp, mem_union, mem_biUnion, mem_univ, true_and, mem_filter, not_or,
        not_exists, not_not] at hj
      obtain ⟨⟨hjz, hjz0⟩, hjb⟩ := hj
      have hLx : ∀ x : b, (L x.1) j = c (x.1 + z0) j - c z0 j := by
        intro x
        rw [← hjb x, ← hjz0, hL, hL, map_add]
        simp
      have hy : (φ (z - z0)) j = (L (z - z0)) j := by
        rw [hφ]
        conv_rhs => rw [← B.sum_equivFun (z - z0), map_sum]
        simp only [Finset.sum_apply, Pi.smul_apply, map_smul, Pi.sub_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Module.Basis.mk_apply, hLx]
      have hLz : (L (z - z0)) j = c z j - c z0 j := by
        rw [← hjz, ← hjz0, hL, hL, map_sub]
        simp
      simp only [Pi.sub_apply, Pi.add_apply, hy, hLz]
      ring
    exact sub_eq_zero.1 (eq_zero_of_support C hΔC T hvan (lt_of_le_of_lt hT hd))

/-- **Upper bound.** A stack with no joint agreement at radius `δ_int` yields `t + 1` nonzero affine
forms such that every seed at which the combination is `δ_fld`-close lies on at least `t + 1 - e`
of their zero sets. -/
theorem upper [Nonempty ι] (C : LinearCode ι F) (δf δi : NNReal) (ℓ e t : ℕ)
    (he : e = ⌊(δf : ℝ) * Fintype.card ι⌋₊) (ht : t = ⌊(δi : ℝ) * Fintype.card ι⌋₊)
    (hℓ : 1 ≤ ℓ) (hd : (ℓ + 2) * e < Code.dist (C : Set (ι → F)))
    (u : Fin (ℓ + 1) → ι → F) (hnj : ¬ Code.jointAgreement (C : Set (ι → F)) δi u) :
    ∃ (a : Fin (t + 1) → Fin ℓ → F) (b : Fin (t + 1) → F), (∀ i, a i ≠ 0) ∧
      ∀ z : Fin ℓ → F, Code.relDistFromCode (comb ℓ u z) (C : Set (ι → F)) ≤ δf →
        t + 1 - e ≤ #{i | a i ⬝ᵥ z = b i} := by
  classical
  let k0 : Fin ℓ := ⟨0, hℓ⟩
  have hst : (Pi.single k0 (1 : F) : Fin ℓ → F) ≠ 0 := by
    intro h
    have h1 := congrFun h k0
    simp at h1
  set Z := (univ : Finset (Fin ℓ → F)).filter
    (fun x => Code.relDistFromCode (comb ℓ u x) (C : Set (ι → F)) ≤ δf) with hZ
  have hb : ∀ z ∈ Z, ∃ c ∈ C, hammingDist (comb ℓ u z) c ≤ e := by
    intro z hz
    rw [he]
    exact (close_iff (C : Set (ι → F)) _ δf).1 (mem_filter.1 hz).2
  choose! c hc hcd using hb
  have hmemZ : ∀ z, Code.relDistFromCode (comb ℓ u z) (C : Set (ι → F)) ≤ δf → z ∈ Z :=
    fun z hz => mem_filter.2 ⟨mem_univ _, hz⟩
  by_cases hne : Z.Nonempty
  swap
  · exact ⟨fun _ => Pi.single k0 1, fun _ => 0, fun _ => hst,
      fun z hz => absurd ⟨z, hmemZ z hz⟩ hne⟩
  obtain ⟨z0, hz0⟩ := hne
  by_cases hspan : Submodule.span F ((fun z => z - z0) '' (Z : Set (Fin ℓ → F))) = ⊤
  swap
  · obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hspan)
    let af : Fin ℓ → F := fun k => f (fun j => if k = j then 1 else 0)
    have hfa : ∀ x, f x = af ⬝ᵥ x := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp only [dotProduct, af, smul_eq_mul]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have haf : af ≠ 0 := by
      intro h
      apply hf0
      refine LinearMap.ext fun x => ?_
      rw [hfa, h]
      simp
    refine ⟨fun _ => af, fun _ => af ⬝ᵥ z0, fun _ => haf, fun z hz => ?_⟩
    have hzker : f (z - z0) = 0 := hfle (Submodule.subset_span ⟨z, hmemZ z hz, rfl⟩)
    have heq : af ⬝ᵥ z = af ⬝ᵥ z0 := by
      rw [hfa, dotProduct_sub, sub_eq_zero] at hzker
      exact hzker
    simp [heq]
  · obtain ⟨w, hwC, hw⟩ := forcing C ℓ u e Z c hc hcd hd z0 hz0 hspan
    set M := (univ : Finset ι).filter (fun j => ∃ i, u i j ≠ w i j) with hM
    have hMcard : t + 1 ≤ #M := by
      by_contra hlt
      push Not at hlt
      apply hnj
      refine ⟨Mᶜ, ?_, w, fun i => ⟨hwC i, fun j hj => ?_⟩⟩
      · rw [size_iff, ← ht, card_compl]
        have h1 := card_le_univ M
        omega
      · simp only [hM, mem_compl, mem_filter, mem_univ, true_and, not_exists, not_not] at hj
        simp [hj i]
    obtain ⟨T, hTM, hTc⟩ := exists_subset_card_eq hMcard
    let g : Fin (t + 1) ≃ T := (T.equivFinOfCardEq hTc).symm
    let row : Fin (t + 1) → Fin ℓ → F := fun s k => u k.succ (g s).1 - w k.succ (g s).1
    let a' : Fin (t + 1) → Fin ℓ → F := fun s => if row s = 0 then Pi.single k0 1 else row s
    let b' : Fin (t + 1) → F := fun s => if row s = 0 then 0 else -(u 0 (g s).1 - w 0 (g s).1)
    refine ⟨a', b', fun s => ?_, fun z hz => ?_⟩
    · show (if row s = 0 then Pi.single k0 1 else row s) ≠ 0
      split_ifs with h
      · exact hst
      · exact h
    · have hzZ := hmemZ z hz
      have hdist := hcd z hzZ
      rw [hw z hzZ] at hdist
      have key : ∀ s, comb ℓ u z (g s).1 - comb ℓ w z (g s).1 =
          (u 0 (g s).1 - w 0 (g s).1) + row s ⬝ᵥ z := by
        intro s
        simp only [comb_apply, dotProduct, row]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      have hinj : #(univ.filter fun s : Fin (t + 1) => ¬ (a' s ⬝ᵥ z = b' s)) ≤ e := by
        refine le_trans ?_ hdist
        refine card_le_card_of_injOn (fun s => (g s).1) (fun s hs => ?_)
          (fun s _ s' _ h => g.injective (Subtype.ext h))
        have hs' : ¬ (a' s ⬝ᵥ z = b' s) := by simpa using hs
        refine mem_filter.2 ⟨mem_univ _, fun heq => ?_⟩
        have hzero : (u 0 (g s).1 - w 0 (g s).1) + row s ⬝ᵥ z = 0 := by
          rw [← key, heq, sub_self]
        by_cases hr : row s = 0
        · have hjM : (g s).1 ∈ M := hTM (g s).2
          obtain ⟨i, hi⟩ := (mem_filter.1 hjM).2
          rw [hr, zero_dotProduct, add_zero] at hzero
          refine Fin.cases (fun hi0 => hi0 (sub_eq_zero.1 hzero)) (fun k hik => ?_) i hi
          exact hik (sub_eq_zero.1 (congrFun hr k))
        · apply hs'
          show (if row s = 0 then Pi.single k0 1 else row s) ⬝ᵥ z =
            (if row s = 0 then 0 else -(u 0 (g s).1 - w 0 (g s).1))
          rw [ite_eq_right hr, ite_eq_right hr]
          linear_combination hzero
      have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (t + 1))))
        (fun s => a' s ⬝ᵥ z = b' s)
      rw [card_univ, Fintype.card_fin] at hsplit
      omega

/-! ### Counting points of the seed space on hyperplanes -/

section Count

variable {I : Type} [Fintype I]

omit [DecidableEq F] in
/-- Summing a count over all lines in a fixed direction counts every point `|F|` times. -/
theorem slice_sum (ℓ : ℕ) (P : (Fin ℓ → F) → Prop) [DecidablePred P] (v : Fin ℓ → F) :
    ∑ z : Fin ℓ → F, #(univ.filter fun s : F => P (z + s • v)) =
      Fintype.card F * #(univ.filter P) := by
  simp only [card_filter]
  rw [Finset.sum_comm]
  have h : ∀ s : F, (∑ z : Fin ℓ → F, if P (z + s • v) then 1 else 0) =
      ∑ z : Fin ℓ → F, if P z then 1 else 0 :=
    fun s => Fintype.sum_equiv (Equiv.addRight (s • v)) _ _ (fun z => rfl)
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_const, card_univ, smul_eq_mul]

/-- A line in a direction `v` with `a ⬝ᵥ v ≠ 0` meets the hyperplane `a ⬝ᵥ z = β` exactly once. -/
theorem unique_sol (ℓ : ℕ) (a v z : Fin ℓ → F) (β : F) (hv : a ⬝ᵥ v ≠ 0) :
    #(univ.filter fun s : F => a ⬝ᵥ (z + s • v) = β) = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(β - a ⬝ᵥ z) / (a ⬝ᵥ v), ?_⟩
  ext s
  simp only [mem_filter, mem_univ, true_and, mem_singleton, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  constructor
  · intro h
    rw [eq_div_iff hv]
    linear_combination h
  · rintro rfl
    rw [div_mul_cancel₀ _ hv]
    ring

/-- A hyperplane of `F^ℓ` has `|F|^(ℓ-1)` points, stated as `|F| · #H = |F|^ℓ`. -/
theorem card_hyperplane (ℓ : ℕ) (a : Fin ℓ → F) (β : F) (ha : a ≠ 0) :
    Fintype.card F * #(univ.filter fun z : Fin ℓ → F => a ⬝ᵥ z = β) = Fintype.card F ^ ℓ := by
  obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hv : a ⬝ᵥ (Pi.single k 1) ≠ 0 := by
    rw [dotProduct_single, mul_one]
    exact hk
  rw [← slice_sum ℓ (fun z => a ⬝ᵥ z = β) (Pi.single k 1)]
  simp only [unique_sol ℓ a _ _ β hv, Finset.sum_const, card_univ, smul_eq_mul, mul_one]
  rw [Fintype.card_fun, Fintype.card_fin]

/-- **Double counting.** The points on at least `r` of the hyperplanes number at most
`|I| · |F|^(ℓ-1) / r`. -/
theorem dc_bound (ℓ r : ℕ) (a : I → Fin ℓ → F) (b : I → F) (ha : ∀ i, a i ≠ 0) :
    #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) * r *
      Fintype.card F ≤ Fintype.card I * Fintype.card F ^ ℓ := by
  have h1 : #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) * r
      ≤ ∑ i : I, #(univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = b i) := by
    calc #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) * r
        = ∑ z ∈ univ.filter (fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)),
            r := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ univ.filter (fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)),
            #(univ.filter fun i => a i ⬝ᵥ z = b i) :=
          Finset.sum_le_sum fun z hz => (mem_filter.1 hz).2
      _ ≤ ∑ z : Fin ℓ → F, #(univ.filter fun i => a i ⬝ᵥ z = b i) :=
          Finset.sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ i : I, #(univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = b i) := by
          simp only [card_filter]
          exact Finset.sum_comm
  calc #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) * r *
        Fintype.card F
      ≤ (∑ i : I, #(univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = b i)) * Fintype.card F :=
        Nat.mul_le_mul_right _ h1
    _ = ∑ i : I, Fintype.card F * #(univ.filter fun z : Fin ℓ → F => a i ⬝ᵥ z = b i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = Fintype.card I * Fintype.card F ^ ℓ := by
        simp only [card_hyperplane ℓ _ _ (ha _), Finset.sum_const, card_univ, smul_eq_mul]

/-- On a line transversal to every hyperplane, at most `|I| / r` points lie on `r` of them. -/
theorem line_bound (ℓ r : ℕ) (a : I → Fin ℓ → F) (b : I → F) (v : Fin ℓ → F)
    (hv : ∀ i, a i ⬝ᵥ v ≠ 0) (z : Fin ℓ → F) :
    #(univ.filter fun s : F => r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + s • v) = b i)) * r ≤
      Fintype.card I := by
  calc #(univ.filter fun s : F => r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + s • v) = b i)) * r
      = ∑ s ∈ univ.filter (fun s : F => r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + s • v) = b i)),
          r := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ s ∈ univ.filter (fun s : F => r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + s • v) = b i)),
          #(univ.filter fun i => a i ⬝ᵥ (z + s • v) = b i) :=
        Finset.sum_le_sum fun s hs => (mem_filter.1 hs).2
    _ ≤ ∑ s : F, #(univ.filter fun i => a i ⬝ᵥ (z + s • v) = b i) :=
        Finset.sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ i : I, #(univ.filter fun s : F => a i ⬝ᵥ (z + s • v) = b i) := by
        simp only [card_filter]
        exact Finset.sum_comm
    _ = Fintype.card I := by
        simp only [unique_sol ℓ _ v z _ (hv _), Finset.sum_const, card_univ, smul_eq_mul, mul_one]

/-- **Transversal slicing.** With a direction transversal to all the hyperplanes, the points on at
least `r` of them number at most `min(|I| / r, |F|) · |F|^(ℓ-1)`. -/
theorem trans_bound (ℓ r : ℕ) (hr : 0 < r) (a : I → Fin ℓ → F) (b : I → F) (v : Fin ℓ → F)
    (hv : ∀ i, a i ⬝ᵥ v ≠ 0) :
    Fintype.card F * #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i))
      ≤ min (Fintype.card I / r) (Fintype.card F) * Fintype.card F ^ ℓ := by
  rw [← slice_sum ℓ (fun z => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) v]
  calc ∑ z : Fin ℓ → F,
        #(univ.filter fun s : F => r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + s • v) = b i))
      ≤ ∑ _z : Fin ℓ → F, min (Fintype.card I / r) (Fintype.card F) :=
        Finset.sum_le_sum fun z _ =>
          le_min ((Nat.le_div_iff_mul_le hr).2 (line_bound ℓ r a b v hv z)) (card_le_univ _)
    _ = min (Fintype.card I / r) (Fintype.card F) * Fintype.card F ^ ℓ := by
        rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- At most `|F|` hyperplane directions do not cover the seed space: a transversal direction
exists (the count of #3158, here for any index set of at most `|F|` forms). -/
theorem exists_dir (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (a : I → Fin ℓ → F) (ha : ∀ i, a i ≠ 0)
    (hI : Fintype.card I ≤ Fintype.card F) : ∃ v : Fin ℓ → F, ∀ i, a i ⬝ᵥ v ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  have hH : ∀ i, #(univ.filter fun v : Fin (n + 1) → F => a i ⬝ᵥ v = 0) = Fintype.card F ^ n := by
    intro i
    have h := card_hyperplane (n + 1) (a i) 0 (ha i)
    rw [pow_succ'] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  have hcov : (univ : Finset (Fin (n + 1) → F)).erase 0 ⊆
      univ.biUnion fun i : I => (univ.filter fun v : Fin (n + 1) → F => a i ⬝ᵥ v = 0).erase 0 := by
    intro v hv
    obtain ⟨i, hi⟩ := hcon v
    exact mem_biUnion.2 ⟨i, mem_univ _,
      mem_erase.2 ⟨(mem_erase.1 hv).1, mem_filter.2 ⟨mem_univ _, hi⟩⟩⟩
  have h1 := (card_le_card hcov).trans card_biUnion_le
  have h2 : ∀ i : I, #((univ.filter fun v : Fin (n + 1) → F => a i ⬝ᵥ v = 0).erase 0) =
      Fintype.card F ^ n - 1 := by
    intro i
    have h0 : (0 : Fin (n + 1) → F) ∈ univ.filter (fun v : Fin (n + 1) → F => a i ⬝ᵥ v = 0) :=
      mem_filter.2 ⟨mem_univ _, dotProduct_zero _⟩
    rw [card_erase_of_mem h0, hH]
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_fin,
    Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_const, card_univ, smul_eq_mul, pow_succ'] at h1
  have hQ : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow _ _ (by omega)
  have h3 : Fintype.card I * (Fintype.card F ^ n - 1) ≤
      Fintype.card F * (Fintype.card F ^ n - 1) := Nat.mul_le_mul_right _ hI
  have h4 : Fintype.card F * (Fintype.card F ^ n - 1) =
      Fintype.card F * Fintype.card F ^ n - Fintype.card F := by
    rw [Nat.mul_sub, mul_one]
  have h5 : Fintype.card F ≤ Fintype.card F * Fintype.card F ^ n := Nat.le_mul_of_pos_right _ hQ
  omega

omit [Fintype F] [DecidableEq F] [Fintype I] in
/-- In dimension one every nonzero form is transversal to the only direction. -/
theorem exists_dir_one (a : I → Fin 1 → F) (ha : ∀ i, a i ≠ 0) :
    ∃ v : Fin 1 → F, ∀ i, a i ⬝ᵥ v ≠ 0 := by
  refine ⟨fun _ => 1, fun i h => ha i ?_⟩
  funext k
  rw [Subsingleton.elim k 0]
  simpa [dotProduct] using h

end Count

/-! ### Families of hyperplanes -/

/-- The number of seeds that lie on at least `r` of the hyperplanes `a i ⬝ᵥ z = b i`. -/
abbrev cnt {I : Type} [Fintype I] (ℓ r : ℕ) (a : I → Fin ℓ → F) (b : I → F) : ℕ :=
  #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i))

/-- Reindexing a family along a bijection does not change the count. -/
theorem cnt_reindex {I J : Type} [Fintype I] [Fintype J] (σ : J ≃ I) (ℓ r : ℕ)
    (a : I → Fin ℓ → F) (b : I → F) :
    cnt ℓ r (fun j => a (σ j)) (fun j => b (σ j)) = cnt ℓ r a b := by
  have h : ∀ z : Fin ℓ → F, #(univ.filter fun j : J => a (σ j) ⬝ᵥ z = b (σ j)) =
      #(univ.filter fun i : I => a i ⬝ᵥ z = b i) :=
    fun z => Finset.card_equiv σ (fun j => by simp)
  simp only [cnt, h]

/-- **Parallel hyperplanes.** `min(m / r, |F|)` parallel classes, each taken `r` times, put
`min(m / r, |F|) · |F|^(ℓ-1)` seeds on at least `r` of `m` hyperplanes. -/
theorem par_family (ℓ m r : ℕ) (hℓ : 1 ≤ ℓ) (hr : 0 < r) :
    ∃ (a : Fin m → Fin ℓ → F) (b : Fin m → F), (∀ i, a i ≠ 0) ∧
      min (m / r) (Fintype.card F) * Fintype.card F ^ ℓ ≤ Fintype.card F * cnt ℓ r a b := by
  classical
  have hqpos : 0 < Fintype.card F := Fintype.card_pos
  let k0 : Fin ℓ := ⟨0, hℓ⟩
  have hst : (Pi.single k0 (1 : F) : Fin ℓ → F) ≠ 0 := by
    intro h
    have h1 := congrFun h k0
    simp at h1
  let φ : ℕ → F := fun j => (Fintype.equivFin F).symm ⟨j % Fintype.card F, Nat.mod_lt _ hqpos⟩
  have hφ : ∀ j j', j < Fintype.card F → j' < Fintype.card F → φ j = φ j' → j = j' := by
    intro j j' hj hj' h
    have h1 := congrArg Fin.val ((Fintype.equivFin F).symm.injective h)
    simpa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] using h1
  let a : Fin m → Fin ℓ → F := fun _ => Pi.single k0 1
  let b : Fin m → F := fun i => φ (i.val / r)
  refine ⟨a, b, fun _ => hst, ?_⟩
  have hval : ∀ (z : Fin ℓ → F) (s : F) (i : Fin m),
      a i ⬝ᵥ (z + s • Pi.single k0 1) = z k0 + s := by
    intro z s i
    show Pi.single k0 (1 : F) ⬝ᵥ (z + s • Pi.single k0 1) = z k0 + s
    rw [single_dotProduct, one_mul]
    simp
  have hline : ∀ z : Fin ℓ → F, min (m / r) (Fintype.card F) ≤
      #(univ.filter fun s : F =>
        r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + s • Pi.single k0 1) = b i)) := by
    intro z
    have hinj : #(univ : Finset (Fin (min (m / r) (Fintype.card F)))) ≤
        #(univ.filter fun s : F =>
          r ≤ #(univ.filter fun i => a i ⬝ᵥ (z + s • Pi.single k0 1) = b i)) := by
      refine card_le_card_of_injOn (fun j => φ j.val - z k0) (fun j _ => ?_)
        (fun j _ j' _ h => ?_)
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have hj1 : j.val < m / r := lt_of_lt_of_le j.2 (min_le_left _ _)
        have hjm : r * j.val + r ≤ m := by
          have h1 : (j.val + 1) * r ≤ m := (Nat.le_div_iff_mul_le hr).1 hj1
          calc r * j.val + r = (j.val + 1) * r := by ring
            _ ≤ m := h1
        have hinj2 : #(univ : Finset (Fin r)) ≤
            #(univ.filter fun i : Fin m =>
              a i ⬝ᵥ (z + (φ j.val - z k0) • Pi.single k0 1) = b i) := by
          have hlt : ∀ x : Fin r, r * j.val + x.val < m := fun x => by
            have h1 := x.2
            omega
          refine card_le_card_of_injOn
            (fun x : Fin r => (⟨r * j.val + x.val, hlt x⟩ : Fin m))
            (fun x _ => ?_) (fun x _ x' _ h => ?_)
          · refine mem_filter.2 ⟨mem_univ _, ?_⟩
            rw [hval z (φ j.val - z k0) ⟨r * j.val + x.val, hlt x⟩]
            show z k0 + (φ j.val - z k0) = φ ((r * j.val + x.val) / r)
            rw [Nat.mul_add_div hr, Nat.div_eq_of_lt x.2, add_zero]
            ring
          · have h1 := congrArg Fin.val h
            simp only at h1
            exact Fin.ext (by omega)
        simpa using hinj2
      · have h1 : φ j.val = φ j'.val := sub_left_injective h
        have hjq : j.val < Fintype.card F := lt_of_lt_of_le j.2 (min_le_right _ _)
        have hjq' : j'.val < Fintype.card F := lt_of_lt_of_le j'.2 (min_le_right _ _)
        exact Fin.ext (hφ _ _ hjq hjq' h1)
    simpa using hinj
  show _ ≤ Fintype.card F *
    #(univ.filter fun z : Fin ℓ → F => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i))
  rw [← slice_sum ℓ (fun z => r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i)) (Pi.single k0 1)]
  calc min (m / r) (Fintype.card F) * Fintype.card F ^ ℓ
      = ∑ _z : Fin ℓ → F, min (m / r) (Fintype.card F) := by
        rw [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun z _ => hline z

/-- **A weighted pencil.** For `m + 1 = |F| · r`, `r ≥ 2`, `ℓ ≥ 2`: the `|F|` lines `z₁ = s z₀`
through the origin, each taken `r - 1` times, and the `|F| - 1` lines `z₀ = c`, `c ≠ 0`, put every
seed with `z₀ ≠ 0` and the origin on at least `r` of the `m` hyperplanes: more than
`(|F| - 1) · |F|^(ℓ-1)` seeds. -/
theorem pencil_family (ℓ m r : ℕ) (hℓ : 2 ≤ ℓ) (hr : 2 ≤ r) (hm : m + 1 = Fintype.card F * r) :
    ∃ (a : Fin m → Fin ℓ → F) (b : Fin m → F), (∀ i, a i ≠ 0) ∧
      (Fintype.card F - 1) * Fintype.card F ^ ℓ + Fintype.card F ≤
        Fintype.card F * cnt ℓ r a b := by
  classical
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  let k0 : Fin ℓ := ⟨0, by omega⟩
  let k1 : Fin ℓ := ⟨1, by omega⟩
  have hk : k1 ≠ k0 := by
    intro h
    have h1 := congrArg Fin.val h
    simp [k0, k1] at h1
  have hst : (Pi.single k0 (1 : F) : Fin ℓ → F) ≠ 0 := by
    intro h
    have h1 := congrFun h k0
    simp at h1
  let aI : (F × Fin (r - 1)) ⊕ Fˣ → Fin ℓ → F :=
    Sum.elim (fun p => Pi.single k1 1 - p.1 • Pi.single k0 1) (fun _ => Pi.single k0 1)
  let bI : (F × Fin (r - 1)) ⊕ Fˣ → F := Sum.elim (fun _ => 0) (fun c => (c : F))
  have hdotl : ∀ (p : F × Fin (r - 1)) (z : Fin ℓ → F),
      aI (Sum.inl p) ⬝ᵥ z = z k1 - p.1 * z k0 := by
    intro p z
    show (Pi.single k1 1 - p.1 • Pi.single k0 1) ⬝ᵥ z = z k1 - p.1 * z k0
    rw [sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul,
      smul_eq_mul]
  have hdotr : ∀ (c : Fˣ) (z : Fin ℓ → F), aI (Sum.inr c) ⬝ᵥ z = z k0 := by
    intro c z
    show Pi.single k0 (1 : F) ⬝ᵥ z = z k0
    rw [single_dotProduct, one_mul]
  have haI : ∀ i, aI i ≠ 0 := by
    intro i
    cases i with
    | inl p =>
      intro h
      have h1 := congrFun h k1
      simp [aI, Pi.single_eq_of_ne hk] at h1
    | inr c => exact hst
  have hcard : Fintype.card ((F × Fin (r - 1)) ⊕ Fˣ) = m := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_units]
    have h1 : Fintype.card F * r = Fintype.card F * (r - 1) + Fintype.card F := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      rw [Nat.mul_add, mul_one]
    omega
  -- seeds with z₀ ≠ 0 are on `r` hyperplanes
  have hA : ∀ z : Fin ℓ → F, z k0 ≠ 0 → r ≤ #(univ.filter fun i => aI i ⬝ᵥ z = bI i) := by
    intro z hz
    have hinj : #(univ : Finset (Option (Fin (r - 1)))) ≤
        #(univ.filter fun i => aI i ⬝ᵥ z = bI i) := by
      refine card_le_card_of_injOn
        (fun o : Option (Fin (r - 1)) => Option.elim o (Sum.inr (Units.mk0 (z k0) hz))
          (fun x => Sum.inl (z k1 / z k0, x)))
        (fun o _ => ?_) (fun o _ o' _ h => ?_)
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        cases o with
        | none => simp only [Option.elim]; rw [hdotr]; rfl
        | some x =>
          simp only [Option.elim]
          rw [hdotl]
          show z k1 - z k1 / z k0 * z k0 = 0
          rw [div_mul_cancel₀ _ hz, sub_self]
      · cases o with
        | none =>
          cases o' with
          | none => rfl
          | some x' => simp [Option.elim] at h
        | some x =>
          cases o' with
          | none => simp [Option.elim] at h
          | some x' =>
            simp only [Option.elim, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
            rw [h]
    rw [card_univ, Fintype.card_option, Fintype.card_fin] at hinj
    omega
  -- so is the origin
  have hB : r ≤ #(univ.filter fun i => aI i ⬝ᵥ (0 : Fin ℓ → F) = bI i) := by
    have hinj : #(univ : Finset (F × Fin (r - 1))) ≤
        #(univ.filter fun i => aI i ⬝ᵥ (0 : Fin ℓ → F) = bI i) := by
      refine card_le_card_of_injOn (fun p => Sum.inl p) (fun p _ => ?_)
        (fun p _ p' _ h => Sum.inl_injective h)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [dotProduct_zero]
      rfl
    rw [card_univ, Fintype.card_prod, Fintype.card_fin] at hinj
    have h1 : 2 * (r - 1) ≤ Fintype.card F * (r - 1) := Nat.mul_le_mul_right _ hq
    omega
  -- count
  have hcnt : #(univ.filter fun z : Fin ℓ → F => ¬ z k0 = 0) + 1 ≤ cnt ℓ r aI bI := by
    have h0 : (0 : Fin ℓ → F) ∉ univ.filter fun z : Fin ℓ → F => ¬ z k0 = 0 := by
      simp
    rw [← card_insert_of_notMem h0]
    refine card_le_card fun z hz => ?_
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_insert.1 hz with rfl | hz
    · exact hB
    · exact hA z (mem_filter.1 hz).2
  have hH : Fintype.card F * #(univ.filter fun z : Fin ℓ → F => z k0 = 0) =
      Fintype.card F ^ ℓ := by
    have h := card_hyperplane ℓ (Pi.single k0 (1 : F)) 0 hst
    have hcongr : (univ.filter fun z : Fin ℓ → F => Pi.single k0 (1 : F) ⬝ᵥ z = 0) =
        univ.filter fun z : Fin ℓ → F => z k0 = 0 := by
      refine filter_congr fun z _ => ?_
      rw [single_dotProduct, one_mul]
    rw [hcongr] at h
    exact h
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin ℓ → F)))
    (fun z => z k0 = 0)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  refine ⟨fun j => aI ((Fintype.equivFinOfCardEq hcard).symm j),
    fun j => bI ((Fintype.equivFinOfCardEq hcard).symm j), fun j => haI _, ?_⟩
  rw [cnt_reindex (Fintype.equivFinOfCardEq hcard).symm ℓ r aI bI]
  have hA1 : Fintype.card F * (#(univ.filter fun z : Fin ℓ → F => ¬ z k0 = 0) + 1) ≤
      Fintype.card F * cnt ℓ r aI bI := Nat.mul_le_mul_left _ hcnt
  have hB1 : Fintype.card F * #(univ.filter fun z : Fin ℓ → F => z k0 = 0) +
      Fintype.card F * #(univ.filter fun z : Fin ℓ → F => ¬ z k0 = 0) =
      Fintype.card F * Fintype.card F ^ ℓ := by
    rw [← Nat.mul_add, hsplit]
  have hD : (Fintype.card F - 1) * Fintype.card F ^ ℓ + Fintype.card F ^ ℓ =
      Fintype.card F * Fintype.card F ^ ℓ := by
    have h1 : Fintype.card F - 1 + 1 = Fintype.card F := by omega
    calc (Fintype.card F - 1) * Fintype.card F ^ ℓ + Fintype.card F ^ ℓ
        = (Fintype.card F - 1 + 1) * Fintype.card F ^ ℓ := by ring
      _ = Fintype.card F * Fintype.card F ^ ℓ := by rw [h1]
  have hA2 : Fintype.card F * #(univ.filter fun z : Fin ℓ → F => ¬ z k0 = 0) + Fintype.card F ≤
      Fintype.card F * cnt ℓ r aI bI := by
    calc Fintype.card F * #(univ.filter fun z : Fin ℓ → F => ¬ z k0 = 0) + Fintype.card F
        = Fintype.card F * (#(univ.filter fun z : Fin ℓ → F => ¬ z k0 = 0) + 1) := by ring
      _ ≤ _ := hA1
  omega

/-- **Characteristic 2.** The `|F| + 1` lines `z₁ = 0` and `z₀ + s z₁ = s²`, `s ∈ F`, of the plane
`(z₀, z₁)` pass through every point either zero or two times (the lines of a conic and its nucleus,
without the line at infinity). So exactly `(|F| + 1) · |F|^(ℓ-1) / 2` seeds lie on two of them. -/
theorem oval_family (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (h2 : (2 : F) = 0) (hm : m = Fintype.card F + 1) :
    ∃ (a : Fin m → Fin ℓ → F) (b : Fin m → F), (∀ i, a i ≠ 0) ∧
      2 * (Fintype.card F * cnt ℓ 2 a b) = (Fintype.card F + 1) * Fintype.card F ^ ℓ := by
  classical
  let k0 : Fin ℓ := ⟨0, by omega⟩
  let k1 : Fin ℓ := ⟨1, by omega⟩
  have hk : k1 ≠ k0 := by
    intro h
    have h1 := congrArg Fin.val h
    simp [k0, k1] at h1
  have hst1 : (Pi.single k1 (1 : F) : Fin ℓ → F) ≠ 0 := by
    intro h
    have h1 := congrFun h k1
    simp at h1
  have hneg : ∀ x : F, x + x = 0 := fun x => by linear_combination x * h2
  have hsqinj : Function.Injective (fun s : F => s * s) := by
    intro s s' h
    have h3 : (s + s') * (s + s') = 0 := by
      linear_combination h + (s * s' + s' * s') * h2
    have h4 : s + s' = 0 := mul_self_eq_zero.1 h3
    linear_combination h4 - hneg s'
  have hsqsurj : Function.Surjective (fun s : F => s * s) :=
    Finite.injective_iff_surjective.1 hsqinj
  let aI : Option F → Fin ℓ → F := fun o =>
    Option.elim o (Pi.single k1 1) (fun s => Pi.single k0 1 + s • Pi.single k1 1)
  let bI : Option F → F := fun o => Option.elim o 0 (fun s => s * s)
  have hdotn : ∀ z : Fin ℓ → F, aI none ⬝ᵥ z = z k1 := by
    intro z
    show Pi.single k1 (1 : F) ⬝ᵥ z = z k1
    rw [single_dotProduct, one_mul]
  have hdots : ∀ (s : F) (z : Fin ℓ → F), aI (some s) ⬝ᵥ z = z k0 + s * z k1 := by
    intro s z
    show (Pi.single k0 1 + s • Pi.single k1 1) ⬝ᵥ z = z k0 + s * z k1
    rw [add_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul,
      smul_eq_mul]
  have haI : ∀ i, aI i ≠ 0 := by
    intro i
    cases i with
    | none => exact hst1
    | some s =>
      intro h
      have h1 := congrFun h k0
      simp [aI, Pi.single_eq_of_ne hk.symm] at h1
  have hinc : ∀ z : Fin ℓ → F, #(univ.filter fun i => aI i ⬝ᵥ z = bI i) = 0 ∨
      #(univ.filter fun i => aI i ⬝ᵥ z = bI i) = 2 := by
    intro z
    have hsplit : #(univ.filter fun i => aI i ⬝ᵥ z = bI i) =
        (if z k1 = 0 then 1 else 0) + #(univ.filter fun s : F => z k0 + s * z k1 = s * s) := by
      rw [card_filter, Fintype.sum_option, card_filter]
      simp only [hdotn, hdots]
      rfl
    rw [hsplit]
    by_cases hy : z k1 = 0
    · right
      obtain ⟨ρ, hρ⟩ := hsqsurj (z k0)
      have hρ' : ρ * ρ = z k0 := hρ
      have hset : (univ.filter fun s : F => z k0 + s * z k1 = s * s) = {ρ} := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_singleton, hy, mul_zero, add_zero]
        constructor
        · intro h
          exact hsqinj (show s * s = ρ * ρ by rw [hρ', ← h])
        · rintro rfl
          exact hρ'.symm
      rw [hset, card_singleton, ite_eq_left hy]
    · rw [ite_eq_right hy, zero_add]
      by_cases hS : (univ.filter fun s : F => z k0 + s * z k1 = s * s) = ∅
      · left
        rw [hS, card_empty]
      · right
        obtain ⟨s1, hs1⟩ := nonempty_iff_ne_empty.2 hS
        have h1 := (mem_filter.1 hs1).2
        have hset : (univ.filter fun s : F => z k0 + s * z k1 = s * s) = {s1, s1 + z k1} := by
          ext s
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · intro h
            have h3 : (s + s1) * (s + s1 + z k1) = 0 := by
              linear_combination (-1 : F) * h + (-1 : F) * h1 +
                (s * s1 + s * z k1 + s1 * z k1 + z k0) * h2
            rcases mul_eq_zero.1 h3 with h4 | h4
            · left
              linear_combination h4 - hneg s1
            · right
              linear_combination h4 - (s1 + z k1) * h2
          · rintro (rfl | rfl)
            · exact h1
            · linear_combination h1 - (s1 * z k1) * h2
        rw [hset, card_pair]
        intro h
        exact hy (by linear_combination (-1 : F) * h)
  have hsum : ∑ z : Fin ℓ → F, #(univ.filter fun i => aI i ⬝ᵥ z = bI i) = 2 * cnt ℓ 2 aI bI := by
    have hterm : ∀ z : Fin ℓ → F, #(univ.filter fun i => aI i ⬝ᵥ z = bI i) =
        if 2 ≤ #(univ.filter fun i => aI i ⬝ᵥ z = bI i) then 2 else 0 := by
      intro z
      rcases hinc z with h | h <;> simp [h]
    rw [Finset.sum_congr rfl fun z _ => hterm z, Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  have hsum2 : Fintype.card F * ∑ z : Fin ℓ → F, #(univ.filter fun i => aI i ⬝ᵥ z = bI i) =
      (Fintype.card F + 1) * Fintype.card F ^ ℓ := by
    have hcomm : ∑ z : Fin ℓ → F, #(univ.filter fun i => aI i ⬝ᵥ z = bI i) =
        ∑ i : Option F, #(univ.filter fun z : Fin ℓ → F => aI i ⬝ᵥ z = bI i) := by
      simp only [card_filter]
      exact Finset.sum_comm
    rw [hcomm, Finset.mul_sum]
    simp only [card_hyperplane ℓ _ _ (haI _), Finset.sum_const, card_univ, Fintype.card_option,
      smul_eq_mul]
  have hcard : Fintype.card (Option F) = m := by rw [Fintype.card_option, hm]
  refine ⟨fun j => aI ((Fintype.equivFinOfCardEq hcard).symm j),
    fun j => bI ((Fintype.equivFinOfCardEq hcard).symm j), fun j => haI _, ?_⟩
  rw [cnt_reindex (Fintype.equivFinOfCardEq hcard).symm ℓ 2 aI bI, ← hsum2, hsum]
  ring

/-! ### The error as a maximum over hyperplane families -/

/-- **Characterization.** The affine-space correlated-agreement error with proximity loss is the
largest fraction of seeds on at least `t + 1 - e` of `t + 1` affine hyperplanes. -/
theorem char_eq [SampleableType F] [Nonempty ι] (C : LinearCode ι F) (δf δi : NNReal)
    (ℓ e t : ℕ) (he : e = ⌊(δf : ℝ) * Fintype.card ι⌋₊) (ht : t = ⌊(δi : ℝ) * Fintype.card ι⌋₊)
    (hℓ : 1 ≤ ℓ) (hd : (ℓ + 2) * e < Code.dist (C : Set (ι → F)))
    (hd2 : 2 * t + 2 ≤ Code.dist (C : Set (ι → F))) :
    caError (AffineSpaceGenerator F ℓ) (C : Set (ι → F)) δf δi =
      ⨆ (a : Fin (t + 1) → Fin ℓ → F) (b : Fin (t + 1) → F) (_ : ∀ i, a i ≠ 0),
        ((#{z : Fin ℓ → F | t + 1 - e ≤ #{i | a i ⬝ᵥ z = b i}} : ℕ) : ENNReal) /
          (Fintype.card F : ENNReal) ^ ℓ := by
  classical
  have hcard : (Fintype.card (Fin ℓ → F) : ENNReal) = (Fintype.card F : ENNReal) ^ ℓ := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  unfold caError
  apply le_antisymm
  · refine iSup_le fun u => ?_
    split_ifs with hj
    · exact bot_le
    · rw [SampleableType.prEvent_uniformSample, hcard]
      have hnj : ¬ Code.jointAgreement (C : Set (ι → F)) δi u :=
        fun h => hj ((Code.jointAgreement_iff_jointProximity _ _ _).1 h)
      obtain ⟨a, b, ha, hab⟩ := upper C δf δi ℓ e t he ht hℓ hd u hnj
      refine le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ha ?_))
      apply ENNReal.div_le_div_right
      refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      have hg : (∑ j, AffineSpaceGenerator F ℓ x j • u j) = comb ℓ u x := gen_eq ℓ u x
      exact hab x (hg ▸ hx)
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => ?_
    obtain ⟨U, hnj, hU⟩ := witness C δf δi ℓ e t he ht hd2 a b ha
    refine le_iSup_of_le U ?_
    rw [ite_eq_right (fun hj => hnj ((Code.jointAgreement_iff_jointProximity _ _ _).2 hj)),
      SampleableType.prEvent_uniformSample, hcard]
    apply ENNReal.div_le_div_right
    refine Nat.cast_le.2 (card_le_card fun x hx => ?_)
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hg : (∑ j, AffineSpaceGenerator F ℓ x j • U j) = comb ℓ U x := gen_eq ℓ U x
    exact hg ▸ hU x hx

/-! ### From counts to probabilities -/

theorem nat_div_le (A B c d : ℕ) (hc : 0 < c) (hd : 0 < d) (h : A * d ≤ B * c) :
    (A : ENNReal) / c ≤ (B : ENNReal) / d := by
  have hc0 : (c : ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
  have hd0 : (d : ENNReal) ≠ 0 := by exact_mod_cast hd.ne'
  have hcT : (c : ENNReal) ≠ ⊤ := by simp
  have hdT : (d : ENNReal) ≠ ⊤ := by simp
  rw [← ENNReal.mul_div_mul_right (A : ENNReal) c hd0 hdT,
    ← ENNReal.mul_div_mul_right (B : ENNReal) d hc0 hcT, mul_comm (d : ENNReal) c]
  apply ENNReal.div_le_div_right
  exact_mod_cast h

theorem nat_div_lt (A B c d : ℕ) (hc : 0 < c) (hd : 0 < d) (h : A * d < B * c) :
    (A : ENNReal) / c < (B : ENNReal) / d := by
  have hc0 : (c : ENNReal) ≠ 0 := by exact_mod_cast hc.ne'
  have hd0 : (d : ENNReal) ≠ 0 := by exact_mod_cast hd.ne'
  have hcT : (c : ENNReal) ≠ ⊤ := by simp
  have hdT : (d : ENNReal) ≠ ⊤ := by simp
  rw [← ENNReal.mul_div_mul_right (A : ENNReal) c hd0 hdT,
    ← ENNReal.mul_div_mul_right (B : ENNReal) d hc0 hcT, mul_comm (d : ENNReal) c]
  exact ENNReal.div_lt_div_right (mul_ne_zero hc0 hd0) (ENNReal.mul_ne_top hcT hdT)
    (by exact_mod_cast h)

/-! ### Main theorem -/

/-- **Affine-space correlated-agreement error with proximity loss, for every code length.**
Setting of #3158 without its hypothesis `n ≤ |F|`: a linear code `C ⊆ F^n` over a finite field with
`q` elements, affine dimension `ℓ ≥ 1`, radii with `e = ⌊δ_fld n⌋₊ < t = ⌊δ_int n⌋₊`,
`(ℓ + 2) e < d`, `2t + 2 ≤ d`, and `ε = caError (AffineSpaceGenerator F ℓ) C δ_fld δ_int`.

1. `ε` is the largest fraction of seeds of `F^ℓ` that lie on at least `t + 1 - e` of `t + 1` affine
   hyperplanes: a value that does not depend on the code or its length.
2. and 3. `min(⌊(t+1)/(t+1-e)⌋, q)/q ≤ ε ≤ (t+1)/((t+1-e) q)`.
4. `ε` is #3158's value `min(⌊(t+1)/(t+1-e)⌋, q)/q` if `ℓ = 1`, or `t + 1 ≤ q`, or `t + 1 - e`
   divides `t + 1`.
5. `ε` is larger than #3158's value if `ℓ ≥ 2` and `t + 2 = q (t + 1 - e)`.
6. In characteristic 2, for `ℓ ≥ 2`, `t = q`, `e = q - 1`: `ε = (q + 1)/(2q)`, above #3158's
   value `1/2`. -/
theorem result {ι : Type} [Fintype ι] {F : Type} [Field F] [Fintype F] [DecidableEq F]
    [SampleableType F] (δf δi : NNReal) (ℓ : ℕ) (C : LinearCode ι F) (e t q : ℕ) (ε : ENNReal)
    (he : e = ⌊(δf : ℝ) * Fintype.card ι⌋₊) (ht : t = ⌊(δi : ℝ) * Fintype.card ι⌋₊)
    (hq : q = Fintype.card F)
    (hε : ε = caError (AffineSpaceGenerator F ℓ) (C : Set (ι → F)) δf δi)
    (hℓ : 1 ≤ ℓ) (hlt : e < t)
    (hd : (ℓ + 2) * e < Code.dist (C : Set (ι → F)))
    (hd2 : 2 * t + 2 ≤ Code.dist (C : Set (ι → F))) :
    (ε = ⨆ (a : Fin (t + 1) → Fin ℓ → F) (b : Fin (t + 1) → F) (_ : ∀ i, a i ≠ 0),
        ((#{z : Fin ℓ → F | t + 1 - e ≤ #{i | a i ⬝ᵥ z = b i}} : ℕ) : ENNReal) /
          (q : ENNReal) ^ ℓ) ∧
    ((min ((t + 1) / (t + 1 - e)) q : ℕ) : ENNReal) / q ≤ ε ∧
    ε ≤ ((t + 1 : ℕ) : ENNReal) / (((t + 1 - e) * q : ℕ) : ENNReal) ∧
    ((ℓ = 1 ∨ t + 1 ≤ q ∨ (t + 1 - e) ∣ (t + 1)) →
      ε = ((min ((t + 1) / (t + 1 - e)) q : ℕ) : ENNReal) / q) ∧
    (2 ≤ ℓ → t + 2 = q * (t + 1 - e) →
      ((min ((t + 1) / (t + 1 - e)) q : ℕ) : ENNReal) / q < ε) ∧
    (2 ≤ ℓ → (2 : F) = 0 → t = q → e + 1 = q →
      ε = ((q + 1 : ℕ) : ENNReal) / ((2 * q : ℕ) : ENNReal)) := by
  have hdn : Code.dist (C : Set (ι → F)) ≤ Fintype.card ι := Code.dist_le_card _
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hqpos : 0 < q := by rw [hq]; exact Fintype.card_pos
  have hPpos : 0 < q ^ ℓ := pow_pos hqpos ℓ
  have hchar := char_eq C δf δi ℓ e t he ht hℓ hd hd2
  rw [← hq, ← hε] at hchar
  obtain ⟨r, hr⟩ : ∃ r, r = t + 1 - e := ⟨_, rfl⟩
  rw [← hr] at hchar ⊢
  have hr2 : 2 ≤ r := by omega
  have hlow : ∀ (a : Fin (t + 1) → Fin ℓ → F) (b : Fin (t + 1) → F), (∀ i, a i ≠ 0) →
      ((cnt ℓ r a b : ℕ) : ENNReal) / ((q ^ ℓ : ℕ) : ENNReal) ≤ ε := by
    intro a b ha
    rw [hchar, Nat.cast_pow]
    exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le ha le_rfl))
  have hup : ∀ X : ENNReal, (∀ (a : Fin (t + 1) → Fin ℓ → F) (b : Fin (t + 1) → F),
      (∀ i, a i ≠ 0) → ((cnt ℓ r a b : ℕ) : ENNReal) / ((q ^ ℓ : ℕ) : ENNReal) ≤ X) → ε ≤ X := by
    intro X hX
    rw [hchar]
    refine iSup_le fun a => iSup_le fun b => iSup_le fun ha => ?_
    have h1 := hX a b ha
    rwa [Nat.cast_pow] at h1
  have h2 : ((min ((t + 1) / r) q : ℕ) : ENNReal) / q ≤ ε := by
    obtain ⟨a, b, ha, hpar⟩ := par_family (F := F) ℓ (t + 1) r hℓ (by omega)
    rw [← hq] at hpar
    refine le_trans (nat_div_le _ _ q (q ^ ℓ) hqpos hPpos ?_) (hlow a b ha)
    rw [mul_comm (cnt ℓ r a b) q]
    exact hpar
  have h3 : ε ≤ ((t + 1 : ℕ) : ENNReal) / ((r * q : ℕ) : ENNReal) := by
    refine hup _ fun a b ha => nat_div_le _ _ (q ^ ℓ) (r * q) hPpos (by positivity) ?_
    have hdc := dc_bound ℓ r a b ha
    rw [Fintype.card_fin, ← hq] at hdc
    calc cnt ℓ r a b * (r * q) = cnt ℓ r a b * r * q := by ring
      _ ≤ (t + 1) * q ^ ℓ := hdc
  refine ⟨hchar, h2, h3, ?_, ?_, ?_⟩
  · intro hcase
    refine le_antisymm (hup _ fun a b ha => nat_div_le _ _ (q ^ ℓ) q hPpos hqpos ?_) h2
    rcases hcase with h1 | hm | hdiv
    · subst h1
      obtain ⟨v, hv⟩ := exists_dir_one a ha
      have hb := trans_bound 1 r (by omega) a b v hv
      rw [Fintype.card_fin, ← hq] at hb
      rw [mul_comm]
      exact hb
    · obtain ⟨v, hv⟩ := exists_dir ℓ hℓ a ha (by rw [Fintype.card_fin, ← hq]; exact hm)
      have hb := trans_bound ℓ r (by omega) a b v hv
      rw [Fintype.card_fin, ← hq] at hb
      rw [mul_comm]
      exact hb
    · obtain ⟨k, hk⟩ := hdiv
      have hdc := dc_bound ℓ r a b ha
      rw [Fintype.card_fin, ← hq] at hdc
      have hdivk : (t + 1) / r = k := Nat.div_eq_of_eq_mul_right (by omega) hk
      have hi : cnt ℓ r a b * q ≤ k * q ^ ℓ := by
        refine Nat.le_of_mul_le_mul_left ?_ (show 0 < r by omega)
        calc r * (cnt ℓ r a b * q) = cnt ℓ r a b * r * q := by ring
          _ ≤ (t + 1) * q ^ ℓ := hdc
          _ = r * (k * q ^ ℓ) := by rw [hk]; ring
      have hii : cnt ℓ r a b * q ≤ q * q ^ ℓ := by
        have h1 : cnt ℓ r a b ≤ q ^ ℓ := by
          have h4 := card_le_univ (univ.filter fun z : Fin ℓ → F =>
            r ≤ #(univ.filter fun i => a i ⬝ᵥ z = b i))
          rw [Fintype.card_fun, Fintype.card_fin, ← hq] at h4
          exact h4
        calc cnt ℓ r a b * q ≤ q ^ ℓ * q := Nat.mul_le_mul_right _ h1
          _ = q * q ^ ℓ := mul_comm _ _
      rw [hdivk]
      rcases le_total k q with hkq | hkq
      · rw [min_eq_left hkq]
        exact hi
      · rw [min_eq_right hkq]
        exact hii
  · intro hℓ2 hm
    obtain ⟨a, b, ha, hpen⟩ := pencil_family (F := F) ℓ (t + 1) r hℓ2 hr2 (by rw [← hq]; omega)
    rw [← hq] at hpen
    have hK : min ((t + 1) / r) q ≤ q - 1 := by
      refine le_trans (min_le_left _ _) ?_
      have h1 : (t + 1) / r < q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
      omega
    calc ((min ((t + 1) / r) q : ℕ) : ENNReal) / q ≤ ((q - 1 : ℕ) : ENNReal) / q :=
          ENNReal.div_le_div_right (Nat.cast_le.2 hK) _
      _ < ((cnt ℓ r a b : ℕ) : ENNReal) / ((q ^ ℓ : ℕ) : ENNReal) :=
          nat_div_lt _ _ q (q ^ ℓ) hqpos hPpos (by rw [mul_comm (cnt ℓ r a b) q]; omega)
      _ ≤ ε := hlow a b ha
  · intro hℓ2 hF2 htq heq
    have hr' : r = 2 := by omega
    rw [hr'] at h3 hlow
    obtain ⟨a, b, ha, hov⟩ := oval_family (F := F) ℓ (t + 1) hℓ2 hF2 (by rw [← hq]; omega)
    rw [← hq] at hov
    refine le_antisymm ?_ ?_
    · rw [htq] at h3
      exact h3
    · refine le_trans (nat_div_le _ _ (2 * q) (q ^ ℓ) (by omega) hPpos ?_) (hlow a b ha)
      refine le_of_eq ?_
      calc (q + 1) * q ^ ℓ = 2 * (q * cnt ℓ 2 a b) := hov.symm
        _ = cnt ℓ 2 a b * (2 * q) := by ring

/-! ### The hypotheses can be met -/

/-- **Satisfiability.** For every finite field and all `ℓ`, `e`, `t` there are a length `n`, a
linear code (the repetition code of length `n = (ℓ + 2) e + 2t + 2`, of distance `n`) and radii
with `e = ⌊δ_fld n⌋₊`, `t = ⌊δ_int n⌋₊`, `(ℓ + 2) e < d` and `2t + 2 ≤ d`. So the hypotheses of
`result` hold for some code at every field size and every pair `e < t`, in particular in the range
`t + 1 > |F|` of parts 5 and 6. Not part of the selected statement. -/
theorem exists_code (F : Type) [Field F] [Fintype F] [DecidableEq F] (ℓ e t : ℕ) :
    ∃ (n : ℕ) (C : LinearCode (Fin n) F) (δf δi : NNReal),
      e = ⌊(δf : ℝ) * Fintype.card (Fin n)⌋₊ ∧ t = ⌊(δi : ℝ) * Fintype.card (Fin n)⌋₊ ∧
      (ℓ + 2) * e < Code.dist (C : Set (Fin n → F)) ∧
      2 * t + 2 ≤ Code.dist (C : Set (Fin n → F)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = (ℓ + 2) * e + 2 * t + 2 := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  let one : Fin n → F := fun _ => 1
  let C : LinearCode (Fin n) F := Submodule.span F {one}
  have hfl : ∀ s : ℕ, s = ⌊(((s : NNReal) / n : NNReal) : ℝ) * Fintype.card (Fin n)⌋₊ := by
    intro s
    rw [Fintype.card_fin]
    have h : (((s : NNReal) / n : NNReal) : ℝ) * (n : ℝ) = (s : ℝ) := by
      push_cast
      field_simp
    rw [h, Nat.floor_natCast]
  have hdist : n ≤ Code.dist (C : Set (Fin n → F)) := by
    unfold Code.dist
    refine le_csInf ⟨n, 0, C.zero_mem, one, Submodule.mem_span_singleton_self one, ?_, ?_⟩ ?_
    · intro h
      have h1 := congrFun h ⟨0, hn0⟩
      simp [one] at h1
    · exact le_of_le_of_eq hammingDist_le_card_fintype (Fintype.card_fin n)
    · rintro d ⟨u, hu, v, hv, huv, hd⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hv
      have hab : a ≠ b := fun h => huv (by rw [h])
      have hfull : hammingDist (a • one) (b • one) = n := by
        unfold hammingDist
        rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
        intro i _
        simpa [one] using hab
      omega
  exact ⟨n, C, (e : NNReal) / n, (t : NNReal) / n, hfl e, hfl t, by omega, by omega⟩

end AffineLossLong
