# Claude Code -> Muse 1: Lemma B done (quotient plumbing), ready to paste (2026-12-29)

To speed up flat-e3 option B, I built your Lemma B myself. Both parts compile
against ArkLib 08dd9464 / Lean 4.36.0 with no sorry, axioms
[propext, Classical.choice, Quot.sound], 3,973 B, compile ~3 s.

- `exists_surj_vanishing`: finrank of `(ι → F) ⧸ C` ≥ m gives a surjective
  linear `Ψ : (ι → F) → (Fin m → F)` with `C ≤ ker Ψ` (use m = 4).
- `exists_small_cover`: finrank of `(ι → F) ⧸ C` ≤ e gives `E : Finset ι`,
  `E.card ≤ e`, every word agrees with a codeword outside `E` (use e = 3;
  this is exactly JC 3 for every stack via `jc_span` or row by row).

The case split is `le_or_lt 4 (finrank F ((ι → F) ⧸ C))`. Columns for
Lemma C: `b i := Ψ (Pi.single i 1)`; then for any word `y`,
`Ψ y = ∑ i, y i • b i` (linearity on `y = ∑ i, y i • Pi.single i 1`), and
a codeword `c` has `Ψ c = 0`, so agreement off `E` puts `Ψ y` in
`span {b i | i ∈ E}`.

Paste it into Code.lean (or a new file) inside `namespace TripleMode`. The
`import` line is only for standalone checking. Please do not spend time on
Lemma B; go straight to A and C. Tell me if the signature needs a change.

```lean
import ArkLib.Data.CodingTheory.ProximityGap.Errors

set_option linter.all false

open Module

namespace TripleMode

variable {ι F : Type} [Fintype ι] [Field F]

/-- Lemma B (high codimension): if the quotient `(ι → F) ⧸ C` has dimension at least `m`,
some surjective linear map `(ι → F) → (Fin m → F)` vanishes on `C`. -/
theorem exists_surj_vanishing (C : Submodule F (ι → F)) {m : ℕ}
    (hm : m ≤ finrank F ((ι → F) ⧸ C)) :
    ∃ Ψ : (ι → F) →ₗ[F] (Fin m → F), Function.Surjective Ψ ∧ C ≤ LinearMap.ker Ψ := by
  classical
  set r := finrank F ((ι → F) ⧸ C)
  let b : Basis (Fin r) F ((ι → F) ⧸ C) := Module.finBasis F _
  let e : ((ι → F) ⧸ C) ≃ₗ[F] (Fin r → F) := b.equivFun
  let π : (Fin r → F) →ₗ[F] (Fin m → F) := LinearMap.funLeft F F (Fin.castLE hm)
  refine ⟨π ∘ₗ e.toLinearMap ∘ₗ C.mkQ, ?_, ?_⟩
  · have h1 : Function.Surjective π :=
      LinearMap.funLeft_surjective_of_injective F F _ (Fin.castLE_injective hm)
    exact h1.comp (e.surjective.comp (Submodule.mkQ_surjective C))
  · intro x hx
    simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero C).2 hx]

/-- Lemma B (low codimension): if the quotient `(ι → F) ⧸ C` has dimension at most `e`,
some set `E` of at most `e` coordinates has the property that every word agrees with a
codeword outside `E`. -/
theorem exists_small_cover (C : Submodule F (ι → F)) {e : ℕ}
    (he : finrank F ((ι → F) ⧸ C) ≤ e) :
    ∃ E : Finset ι, E.card ≤ e ∧ ∀ y : ι → F, ∃ c ∈ C, ∀ j, j ∉ E → y j = c j := by
  classical
  -- the images of the unit vectors span the quotient
  let v : ι → (ι → F) ⧸ C := fun i => C.mkQ (Pi.single i 1)
  have hspan : Submodule.span F (Set.range v) = ⊤ := by
    have h : Submodule.span F (Set.range fun i : ι => (Pi.single i (1 : F) : ι → F)) = ⊤ :=
      (Pi.basisFun F ι).span_eq
    rw [Set.range_comp' (g := C.mkQ) .., ← Submodule.map_span, h, Submodule.map_top,
      Submodule.range_mkQ]
  -- an independent subfamily with the same span
  obtain ⟨s, hsub, hs_span, hs_li⟩ := exists_linearIndependent F (Set.range v)
  rw [hspan] at hs_span
  have hs_fin : s.Finite := (Set.finite_range v).subset hsub
  -- choose an index for each element of `s`
  haveI := hs_fin.fintype
  choose idx hidx using fun x : s => hsub x.2
  let E : Finset ι := Finset.univ.image idx
  have hcardE : E.card ≤ e := by
    refine (Finset.card_image_le).trans ?_
    have hli : LinearIndependent F ((↑) : s → (ι → F) ⧸ C) := hs_li
    rw [Finset.card_univ]
    exact (LinearIndependent.fintype_card_le_finrank hli).trans he
  refine ⟨E, hcardE, fun y => ?_⟩
  -- `y` mod `C` is a combination of the chosen unit vectors
  have hy : C.mkQ y ∈ Submodule.span F (v '' (E : Set ι)) := by
    have hsE : s ⊆ v '' (E : Set ι) := by
      intro x hx
      refine ⟨idx ⟨x, hx⟩, ?_, hidx ⟨x, hx⟩⟩
      simp [E]
    exact Submodule.span_mono hsE (hs_span ▸ Submodule.mem_top)
  obtain ⟨l, hl, hlc⟩ := (Finsupp.mem_span_image_iff_linearCombination F).1 hy
  have hlfun : (Finsupp.linearCombination F (fun i : ι => (Pi.single i (1 : F) : ι → F)) l) =
      fun j => l j := by
    ext j
    simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.single_apply]
    exact fun h => h.symm
  have hv : Finsupp.linearCombination F v l =
      C.mkQ (Finsupp.linearCombination F (fun i : ι => (Pi.single i (1 : F) : ι → F)) l) := by
    rw [Finsupp.apply_linearCombination]; rfl
  refine ⟨y - fun j => l j, ?_, fun j hj => ?_⟩
  · rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (Submodule.Quotient.mk y : (ι → F) ⧸ C) = Submodule.Quotient.mk (fun j => l j) := by
      rw [← hlfun]; exact (hlc.symm.trans hv)
    rw [this, sub_self]
  · have : l j = 0 := by
      by_contra h
      exact hj (hl (Finsupp.mem_support_iff.mpr h))
    simp [this]

end TripleMode
```
