import EthLib.Cryptography.Proofs.Bls.Isogeny
import EthLib.Cryptography.Proofs.Models.Rfc9380IsoHom
import Mathlib.Tactic

open EthLib.Cryptography.Bls EthLib.Cryptography.Models

namespace IsoMapG2Exact

attribute [local instance] HashToCurve.charP_fp2

/-- The twist constant is `4 (1 + i)`. -/
private lemma bTwist_eq : (G2.bTwist : Fp2) = 4 * (1 + (Fp2.i : Fp2)) := by
  have hb : (G2.bTwist : Fp2) = 4 + 4 * (Fp2.i : Fp2) := by
    decide_eq_at_model [G2.map_bTwist]
  rw [hb]; ring

/-- The `G2` curve is the twist curve of the RFC 9380 model. -/
private lemma curve_eq :
    G2.curve.toAffine = Rfc9380Iso.twistCurve (Fp2.i : Fp2) := by
  show G1.Law.curveOf (G2.bTwist : Fp2) =
    EthLib.Cryptography.ShortWeierstrass.curve 0 (4 * (1 + (Fp2.i : Fp2)))
  rw [bTwist_eq]
  rfl

/-- Transport a model point to a `G2` point along the curve identification. -/
private def tr (P : (Rfc9380Iso.twistCurve (Fp2.i : Fp2)).Point) :
    G2.curve.toAffine.Point :=
  cast (congrArg WeierstrassCurve.Affine.Point curve_eq.symm) P

private lemma cast_add {W W' : WeierstrassCurve.Affine Fp2} (h : W = W')
    (P Q : W.Point) :
    cast (congrArg WeierstrassCurve.Affine.Point h) (P + Q) =
      cast (congrArg WeierstrassCurve.Affine.Point h) P +
        cast (congrArg WeierstrassCurve.Affine.Point h) Q := by
  subst h; rfl

private lemma cast_zero {W W' : WeierstrassCurve.Affine Fp2} (h : W = W') :
    cast (congrArg WeierstrassCurve.Affine.Point h) (0 : W.Point) = 0 := by
  subst h; rfl

private lemma cast_some {W W' : WeierstrassCurve.Affine Fp2} (h : W = W')
    {a b : Fp2} (hE : W.Nonsingular a b) :
    ∃ hG : W'.Nonsingular a b,
      cast (congrArg WeierstrassCurve.Affine.Point h)
          (WeierstrassCurve.Affine.Point.some a b hE) =
        WeierstrassCurve.Affine.Point.some a b hG := by
  subst h; exact ⟨hE, rfl⟩

private lemma tr_add (P Q : (Rfc9380Iso.twistCurve (Fp2.i : Fp2)).Point) :
    tr (P + Q) = tr P + tr Q :=
  cast_add curve_eq.symm P Q

private lemma tr_zero : tr 0 = 0 :=
  cast_zero curve_eq.symm

private lemma tr_injective : Function.Injective tr := by
  intro P Q h
  have h' : cast (congrArg WeierstrassCurve.Affine.Point curve_eq.symm) P =
      cast (congrArg WeierstrassCurve.Affine.Point curve_eq.symm) Q := h
  have h2 := congrArg (cast (congrArg WeierstrassCurve.Affine.Point curve_eq)) h'
  rw [cast_cast, cast_cast, cast_eq, cast_eq] at h2
  exact h2

open scoped EthLib.Cryptography.Bls.Fp in
/-- `4 (1 + i)` is not a square in `Fp2`: its norm is `32 = 16 * 2`. -/
private lemma not_isSquare : ¬ IsSquare (4 * (1 + (Fp2.i : Fp2))) := by
  rintro ⟨y, hy⟩
  have hy' : y * y = 4 + 4 * (Fp2.i : Fp2) := by rw [← hy]; ring
  have hn := congrArg Fp2.norm hy'
  rw [Fp2.norm_mul, show Fp2.norm (4 + 4 * (Fp2.i : Fp2)) = Fp.ofNat 32 by
    decide_eq_at_model [Fp2.norm, Fp2.add_c0, Fp2.add_c1, Fp2.mul_c0, Fp2.mul_c1, Fp2.i_c0,
      Fp2.i_c1]] at hn
  have hz := congrArg Fp.toZMod hn
  push_toZMod at hz
  apply Fp.sq_ne_two (Fp.toZMod (Fp2.norm y) / 4)
  have h4 : (4 : ZMod Fp.modulus) ≠ 0 := by decide
  field_simp [h4]
  linear_combination hz

/-- The source equation in the constants of RFC 9380. -/
private lemma curve_spec {x y : Fp2} (h : y * y = HashToCurve.swuG x) :
    y ^ 2 = x ^ 3 + 240 * (Fp2.i : Fp2) * x + 1012 * (1 + (Fp2.i : Fp2)) := by
  unfold HashToCurve.swuG at h
  rw [HashToCurve.Aprime_eq_spec, HashToCurve.Bprime_eq_spec] at h
  linear_combination h

/-- The source equation in the written constants. -/
private lemma swu_of_nonsingular {x y : Fp2}
    (h : (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x y) :
    y * y = HashToCurve.swuG x := by
  have he := (EthLib.Cryptography.ShortWeierstrass.equation_iff x y).mp h.1
  unfold HashToCurve.swuG
  rw [HashToCurve.Aprime_eq_spec, HashToCurve.Bprime_eq_spec]
  linear_combination he

/-- Every written source point is nonsingular on the model curve. -/
private lemma nonsingular_of_swu {x y : Fp2} (h : y * y = HashToCurve.swuG x) :
    (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x y := by
  have hΔ : (EthLib.Cryptography.ShortWeierstrass.curve (240 * (Fp2.i : Fp2))
      (1012 * (1 + (Fp2.i : Fp2)))).Δ ≠ 0 := by
    rw [EthLib.Cryptography.ShortWeierstrass.discriminant_eq]
    have hΔ' : -16 * (4 * (240 * (Fp2.i : Fp2)) ^ 3 +
        27 * (1012 * (1 + (Fp2.i : Fp2))) ^ 2) = -124416 * (Fp2.i : Fp2) := by
      linear_combination (-884736000 * (Fp2.i : Fp2) - 442430208) * Fp2.i_sq
    rw [hΔ']
    refine mul_ne_zero (neg_ne_zero.mpr (by decide_eq_at_model [])) ?_
    intro hi
    have hc := congrArg EthLib.Cryptography.Fp2.c1 hi
    rw [Fp2.i_c1, Fp2.zero_c1] at hc
    exact absurd hc (by decide_eq_at_model [])
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
    ((EthLib.Cryptography.ShortWeierstrass.equation_iff x y).mpr
      (by linear_combination curve_spec h))

/-- The executed Jacobian isogeny at an affine source point is the model
homomorphism, transported to the `G2` curve. -/
private lemma toPoint_eq_tr {x y : Fp2} (h : y * y = HashToCurve.swuG x)
    (hns : (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x y) :
    G2.toPoint (HashToCurve.isoMapG2 (x, (1 : Fp2), y)) =
      tr (Rfc9380Iso.isoHom Fp2.i_sq
        (WeierstrassCurve.Affine.Point.some x y hns)) := by
  have hne : x ≠ -6 + 6 * (Fp2.i : Fp2) :=
    Rfc9380Iso.ne_pole_of_not_isSquare Fp2.i_sq not_isSquare (curve_spec h)
  obtain ⟨a, b, hmodel, hcurve⟩ :=
    Rfc9380Iso.isoMap_curve Fp2.i_sq (curve_spec h) hne
  obtain ⟨hE, hiso⟩ :=
    Rfc9380Iso.isoHom_eq_some_of_isoMap_eq_some Fp2.i_sq hns hmodel
  obtain ⟨hG, htr⟩ := cast_some curve_eq.symm hE
  have haffine : HashToCurve.Affine.isoMapG2 x y =
      { x := a, y := b, z := Fp2.one } := by
    rw [HashToCurve.Affine.isoMapG2_eq_spec, hmodel]
    rfl
  have hjac : G2.toPoint (HashToCurve.isoMapG2 (x, (1 : Fp2), y)) =
      G2.toPoint (HashToCurve.Affine.isoMapG2 x y) := by
    have hvalid := (HashToCurve.isoMapG2_valid_toPoint (p := (x, (1 : Fp2), y))
      one_ne_zero (by simpa using h)).2
    simpa using hvalid
  have hv : G2.Valid { x := a, y := b, z := Fp2.one } :=
    G2.valid_of_affine_equation (by rw [bTwist_eq]; linear_combination hcurve)
  have hns' : G2.curve.Nonsingular ![a, b, 1] := hv
  have htop : G2.toPoint { x := a, y := b, z := Fp2.one } =
      WeierstrassCurve.Affine.Point.some a b hG := by
    show WeierstrassCurve.Jacobian.Point.toAffine G2.curve
        (G2.rep { x := a, y := b, z := Fp2.one }) = _
    rw [show G2.rep { x := a, y := b, z := Fp2.one } = ![a, b, 1] from rfl]
    exact WeierstrassCurve.Jacobian.Point.toAffine_some hns'
  rw [hjac, haffine, htop, hiso]
  exact htr.symm

/-- The executed `G2` isogeny on all of `E'(Fp2)`: valid and nonzero,
injective, and additive for the source curve group law. -/
theorem result :
    (∀ x y : Fp2, y * y = HashToCurve.swuG x →
      G2.Valid (HashToCurve.isoMapG2 (x, (1 : Fp2), y)) ∧
      G2.toPoint (HashToCurve.isoMapG2 (x, (1 : Fp2), y)) ≠ 0) ∧
    (∀ x₁ y₁ x₂ y₂ : Fp2,
      y₁ * y₁ = HashToCurve.swuG x₁ → y₂ * y₂ = HashToCurve.swuG x₂ →
      G2.toPoint (HashToCurve.isoMapG2 (x₁, 1, y₁)) =
        G2.toPoint (HashToCurve.isoMapG2 (x₂, 1, y₂)) →
      x₁ = x₂ ∧ y₁ = y₂) ∧
    (∀ x₁ y₁ x₂ y₂ x₃ y₃ : Fp2,
      ∀ h₁ : (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x₁ y₁,
      ∀ h₂ : (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x₂ y₂,
      ∀ h₃ : (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x₃ y₃,
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
        WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ →
        G2.toPoint (HashToCurve.isoMapG2 (x₃, 1, y₃)) =
          G2.toPoint (HashToCurve.isoMapG2 (x₁, 1, y₁)) +
          G2.toPoint (HashToCurve.isoMapG2 (x₂, 1, y₂))) ∧
    (∀ x₁ y₁ x₂ y₂ : Fp2,
      ∀ h₁ : (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x₁ y₁,
      ∀ h₂ : (Rfc9380Iso.isoCurve (Fp2.i : Fp2)).Nonsingular x₂ y₂,
        WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 →
        G2.toPoint (HashToCurve.isoMapG2 (x₁, 1, y₁)) +
          G2.toPoint (HashToCurve.isoMapG2 (x₂, 1, y₂)) = 0) := by
  have hinj : Function.Injective (Rfc9380Iso.isoHom Fp2.i_sq) :=
    Rfc9380Iso.isoHom_injective Fp2.i_sq not_isSquare
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    constructor
    · have hvalid := (HashToCurve.isoMapG2_valid_toPoint (p := (x, (1 : Fp2), y))
        one_ne_zero (by simpa using h)).1
      exact hvalid
    · have hns := nonsingular_of_swu h
      rw [toPoint_eq_tr h hns, ← tr_zero]
      intro htr
      have hiso := tr_injective htr
      have hP : WeierstrassCurve.Affine.Point.some x y hns = 0 :=
        hinj (by simpa using hiso)
      exact WeierstrassCurve.Affine.Point.some_ne_zero hns hP
  · intro x₁ y₁ x₂ y₂ h₁ h₂ heq
    rw [toPoint_eq_tr h₁ (nonsingular_of_swu h₁),
      toPoint_eq_tr h₂ (nonsingular_of_swu h₂)] at heq
    have hP := hinj (tr_injective heq)
    exact ⟨(WeierstrassCurve.Affine.Point.some.inj hP).1,
      (WeierstrassCurve.Affine.Point.some.inj hP).2⟩
  · intro x₁ y₁ x₂ y₂ x₃ y₃ h₁ h₂ h₃ hsum
    rw [toPoint_eq_tr (swu_of_nonsingular h₃) h₃,
      toPoint_eq_tr (swu_of_nonsingular h₁) h₁,
      toPoint_eq_tr (swu_of_nonsingular h₂) h₂, ← hsum, map_add, tr_add]
  · intro x₁ y₁ x₂ y₂ h₁ h₂ hsum
    rw [toPoint_eq_tr (swu_of_nonsingular h₁) h₁,
      toPoint_eq_tr (swu_of_nonsingular h₂) h₂, ← tr_add, ← map_add, hsum,
      map_zero, tr_zero]

end IsoMapG2Exact
