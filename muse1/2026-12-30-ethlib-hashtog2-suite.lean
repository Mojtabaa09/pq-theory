import EthLib.Cryptography.Proofs.Bls.ExpandMessage
import EthLib.Cryptography.Proofs.Bls.SimpleSwuModel
import EthLib.Cryptography.Proofs.Bls.CofactorAlgebra
import EthLib.Cryptography.Proofs.Bls.HashToCurveValidity
import EthLib.Cryptography.Proofs.Bls.G2Group
import Mathlib.Tactic

open EthLib.Cryptography.Bls EthLib.Cryptography.Models

namespace HashToG2SuiteExact

/-- The executed hash to `G2` is the RFC 9380 §8.8.2 suite
`BLS12381G2_XMD:SHA-256_SSWU_RO_`, end to end, for every choice of square
root on `Fp2`.

For a nonempty tag and the size bounds of the expansion model, the two
field elements are exactly the executed `hashToFieldFp2 msg dst 2` outputs
`us[0]` and `us[1]`, in that order; their coordinates in `ZMod p` are the
§5.2 model `Spec.hashToField` of the same message and tag (so the §5.3.1
expansion and the DST handling, including the §5.3.3 shortened tag, join
at the same `msg`/`dst`). The output point is valid, and its group element
is the cofactor clearing homomorphism applied to the sum — taken before
clearing — of the two Appendix E.3 isogeny images of the §6.6.2 model
points of `us[0]` and `us[1]`, with the §8.8.2 constants
`A' = 240 * I`, `B' = 1012 * (1 + I)`, `Z = -(2 + I)` and the §4.1 `sgn0`
for `m = 2`. -/
theorem result :
    ∀ (sqrt : Fp2 → Fp2),
      (∀ a, IsSquare a → sqrt a * sqrt a = a) →
      ∀ (msg dst : ByteArray), dst.size ≠ 0 →
        msg.size + 323 < 2 ^ 61 → dst.size + 17 < 2 ^ 61 →
        ∃ P (us : Vector Fp2 2),
          (HashToCurve.hashToG2 msg dst = .ok P ∧
            HashToCurve.hashToFieldFp2 msg dst 2 = .ok us ∧
            HashToCurve.Spec.hashToField msg.data.toList dst.data.toList 2 =
              some [(Fp.toZMod us[0].c0, Fp.toZMod us[0].c1),
                (Fp.toZMod us[1].c0, Fp.toZMod us[1].c1)] ∧
            G2.Valid P ∧
            G2.toPoint P = HashToCurve.cofactorHom
              (G2.toPoint (HashToCurve.Affine.pointOfModel
                  (Rfc9380Iso.isoMap Fp2.i
                    (Rfc9380Sswu.map sqrt
                      (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0)
                        (Fp.toZMod y.c1))
                      (240 * Fp2.i) (1012 * (1 + Fp2.i))
                      (-(2 + Fp2.i)) us[0])))
                + G2.toPoint (HashToCurve.Affine.pointOfModel
                  (Rfc9380Iso.isoMap Fp2.i
                    (Rfc9380Sswu.map sqrt
                      (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0)
                        (Fp.toZMod y.c1))
                      (240 * Fp2.i) (1012 * (1 + Fp2.i))
                      (-(2 + Fp2.i)) us[1]))))) := by
  intro sqrt hsqrt msg dst hdst hmsg hdstBound
  -- The executed hash to the field succeeds on a nonempty tag, giving the
  -- two elements `us[0]` and `us[1]` in order.
  obtain ⟨us, hus⟩ := HashToCurve.hashToFieldFp2_two_ok msg dst hdst
  -- Those elements are the §5.2 model outputs for the same `msg`/`dst`:
  -- the pinned specification theorem, read at `count = 2`.
  have hspec := HashToCurve.hashToFieldFp2_eq_spec msg dst 2 hmsg hdstBound
  rw [hus] at hspec
  simp only [Except.toOption, Option.map_some] at hspec
  have hcoord : us.toList.map (fun u => (Fp.toZMod u.c0, Fp.toZMod u.c1)) =
      [(Fp.toZMod us[0].c0, Fp.toZMod us[0].c1),
        (Fp.toZMod us[1].c0, Fp.toZMod us[1].c1)] := by
    apply List.ext_getElem
    · simp
    · intro i hi _hj
      simp only [List.length_map, Vector.length_toList] at hi
      interval_cases i <;> simp
  rw [hcoord] at hspec
  -- Each executed isogeny image is valid, so their sum is valid and its
  -- group element is the sum of the two group elements.
  have v0 : G2.Valid (HashToCurve.isoMapG2 (HashToCurve.simpleSwu us[0])) :=
    HashToCurve.simpleSwu_isoMapG2_valid us[0]
  have v1 : G2.Valid (HashToCurve.isoMapG2 (HashToCurve.simpleSwu us[1])) :=
    HashToCurve.simpleSwu_isoMapG2_valid us[1]
  refine ⟨HashToCurve.clearCofactor
      (G2.add (HashToCurve.isoMapG2 (HashToCurve.simpleSwu us[0]))
        (HashToCurve.isoMapG2 (HashToCurve.simpleSwu us[1]))),
    us, ?_, hus, hspec.symm,
    HashToCurve.clearCofactor_valid (G2.valid_add v0 v1), ?_⟩
  · -- The executed hash is the clearing of that sum, by its definition at
    -- the executed field elements (the upstream `hashToG2_total` pattern).
    rw [HashToCurve.hashToG2, hus, EthLib.Base.ok_bind]
  · -- Clearing is `cofactorHom` of the sum, and each summand is the model
    -- point, by the one-point bridge at `us[0]` and at `us[1]`. Every
    -- rewrite is on the free variables `us[0]`/`us[1]` first (Lesson N);
    -- nothing is unfolded on a concrete term.
    rw [HashToCurve.toPoint_clearCofactor (G2.valid_add v0 v1),
      G2.toPoint_add v0 v1,
      HashToCurve.toPoint_isoMapG2_simpleSwu_eq_spec hsqrt us[0],
      HashToCurve.toPoint_isoMapG2_simpleSwu_eq_spec hsqrt us[1]]

end HashToG2SuiteExact
