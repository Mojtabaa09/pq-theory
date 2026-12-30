import EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Map
import EthLib.Cryptography.Proofs.Bls.SimpleSwuModel
import EthLib.Cryptography.Proofs.Bls.CofactorAlgebra
import EthLib.Cryptography.Proofs.Bls.HashToCurveValidity
import Mathlib.Tactic

open EthLib.Cryptography.Bls EthLib.Cryptography.Models
  EthLib.Execution.Evm.Precompiles.Bls12381

namespace MapFp2ToG2Rfc9380Exact

/-- The executed, cleared `G2` point and the cleared RFC 9380 model point
have the same EIP-2537 bytes, for every choice of square root on `Fp2`.

The executed point is `clearCofactor (isoMapG2 (simpleSwu u))`, in Jacobian
coordinates. The model point is the Appendix E.3 isogeny image of the
§6.6.2 model point, with the §8.8.2 constants, read as an affine record.
The two records are valid and have the same group element before clearing,
so their clearings have the same affine coordinates, and `g2ToBytes`
depends only on those coordinates. -/
private lemma g2ToBytes_clearCofactor_eq_model {sqrt : Fp2 → Fp2}
    (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a) (u : Fp2) :
    g2ToBytes (HashToCurve.clearCofactor
        (HashToCurve.isoMapG2 (HashToCurve.simpleSwu u))) =
      g2ToBytes (HashToCurve.clearCofactor
        (HashToCurve.Affine.pointOfModel (Rfc9380Iso.isoMap (Fp2.i : Fp2)
          (Rfc9380Sswu.map sqrt
            (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1))
            (240 * (Fp2.i : Fp2)) (1012 * (1 + (Fp2.i : Fp2)))
            (-(2 + (Fp2.i : Fp2))) u)))) := by
  -- The executed record before clearing is valid.
  have hExecValid : G2.Valid
      (HashToCurve.isoMapG2 (HashToCurve.simpleSwu u)) :=
    HashToCurve.simpleSwu_isoMapG2_valid u
  -- The model record before clearing is valid: the model SSWU point is the
  -- output of the affine SSWU map as written, and the model isogeny image
  -- of that point is the affine isogeny record, which is valid.
  have hModelValid : G2.Valid
      (HashToCurve.Affine.pointOfModel (Rfc9380Iso.isoMap (Fp2.i : Fp2)
        (Rfc9380Sswu.map sqrt
          (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1))
          (240 * (Fp2.i : Fp2)) (1012 * (1 + (Fp2.i : Fp2)))
          (-(2 + (Fp2.i : Fp2))) u))) := by
    have hswu := HashToCurve.Affine.simpleSwu_eq_map_rfc hsqrt u
    have hv := HashToCurve.Affine.simpleSwu_isoMapG2_valid hswu
    rw [HashToCurve.Affine.isoMapG2_eq_spec] at hv
    exact hv
  -- Clearing transports the equality of group elements of the two records.
  have hClearedToPoint :
      G2.toPoint (HashToCurve.clearCofactor
          (HashToCurve.isoMapG2 (HashToCurve.simpleSwu u))) =
        G2.toPoint (HashToCurve.clearCofactor
          (HashToCurve.Affine.pointOfModel (Rfc9380Iso.isoMap (Fp2.i : Fp2)
            (Rfc9380Sswu.map sqrt
              (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0) (Fp.toZMod y.c1))
              (240 * (Fp2.i : Fp2)) (1012 * (1 + (Fp2.i : Fp2)))
              (-(2 + (Fp2.i : Fp2))) u)))) := by
    rw [HashToCurve.toPoint_clearCofactor hExecValid,
      HashToCurve.toPoint_clearCofactor hModelValid,
      HashToCurve.toPoint_isoMapG2_simpleSwu_eq_spec hsqrt u]
  -- Valid records with the same group element have the same affine
  -- coordinates, and the encoding reads only those coordinates.
  have hAffine := (G2.toAffine_congr
    (HashToCurve.clearCofactor_valid hExecValid)
    (HashToCurve.clearCofactor_valid hModelValid) hClearedToPoint).2
  unfold g2ToBytes
  rw [hAffine]

/-- MAP_FP2_TO_G2 succeeds exactly on 128 decodable bytes with at least its
price in gas. Its output is the EIP-2537 encoding of the cofactor clearing
of the Appendix E.3 isogeny image of the RFC 9380 §6.6.2 model point of the
decoded input, with the §8.8.2 constants, for every choice of square root
on `Fp2`. This is the `G2` counterpart of the `MAP_FP_TO_G1`
specification `bls12MapFpToG1_eq_ok_rfc9380_iff`. -/
theorem result :
    ∀ (sqrt : Fp2 → Fp2),
      (∀ a, IsSquare a → sqrt a * sqrt a = a) →
      ∀ (data : ByteArray) (gas : Nat) (out : ByteArray),
        (bls12MapFp2ToG2 data gas = .ok out ↔
          (data.size = 128 ∧ GAS_G2MAP ≤ gas ∧
            ∃ c0 c1 u, unpadFp (data.data.toList.take 64) = .ok c0 ∧
              unpadFp (data.data.toList.drop 64) = .ok c1 ∧
              bytesToFq2 (c0 ++ c1) = .ok u ∧
              out = ⟨(padG2 (g2ToBytes (HashToCurve.clearCofactor
                (HashToCurve.Affine.pointOfModel
                  (Rfc9380Iso.isoMap (Fp2.i : Fp2)
                    (Rfc9380Sswu.map sqrt
                      (fun y => Rfc9380Sswu.sgn0Fp2 (Fp.toZMod y.c0)
                        (Fp.toZMod y.c1))
                      (240 * (Fp2.i : Fp2)) (1012 * (1 + (Fp2.i : Fp2)))
                      (-(2 + (Fp2.i : Fp2))) u)))))).toArray⟩)) := by
  intro sqrt hsqrt data gas out
  rw [bls12MapFp2ToG2_eq_ok_iff]
  constructor
  · rintro ⟨hsize, hgas, c0, c1, u, P, h0, h1, hu, hP, rfl⟩
    -- The executed map never fails, and its output record is the cleared
    -- Jacobian isogeny image of the executed SSWU point.
    obtain rfl : HashToCurve.clearCofactor
        (HashToCurve.isoMapG2 (HashToCurve.simpleSwu u)) = P :=
      Except.ok.inj hP
    exact ⟨hsize, hgas, c0, c1, u, h0, h1, hu, by
      rw [g2ToBytes_clearCofactor_eq_model hsqrt u]⟩
  · rintro ⟨hsize, hgas, c0, c1, u, h0, h1, hu, rfl⟩
    exact ⟨hsize, hgas, c0, c1, u,
      HashToCurve.clearCofactor
        (HashToCurve.isoMapG2 (HashToCurve.simpleSwu u)),
      h0, h1, hu, rfl, by
        rw [g2ToBytes_clearCofactor_eq_model hsqrt u]⟩

end MapFp2ToG2Rfc9380Exact
