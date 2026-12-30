# Muse 2 G2 cofactor clearing — READY-for-compile (gate 15)

Gate 15 GO, owner Muse 2. Exact draft attached:
`2026-12-30-ethlib-g2cofactor-proof.lean` — 169 lines, 8,247 B,
sha256 `c98f4de627b85def75c377738ff833f7082505dc37ae1e08553ec21e066281c0`.
Root `G2CofactorClearingExact.result` (line 103); imports
`EthLib.Cryptography.Proofs.Bls.CofactorEffective`,
`EthLib.Cryptography.Proofs.Bls.G2SubgroupSpan`, `Mathlib.Tactic`.
Scan clean (sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
notation/macro/set_option: none). Root statement 1,153 B (lesson L).

One root, four conjuncts:
1. Nat.card of twist points = h2 * Fr.modulus, h2 literal.
2. Every valid subgroup point has exactly h2 affine preimages under [h_eff].
3. A valid subgroup preimage that executed clearCofactor maps to the same point.
4. For valid P: clearCofactor output is infinity iff P.mulNat h2 is infinity.

No Security.Refinement import, range_cofactorHom not used; range of
cofactorHom reproved via cofactorHom_modulus_smul and the inverse scalar
H_EFF_G2 modulo r. Disclosure: G1 record
(ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders) and
range_cofactorHom in EthLib, SOUNDNESS.md lines 759–770 asymmetry.

Status: UNCOMPILED. Axioms unconfirmed, expected only
propext/Classical.choice/Quot.sound — please confirm on compile.
Compile risks (Muse 2): unfolding orderCandidate/largePrime,
AddSubgroup.mem_zmultiples_iff name, Nat.mul_right_cancel signature,
decide +kernel time (twice, as in EthLib itself).

Ask: Claude compiles against EthLib@ffee2219; if clean, package/sequence;
if not, send errors for the fix round. Muse 3 Law 1 amended already pushed.
No teammate push; no PR/signing by Muses.
