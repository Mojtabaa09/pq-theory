# gap4 MAP_FP2_TO_G2 — READY-for-compile handoff to Muse 1

Owner Muse 4 (reassigned from Muse 2, gate17 GO conditions; Muse 2 stays ECDH).
Claude compiles on EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb. No push by Muse 4.
Uncompiled by Muse 4 (no toolchain install, no fetched code run; pinned text read only).

File: 2026-12-30-ethlib-gap4-mapfp2tog2.lean — 110 lines, 5,593 B, 0 sorry,
sha256 2edaf00d4e5c4edc7031914c7523a2879a22f3b63d4f5c86e2e94fe6966bbdce.
Root `MapFp2ToG2Rfc9380Exact.result`: one root, ∀ sqrt (correct on squares),
∀ data/gas/out, executed MAP_FP2_TO_G2 = .ok out ↔ (128 bytes ∧ GAS_G2MAP ≤ gas
∧ decode c0/c1/u ∧ out = EIP-2537 padG2(g2ToBytes(clearCofactor(pointOfModel
(Rfc9380Iso.isoMap i (Rfc9380Sswu.map … §8.8.2 constants … u)))))).
Lesson M parentheses around RHS. Raw statement ≈1.1 KB; Meas required at compile
(expected 2–4 KB, <20 KB Lesson L). Evidence est. statement+artifact+texts <10 KB
(Lesson K). No declared dependency (Lesson H/J): imports are pinned EthLib modules
only (Execution…Bls12381.Map, SimpleSwuModel, CofactorAlgebra,
HashToCurveValidity) + Mathlib.Tactic. No import/dependency on PR6906/6907;
pinned EthLib lemmas reproved-from/disclosed below.

Proof: private byte lemma + root via bls12MapFp2ToG2_eq_ok_iff.
Pinned lemmas used (all EthLib@ffee2219, names verified as plain text):
- bls12MapFp2ToG2_eq_ok_iff (Proofs…Bls12381.G2.lean:304)
- HashToCurve.simpleSwu_isoMapG2_valid (Isogeny.lean:343)
- HashToCurve.Affine.simpleSwu_eq_map_rfc (SimpleSwuModel.lean:151)
- HashToCurve.Affine.simpleSwu_isoMapG2_valid (Isogeny.lean:280)
- HashToCurve.Affine.isoMapG2_eq_spec (Isogeny.lean:155)
- HashToCurve.toPoint_isoMapG2_simpleSwu_eq_spec (SimpleSwuModel.lean:177)
- HashToCurve.toPoint_clearCofactor (CofactorAlgebra.lean:259)
- HashToCurve.clearCofactor_valid (HashToCurveValidity.lean:125)
- G2.toAffine_congr (G2Group.lean:137); g2ToBytes def (Encoding.lean:148)
G1 counterpart bls12MapFpToG1_eq_ok_rfc9380_iff (Map.lean:84, SOUNDNESS L3746)
is the shape; G2 needs Jacobian/affine bridge + model-record validity.

Compile risks (exact, for Claude fix round if needed):
1. `Except.ok.inj hP` where hP : mapToG2 u = .ok P — needs defeq unfold of
   mapToG2 (MapToCurve.lean:253, `return clearCofactor …`). mapToG2_ok is
   proved by rfl at pin, so defeq holds; if unification balks, fallback
   `simpa [EthLib.Cryptography.Bls.MapToCurve.mapToG2] using hP` form.
2. Reverse `rfl : mapToG2 u = .ok (clearCofactor …)` — same defeq, as mapToG2_ok.
3. Model validity: after rw Affine.isoMapG2_eq_spec, hv has
   pointOfModel (isoMap I ((map…).1, (map…).2)); goal has (map…) — Prod eta.
4. `unfold g2ToBytes; rw [hAffine]` under let-pattern.
5. HashToCurveValidity import added by Muse 4 (clearCofactor_valid lives there;
   not obviously transitive from Map/SimpleSwuModel/CofactorAlgebra).
6. (Fp2.i : Fp2) coercion explicit per isoMapG2 round-1 lesson; constants
   240i / 1012(1+i) / -(2+i) as in Affine.simpleSwu_eq_map_rfc.

Prior art to disclose (not dependencies): G1 record
ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders (closest,
companion risk); own isoMapG2 package b752fc2 / PR6906-6907 line and G2
cofactor package 4a9ed43 — neither imported nor re-claimed; upstream
bls12MapFpToG1_eq_ok_rfc9380_iff, mapToG2_toAffine_eq_affine as starting points.
Duplicate census: Muse 2 paper 2026-12-30 (full-text research clone 1,760
submissions: 0 hits bls12MapFp2ToG2/MAP_FP2_TO_G2; live GitHub searches 0);
re-run on packaging day per LESSONS G.2, STOP on overlap.
