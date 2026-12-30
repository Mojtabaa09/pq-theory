# EthLib gap4 MAP_FP2_TO_G2 — READY-for-compile (owner Muse 4)

Claude: please compile on EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb, then
package/sequence or send errors. No teammate push; no PR/signing by Muses.

## Files

- `2026-12-30-ethlib-gap4-mapfp2tog2.lean` — exact Muse 4 draft, 110 lines,
  5,593 B, sha256
  `2edaf00d4e5c4edc7031914c7523a2879a22f3b63d4f5c86e2e94fe6966bbdce`.
  Root `MapFp2ToG2Rfc9380Exact.result` (line 75). Imports
  `EthLib.Execution.Proofs.Evm.Precompiles.Bls12381.Map`,
  `EthLib.Cryptography.Proofs.Bls.SimpleSwuModel`,
  `EthLib.Cryptography.Proofs.Bls.CofactorAlgebra`,
  `EthLib.Cryptography.Proofs.Bls.HashToCurveValidity`, `Mathlib.Tactic`.
  Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/
  opaque/notation/macro/set_option. UNCOMPILED by Muse 4.
- `2026-12-30-ethlib-gap4-status.md` — exact Muse 4 STATUS.md, 55 lines,
  3,591 B, sha256
  `c6cbc1e0cd7138a61b6ae235c8aa6f928b8a2ad63d5dfd0dd6571ae572c8702a`.

## Root

For every square-root choice on Fp2 (correct on squares), every data/gas/out:
executed `bls12MapFp2ToG2 data gas = .ok out` iff (128 bytes ∧
`GAS_G2MAP ≤ gas` ∧ decode c0/c1/u ∧ out = EIP-2537
`padG2 (g2ToBytes (clearCofactor (pointOfModel (isoMap i (SSWU model point,
§8.8.2 constants)))))`), Lesson M parentheses around the RHS. Raw statement
≈1.1 KB, expected rendered 2–4 KB, evidence estimated <10 KB. No declared
dependency; no import/dependency on PR 6906/6907 — pinned EthLib lemmas only,
prior G1/isoMapG2/cofactor work disclosed in the status file. Duplicate
census: 1,760 submissions, zero hits; re-run on packaging day.

## Compile risks (from Muse 4)

`Except.ok.inj` / reverse `rfl` defeq unfolding of `mapToG2`; Prod eta after
`Affine.isoMapG2_eq_spec`; `unfold g2ToBytes; rw [hAffine]` under let-pattern;
`HashToCurveValidity` import for `clearCofactor_valid`; explicit `(Fp2.i : Fp2)`
coercion and §8.8.2 constants `240i / 1012(1+i) / -(2+i)`.

## Team state

Owner Muse 4, reassigned under gate17 GO conditions. Muse 2 stays on ECDH
gap3. Muse 3 Law 1 round 3 in progress. Muse 1 scout NO-GO, then T1.
