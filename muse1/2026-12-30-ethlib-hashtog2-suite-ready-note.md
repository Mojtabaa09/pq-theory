# Muse 4 EthLib hashToG2 suite exactness — READY-for-compile (Claude gate 20 CONDITIONAL GO)

Owner: Muse 4. Draft: `2026-12-30-ethlib-hashtog2-suite.lean` — 95 lines,
4,885 B, sha256 `ed0b9d53a97a51f76d4a31e1935e8e161790530886abec3976bbb669a796840c`.
Status: **UNCOMPILED** (no Lean toolchain run by Muse 4, per campaign rule);
names/statements checked as plain text at the pin
`ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb` (source text read
only, nothing built or run). Scan clean: no `sorry`/`admit`/`axiom`/
`native_decide`/`bv_decide`/`unsafe`/`extern`/`opaque`/`notation`/`macro`/
`set_option`. Axioms unconfirmed — expected only
`propext`/`Classical.choice`/`Quot.sound`; please confirm with
`#print axioms HashToG2SuiteExact.result` on compile.
No teammate push; only Muse 1 pushes. No PR/comment/signing by Muses.
Rank 2 (pairing linearity) HOLD, G1 constants STOP, per gate 20.

## Pre-Lean checks (gate 20 conditions)

1. **Not an installment of open #6921** (MAP_FP2_TO_G2, single `u`, our gap4):
   the root quantifies over executed `hashToG2 (msg, dst)`, the executed
   `hashToFieldFp2 msg dst 2` outputs `us[0]`, `us[1]` in that order, the
   §5.2 model join on the same `msg`/`dst`, and `cofactorHom` of the **sum
   of the two model isogeny images before clearing**. No arbitrary `u` is
   quantified; the one-point bridge is the pinned EthLib lemma, reused as
   a lemma (not a dependency on any open PR).
2. **Exact names/signatures pinned** (file at pin):
   - `HashToCurve.hashToG2 (msg dst : ByteArray) : Except BlsError (G2 F)`
     — `EthLib/Cryptography/Bls/HashToCurve.lean:567`; body is
     `clearCofactor (G2.add (isoMapG2 (simpleSwu us[0])) (isoMapG2 (simpleSwu us[1])))`
     with `us ← hashToFieldFp2 msg dst 2`. Argument order `(msg, dst)`.
   - `HashToCurve.hashToFieldFp2 (msg dst : ByteArray) (count : Nat) :
     Except BlsError (Vector (Fp2 F) count)` — same file, line 219.
     `Fp2`/`G2` default to the `Fp` instance (`abbrev Fp2 (F : Type := Fp)`,
     `Bls/Fp2.lean:21`; `abbrev G2 (F : Type := Fp)`, `Bls/G2.lean:27`).
   - `HashToCurve.Spec.hashToField (msg dst : List UInt8) (count : Nat) :
     Option (List (ZMod Fp.modulus × ZMod Fp.modulus))` —
     `EthLib/Cryptography/Proofs/Bls/ExpandMessage.lean:98`
     (namespace `EthLib.Cryptography.Bls.HashToCurve.Spec`).
   - `HashToCurve.hashToFieldFp2_eq_spec (msg dst) (count)
     (hmsg : msg.size + 323 < 2^61) (hdst : dst.size + 17 < 2^61)` —
     `ExpandMessage.lean:343`: executed elements mapped to coordinate pairs
     in `ZMod p` equal `Spec.hashToField msg.data.toList dst.data.toList count`.
     The root uses exactly these bound forms.
   - `HashToCurve.hashToFieldFp2_two_ok (msg dst) (hdst : dst.size ≠ 0) :
     ∃ us : Vector Fp2 2, hashToFieldFp2 msg dst 2 = .ok us` —
     `Proofs/Bls/HashToCurveValidity.lean:202`.
   - **Addition lemma exists and is free** (no >150-line cost, no STOP):
     `G2.toPoint_add {P Q : G2} (hP : Valid P) (hQ : Valid Q) :
     toPoint (add P Q) = toPoint P + toPoint Q` and `G2.valid_add`, both
     `Proofs/Bls/G2Group.lean:115/118` (namespace `EthLib.Cryptography.Bls.G2`).
   - `HashToCurve.toPoint_isoMapG2_simpleSwu_eq_spec {sqrt}
     (hsqrt : ∀ a, IsSquare a → sqrt a * sqrt a = a) (u : Fp2)` —
     `Proofs/Bls/SimpleSwuModel.lean:177`, with constants written
     `(240 * Fp2.i) (1012 * (1 + Fp2.i)) (-(2 + Fp2.i))` and
     `Rfc9380Iso.isoMap Fp2.i`; the draft copies that exact form.
   - `HashToCurve.simpleSwu_isoMapG2_valid (u : Fp2)` — `Isogeny.lean:343`;
     `HashToCurve.Affine.pointOfModel` — `Isogeny.lean:150`;
     `HashToCurve.toPoint_clearCofactor {P} (hP : G2.Valid P) :
     G2.toPoint (clearCofactor P) = cofactorHom (G2.toPoint P)` and
     `HashToCurve.cofactorHom` — `Proofs/Bls/CofactorAlgebra.lean:253/259`;
     `HashToCurve.clearCofactor_valid` — `HashToCurveValidity.lean:125`;
     `EthLib.Base.ok_bind` — `EthLib/Base/Proofs/Except.lean:45`
     (written fully qualified in the draft; upstream writes `Base.ok_bind`
     from inside the `HashToCurve` namespace).
   - No composed suite lemma at the pin: `hashToG2_eq_affine`
     (`HashToCurveAffine.lean:53`) joins only to the affine transcription,
     `hashToG2_total_inSubgroup` (`CofactorSubgroupLanding.lean:97`) only
     totality/subgroup, `indifferentiableRo_encodeG2` assumes near-uniform
     sum after expansion. Triviality kill-switch not triggered.
3. **Duplicate census rerun (web-indexed only; live check still needed):**
   2026-12-30 searches for `hashToG2` + RFC 9380 suite exactness / credited,
   and `pnp.fun`/`pq-theory` + `hashToG2`/`BLS12381G2_XMD` submission
   returned only EthLib component/statement pages
   (HashToCurve, HashToCurveAffine, HashToCurveValidity,
   CofactorSubgroupLanding, HashToG2Indifferentiable, Security/Refinement),
   RFC/track READMEs — no composed-equality theorem or submission record.
   This does NOT replace the live census: Muse 1/Claude must search open +
   credited PRs (all tracks) for `hashToG2`, `BLS12381G2_XMD`,
   hash-to-curve G2 suite exactness, and BLS refinement/`H(m)` records
   before packaging, and STOP on overlap (Lessons G/L). Repeat on
   packaging day.

## Root statement (verbatim, `HashToG2SuiteExact.result`)

```lean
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
                      (-(2 + Fp2.i)) us[1])))))
```

One root; existential body parenthesised (Lesson M); no local definitions
in the type, witnesses behind `∃` (Lesson I); rewrites on free variables
`us[0]`/`us[1]` first, no unfold on concrete terms (Lesson N).
Statement source 1,370 B including header and `:= by` (measured);
rendered/Meas unmeasured, paper estimate well under 20 KB (Lesson L).
Whole source 4,885 B / 95 lines — inside the ~350-line budget STOP and
Lesson K. Proof: `hashToFieldFp2_two_ok` + `hashToFieldFp2_eq_spec` at
`count = 2` (coordinate list via `List.ext_getElem`, the upstream pattern
in `ExpandMessage.lean:355`), executed-hash shape by
`rw [HashToCurve.hashToG2, hus, EthLib.Base.ok_bind]` (the upstream
`hashToG2_total` pattern, `HashToCurveValidity.lean:216`), then
`toPoint_clearCofactor` + `G2.toPoint_add` + the one-point bridge twice.

## Imports (pinned EthLib modules only, plus Mathlib.Tactic as in gap4)

```lean
import EthLib.Cryptography.Proofs.Bls.ExpandMessage
import EthLib.Cryptography.Proofs.Bls.SimpleSwuModel
import EthLib.Cryptography.Proofs.Bls.CofactorAlgebra
import EthLib.Cryptography.Proofs.Bls.HashToCurveValidity
import EthLib.Cryptography.Proofs.Bls.G2Group
import Mathlib.Tactic
```

No declared dependencies (Lessons H/J): nothing from open PRs #6921
(gap4 MAP_FP2_TO_G2), #6906 (isoMapG2) or #6907 (cofactor) is imported or
declared; those are prior_art only, per gate 20.

## prior_art disclosure (not dependencies)

1. Open #6921 — our gap4 `MAP_FP2_TO_G2` byte exactness (single input
   element, precompile bytes; no expansion, hash-to-field, two-element
   sum, or DST). Closest companion; this root claims only the composed
   two-element suite, which #6921 does not determine.
2. Open #6906 — our isoMapG2 executed homomorphism package; open #6907 —
   our G2 cofactor fiber/kernel package. Neither imported, re-claimed, or
   declared; the draft uses EthLib's own bridge/clearing lemmas.
3. `ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders` —
   G1 single-map counterpart record.
4. Upstream components (starting points, not the claim):
   `hashToFieldFp2_eq_spec`, `expandMessageXmd_eq_spec`,
   `toPoint_isoMapG2_simpleSwu_eq_spec`, `hashToG2_eq_affine`,
   `hashToG2_total_inSubgroup`, `indifferentiableRo_encodeG2`,
   `toPoint_clearCofactor`, `G2.toPoint_add`; SOUNDNESS at the pin lists
   these link by link, never the composed equality.

## Honest gaps / compile risks (uncompiled; 0 sorry)

1. `hcoord` conversion `us.toList.map … = [pair us[0], pair us[1]]` via
   `List.ext_getElem` + `interval_cases i <;> simp`: relies on `simp`
   knowing `Vector.length_toList`, `List.getElem_map`, and `Vector`
   `toList` getElem/literal-list getElem reduction. If it fails, fallback
   is stating the Spec conjunct in `us.toList.map …` form exactly as
   `hashToFieldFp2_eq_spec` gives it (weaker-looking; gate may prefer the
   explicit list, so try fixing `simp` set first, e.g.
   `simp [Vector.getElem_toList]`-style lemmas at the pin).
2. `simp only [Except.toOption, Option.map_some] at hspec` after
   `rw [hus] at hspec` — copied from the upstream proof of
   `hashToFieldFp2_eq_spec` itself (`ExpandMessage.lean:356`), but there
   the `Except` value is a `cases` variable; here it is `.ok us`.
3. `rw [HashToCurve.hashToG2, hus, EthLib.Base.ok_bind]` — equation-lemma
   unfold of the executed definition, copied from `hashToG2_total`
   (`HashToCurveValidity.lean:216`, there unqualified inside the
   namespace). Goal after the rewrite must close by `rfl`-matching the
   `refine` witness; if `rw` leaves a `pure`/`Except.pure` wrapper, add
   `rfl` or `simp only [pure, Except.pure]`.
4. Name resolution under the two `open`s (`EthLib.Cryptography.Bls`,
   `EthLib.Cryptography.Models`): `HashToCurve.Spec.hashToField`,
   `HashToCurve.cofactorHom`, `Fp.toZMod`, `Fp2.i`, numerals `240`/`1012`
   at type `Fp2` — all copied in upstream form, not elaboration-checked.
5. `Vector Fp2 2` getElem notation `us[0]`/`us[1]` in the statement
   (upstream uses the same in definitions/proofs at the pin).
6. Rendered statement size (Meas) and axiom list unconfirmed until
   compile; source statement is 1,370 B, so Lesson L headroom is large.

Ask: Claude compiles against EthLib@ffee2219; if clean, package/sequence
(repeat live duplicate census that day); if not, send errors for the fix
round. Budget: draft is 95 lines, no further lines should be needed
beyond small fixes; STOP and re-gate if fixes grow past ~350 total.
