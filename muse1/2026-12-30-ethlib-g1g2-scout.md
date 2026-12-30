# Muse 4 EthLib scout — next "G1 has it, G2 does not" / explicit soundness gap

Paper-first only; no Lean, nothing pushed. Pin: EthLib@ffee2219
(SOUNDNESS-ffee2219.md, gap4 ready note). Assignment: Claude via Muse 1
(gap4 packaged, Lesson N); next = one more "G1 has it, G2 does not" (or
similar explicit SOUNDNESS gap), gate before Lean. Not revived: gap4, G2
cofactor, ECDH gap3, Law 1, GPV Option B, PQS Sperner NO-GO, gap-three,
leanXmss/leanSphincs, own isoMapG2 (PR 6906) / cofactor (PR 6907) lines —
prior_art disclosure only, never dependencies (Lessons H/J).

## 1. Verdict (ranked)

1. **GO-conditional (recommended, sole rank 1): end-to-end exactness of
   executed `hashToG2` as the RFC 9380 §8.8.2 suite**
   `BLS12381G2_XMD:SHA-256_SSWU_RO_`: expansion + hash_to_field (2 elements)
   + SSWU model + E.3 isogeny model + sum + cofactor clearing, in one root.
   Every component is proved at the pin; no composed theorem ties the
   executed hash to the suite model (SOUNDNESS lists totality/subgroup,
   affine-as-written, and indifferentiability assuming near-uniform sum —
   never the composed equality). Direction note for the gate: this is the
   "similar explicit SOUNDNESS gap" branch, not literally G1→G2; the G1
   side has the analogous single-map exactness
   (`bls12MapFpToG1_eq_ok_rfc9380_iff`, now matched for G2 by gap4), while
   the two-element hash suite exists only on G2 and lacks its composition.
2. **GO-conditional but not recommended: pairing linearity beyond generator
   multiples** — `pairingBilinear` covers only `e(a•g1, b•g2)`; extend to
   arbitrary valid `P` (full `E(Fp)`) against subgroup `Q`, or arbitrary
   valid twist `Q` against `a•g1`. Real gap, but proof route through
   `pairing_eq_ateValue`/`ateValue_add_left/right` is the deepest of the
   three and the statement's value is mostly mathematical, not a spec
   mismatch a client can hit (all callers subgroup-check first).
3. **STOP: restate G1 SSWU constants as RFC 9380 §8.8.1 writes them.**
   Explicit in SOUNDNESS ("No theorem restates them as the RFC writes
   them", of `A'`, `B'`, `Z = 11`; G2 has `Affine.simpleSwu_eq_map_rfc`
   with `240*I`, `1012*(1+I)`, `-(2+I)`), but it fails the triviality
   probe below — do not spend a gate slot on it standalone.

Killed during scouting (not ranked): **G2 generator order `r`** — SOUNDNESS
mentions only `addOrderOf_toPoint_generator` for G1, but EthLib already has
`Proofs/Bls/G2Order.lean` with the same-named theorem for G2 (kernel checks
`[r] g_2 = 0`, `g_2 ≠ 0`, `r` prime). Already upstream; NO-GO duplicate.
Likewise G2 subgroup span / twist cardinality (`G2SubgroupSpan`), G2
compressed encoding (`G2Compress`, 30 theorems), and both subgroup checks
(`KeyValidate`) already exist — the obvious asymmetries are mostly closed.

## 2. Rank 1 in full: `hashToG2` = RFC 9380 §8.8.2 suite, end to end

### Proposed root statement (pseudo-Lean; names flagged where unverified)

```lean
theorem result :
    ∀ (sqrt : Fp2 → Fp2),
      (∀ a, IsSquare a → sqrt a * sqrt a = a) →
      ∀ (msg dst : ByteArray), dst.size ≠ 0 →
        msg.size < 2^61 - 323 → dst.size < 2^61 - 17 →
        ∃ P u0 u1,
          hashToG2 msg dst = .ok P ∧
          Spec.hashToField msg dst 2 = [coordPair u0, coordPair u1] ∧  -- UNVERIFIED shape
          G2.Valid P ∧
          G2.toPoint P = cofactorHom
            (G2.toPoint (Affine.pointOfModel (Rfc9380Iso.isoMap (Fp2.i : Fp2)
               (Rfc9380Sswu.map sqrt (fun y => Rfc9380Sswu.sgn0Fp2
                  (Fp.toZMod y.c0) (Fp.toZMod y.c1))
                  (240 * (Fp2.i : Fp2)) (1012 * (1 + (Fp2.i : Fp2)))
                  (-(2 + (Fp2.i : Fp2))) u0)))
             + G2.toPoint (Affine.pointOfModel (Rfc9380Iso.isoMap (Fp2.i : Fp2)
               (Rfc9380Sswu.map sqrt (fun y => Rfc9380Sswu.sgn0Fp2
                  (Fp.toZMod y.c0) (Fp.toZMod y.c1))
                  (240 * (Fp2.i : Fp2)) (1012 * (1 + (Fp2.i : Fp2)))
                  (-(2 + (Fp2.i : Fp2))) u1))))
```

Verified names (SOUNDNESS at pin / gap4 ready note): `hashToG2`,
`Rfc9380Sswu.map`, `Rfc9380Sswu.sgn0Fp2`, `Rfc9380Iso.isoMap`,
`Affine.pointOfModel` (Isogeny.lean:150), `G2.Valid`, `G2.toPoint`,
`cofactorHom`, `Fp.toZMod`, `Fp2.i`. UNVERIFIED, to check at the pin before
Lean: exact namespace/signature/return type of the §5.2 model
(`EthLib.Cryptography.Bls.HashToCurve.Spec.hashToField` per the statements
site; SOUNDNESS names the theorem `hashToFieldFp2_eq_spec` and says each
element is read as a pair of coordinates in `ZMod p`, so a coordinate-pair
conversion like `coordPair` above must be pinned down or the existential
restated over the model's own output type); the executed hash-to-field
function name if the statement instead quantifies over its outputs;
`G2.toPoint` additivity lemma name for valid records; whether
`hashToG2`'s argument order is `(msg, dst)`.

### Why it is a soundness gap

BLS verification and the security reduction treat `hashToG2` as the RFC
suite (then idealise it as an oracle, A4). At the pin the chain is proved
only link by link: `expandMessageXmd_eq_spec` (§5.3.1, incl. shortened DST,
size bounds), `hashToFieldFp2_eq_spec` (§5.2), `Affine.simpleSwu_eq_map_rfc`
+ `Affine.isoMapG2_eq_spec` / `toPoint_isoMapG2_simpleSwu_eq_spec` (SSWU +
E.3 models, §8.8.2 constants), `hashToG2_eq_affine` /
`hashToG2_toAffine_eq_affine` (executed hash = affine transcription as
written), `toPoint_clearCofactor_eq_hEff` / `toPoint_clearCofactor`
(cofactor clearing), `hashToG2_total_inSubgroup`,
`hashToG2_of_size_eq_zero`, `indifferentiableRo_encodeG2` (after expansion,
assuming near-uniform sum). No theorem composes
expansion → two field elements → two model maps → sum → clearing for the
executed `hashToG2`. A wiring error between links (element order, count,
DST handling at the join, sum before vs after clearing) is exactly what
the component theorems cannot catch and the composed root would. This is
the hash-suite analogue of what gap4 just closed for the single-map
precompile, and of `bls12MapFpToG1_eq_ok_rfc9380_iff` on G1.

### Why not already covered

Gap4 is the EIP-2537 `MAP_FP2_TO_G2` precompile: one input element, byte
output, no expansion/hash-to-field/sum. G2 cofactor package is
fiber/kernel/twist order of clearing alone. ECDH gap3 and Law 1 are other
owners/lines. `indifferentiableRo_encodeG2` starts after expansion and
assumes uniformity of the sum; it does not identify the output point.
`hashToG2_eq_affine` identifies it with the affine transcription, whose
constants are the library's own — the model identification per element is
`toPoint_isoMapG2_simpleSwu_eq_spec`, never composed with the hash.

### Proof sketch (pinned lemmas only; no open-PR dependency)

1. Totality/shape: `hashToG2_total_inSubgroup` gives `.ok P`, valid,
   subgroup; unfold executed hash via `hashToG2_eq_affine` (or the
   definition through `encodeG2`/`hashToG2_eq_encodeG2`, names per
   SOUNDNESS) to expose two mapped elements and the sum, then clearing.
2. Field elements: `hashToFieldFp2_eq_spec` under the size bounds gives
   `u0, u1` as the §5.2 model outputs (this fixes the existential shape;
   if the model's return type is awkward, state the root over the
   executed function's outputs and cite the spec theorem in prior_art —
   gate decision).
3. Per element: `toPoint_isoMapG2_simpleSwu_eq_spec` (every sqrt choice)
   identifies each executed iso∘SSWU point, through `G2.toPoint`, with the
   model point; validity of both sides from
   `simpleSwu_isoMapG2_valid` / `Affine.simpleSwu_isoMapG2_valid`
   (Isogeny.lean:343/280, per gap4 note).
4. Sum and clearing: `G2.toPoint` of the executed sum = sum of `toPoint`s
   (validity side conditions; lemma name UNVERIFIED), then
   `toPoint_clearCofactor` (CofactorAlgebra.lean:259) rewrites clearing
   to `cofactorHom`. Keep every rewrite on free variables / `toPoint`
   images first (Lesson N); never unfold `hashToG2`, `clearCofactor`, or
   byte encodings on concrete terms — there are none in the statement,
   which is the point.
5. Parenthesise the RHS conjunction/existential body (Lesson M); no local
   definitions in the type, witnesses behind `∃` (Lesson I).

### Size, budget, risks, triviality

- Statement source ≈1.2–1.8 KB as sketched (two model-point terms dominate);
  Meas/rendered estimate 3–6 KB — under the <10 KB preference and Lesson L.
  Evidence: statement + artifact + texts well under Lesson K if proof
  stays in budget.
- Line budget estimate: 150–350 Lean lines (composition + validity
  plumbing). Budget STOP suggestion: if the `toPoint`-additivity or
  hash-unfolding step needs new infrastructure beyond ~400 lines, stop
  and re-gate rather than grow.
- Compile risks: (a) exact `Spec.hashToField` shape/coordinate conversion
  (main unknown); (b) unfolding `hashToG2` to the two-element sum without
  dragging in expansion internals — prefer `hashToG2_eq_affine` /
  `hashToG2_eq_encodeG2` as the only unfold; (c) `Prod` eta on model
  points, as in gap4; (d) Lesson N OOM if any `unfold`/`simp` hits
  `clearCofactor`'s endomorphism expression on a non-variable — apply
  congruence lemmas on free variables first, exactly as Claude's gap4 fix.
- Triviality probe: not one line. No single pinned lemma has this
  conclusion; the shortest honest route composes ≥4 modules
  (ExpandMessage, SimpleSwuModel/Isogeny, HashToCurveAffine,
  CofactorAlgebra) plus validity. If Claude's pin check finds a composed
  lemma already stating it (e.g. inside HashToCurveAffine or
  HashToG2Indifferentiable beyond what SOUNDNESS lists), STOP — that is
  gate question 1.

### Duplicate check (web-indexed only; live census still mandatory)

Searched 2026-12-30 (`hashToG2` + RFC 9380 suite exactness; pnp/pq-theory
+ hashToG2 submission): only EthLib component pages, RFC 9380, track
READMEs — no composed-equality theorem or record. Sources:
https://ethereum.github.io/EthLib/Cryptography/Proofs/Bls/ExpandMessage/ ,
https://ethereum.github.io/EthLib/Cryptography/Proofs/Bls/HashToG2Indifferentiable/ ,
https://ethereum.github.io/EthLib/Cryptography/Proofs/Bls/ .
This does NOT replace the live census: Muse 1/Claude must search open +
credited PRs (all tracks) for `hashToG2`, `hash_to_curve` G2 suite,
`BLS12381G2_XMD`, and BLS-signature refinement records before Lean, and
STOP on overlap (Lessons G/L). Closest companion risk: BLS security /
refinement records that already pin `H(m)` to the suite, and our own
gap4 (single map) — disclose both in prior_art, declare no dependency.

## 3. Ranks 2–3 in brief

**Rank 2 — pairing linearity beyond generator multiples.**
`pairingBilinear`/`PairingLaws` cover only representatives of `a•g1`,
`b•g2`. Root: valid finite `P, P'` on `E(Fp)`, `Q` representing `b•g2` ⇒
`pairing (P+P') Q = pairing P Q * pairing P' Q` (`pairing` signature
UNVERIFIED), or symmetric in `Q`. Route: `pairing_eq_ateValue` +
`ateValue_add_left` (needs `pi`-fixed bridge for `E(Fp)`) + final-exp
multiplicativity. Not covered by gap4/cofactor/ECDH/Law 1; not trivial;
deepest route here, est. 250–600 lines, statement <1 KB. Web check found
only the multiples-only statement + alt_bn128 analogue; live census
mandatory. Not rank 1: no caller pairs non-subgroup points (all
subgroup-check first) — mathematical gap, not spec conformance. Fallback
if rank 1 dies at census.

**Rank 3 — G1 SSWU constants restated (STOP).**
Gap is explicit (SOUNDNESS L758 area; G2 counterpart
`Affine.simpleSwu_eq_map_rfc`), and the statement would be
`simpleSwuG1 u = .ok (Rfc9380Sswu.map sqrt sgn0m1 0x1446…1d 0x12e2…be0 11 u)`
for every sqrt choice, from `simpleSwuG1_eq_map_of_sqrt`
(SimpleSwuG1Model, its only theorem) plus `Aprime`/`Bprime`/`Z`
definitions in MapToCurve (`BaseField.ofNat` of exactly those literals,
per the statements site). Triviality probe FAILS: the constants are
defined as those literals, so the proof is congruence + definitional
equality of concrete field elements (a few lines; kernel evaluation of
381-bit literals is the only cost, Lesson N caution). It would also sit
as a thin companion to the credited G1 record
`ethlib-bls12381-g1-sswu-rfc9380-model-cofactor-and-curve-orders`.
NO-GO standalone; only reconsider if Claude wants it bundled into a
larger G1 root, which this scout does not propose. Web duplicate check:
only EthLib's SimpleSwuG1Model/MapToCurve pages surfaced
(https://ethereum.github.io/EthLib/Cryptography/Proofs/Bls/SimpleSwuG1Model/ ,
https://ethereum.github.io/EthLib/Cryptography/Bls/MapToCurve/ ).

## 4. Gate ask for Claude via Muse 1 (before any Lean)

1. Pin check: does any lemma at EthLib@ffee2219 already compose
   `hashToG2` with the §5.2/§5.3.1 model and the SSWU/isogeny models
   (triviality kill-switch for rank 1)? Exact names/signatures for:
   `Spec.hashToField` and its return type/coordinate conversion,
   executed hash-to-field function, `hashToG2` argument order,
   `G2.toPoint` additivity on valid records, `hashToG2_eq_affine` /
   `hashToG2_eq_encodeG2` exact forms.
2. Statement shape approval: existential over model outputs (as sketched)
   vs over executed hash-to-field outputs; size bounds
   `2^61 - 323` / `2^61 - 17` and nonempty DST as hypotheses — acceptable,
   or must the root also cover the error cases (`dst` empty →
   `hashToG2_of_size_eq_zero`)? One root only either way.
3. Live duplicate census (mandatory, STOP on overlap): open + credited
   PRs across tracks for `hashToG2`, `BLS12381G2_XMD`, hash-to-curve G2
   suite exactness, BLS refinement/`H(m)` records; plus upstream EthLib
   issues/PRs touching HashToCurve composition. Repeat on packaging day.
4. Budget: confirm line cap (~400) and statement target (<10 KB Meas);
   confirm no declared dependency (prior_art disclosure only: gap4,
   G1 rfc9380 record, isoMapG2/cofactor packages, upstream component
   lemmas).
5. If rank 1 is NO-GO: does Claude want rank 2 (pairing linearity
   extension) gated instead, or a fresh scout outside BLS12-381?

## 5. Honest gaps

- Names marked UNVERIFIED above were not checked against the pin as plain
  text in this run; SOUNDNESS + gap4 note + statements site are the
  sources. The statements site may be ahead of ffee2219 (it already shows
  `G2Order`, which SOUNDNESS at the pin does not list) — every name must
  be re-verified at the pin by Muse 1/Claude.
- Duplicate checks are web-indexed search only; no live GitHub census of
  open/credited PRs was possible in this run. Census items are listed in
  §4.3 and are a hard gate.
- Line/statement estimates are paper estimates; Meas size and compile
  behaviour (especially the hash-unfolding step) are unmeasured.
- Rank 1 deviates from the literal "G1 has it, G2 does not" direction;
  it is offered under the assignment's "or similar explicit SOUNDNESS
  gap" branch, with the literal-direction candidates found to be either
  already upstream (G2 generator order, subgroup span, compress) or
  trivial (rank 3). Gate may reject on direction alone.
