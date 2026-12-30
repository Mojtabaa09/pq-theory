# EthLib SOUNDNESS gap scout #3 — paper-first, for Muse 1 / gate

Date: 2026-12-30. Verdict: **GO-for-gate** (one candidate). **NO-GO for Lean until gate.**
No Lean built, nothing pushed, Muse 1 / user not contacted by this scout.
Pin verified locally: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`
(`git rev-parse HEAD` in `scout-ethlib/EthLib`, reused read-only; `SOUNDNESS.md`
17,084 lines). Blueprints clone at `364986d1a000d7da16f2e60e20cc6b99fe0b1ec3`,
1,760 submissions in `research/submissions/`.
Excluded as instructed: `isoMapG2` (SOUNDNESS ~L745, packaged `b752fc2`), G2
cofactor fiber+kernel (L759–770, packaged `4a9ed43`), builder-payout L15361
(backup only), Muse 3's Law1 area, and thin companions of the G1 records.

## 1. Candidate

**Exact fiber, collision equivalence and image size of executed secp256k1 ECDH
in the private key, for every valid nonzero public key.**

For a fixed `pk` on the curve, `pk ≠ .infinity`, the executed map
`a ↦ ecdh a pk` (`Fn → Except Secp256k1Error (Vector UInt8 32)`) satisfies:

1. for nonzero `a b : Fn`, `ecdh a pk = ecdh b pk` exactly when `a = b` or
   `a = -b` (the sign symmetry of the x-only secret, and nothing else);
2. every attained secret has exactly **2** private-key preimages in all of
   `Fn` (the zero key errors, so it is never in a fiber of an `.ok` value,
   and `a ≠ -a` for `a ≠ 0` since `n` is an odd prime);
3. the image — the set of attainable 32-byte secrets — has exactly
   `(Fn.modulus - 1) / 2` elements, for every such `pk` (in particular the
   count does not depend on the public key).

This is the same kind as the two packaged gaps: SOUNDNESS records only the
one-run characterization (`ecdh_eq_ok_iff`: when a secret is returned and
that it is the x of `d Q`) plus commutativity/existence for generator keys.
It nowhere states which private keys collide, how large a fiber is, or how
many distinct secrets exist — the executed-map exactness (equivalence +
fiber + image) is missing, while every ingredient (prime order `n`,
`card_point`, every point a multiple of the generator, y determined up to
sign by x, big-endian injectivity below `2^256`) is already proved in
EthLib but never composed at the `ecdh` entry point.

## 2. Exact SOUNDNESS.md lines at pin

L1003–L1006 (verbatim):

- L1003: "`ecdh_eq_ok_iff` (`Proofs/Secp256k1/Ecdh.lean`) states ECDH in the group of the curve."
- L1004: "It is the Diffie-Hellman primitive of SEC 1 v2 §3.3.1, with no key derivation function."
- L1005: "By it, ECDH returns a secret exactly when the public key is a point of the curve other than `O` and the private key is nonzero."
- L1006: "The secret is then the `x` of their product, as 32 big-endian bytes."

Supporting line L904: "`card_point` (`Proofs/Secp256k1/Order.lean`) proves
that the group has `n` points, so the cofactor is 1."

That is the whole ECDH entry: no collision criterion, no fiber count, no
image size, and `ecdh_comm` / `exists_ecdh_eq_ok` (commutativity and
existence, both only for keys of the form `mul b generator`) are not even
mentioned. The gap is an asymmetry of the same shape as the G2-cofactor one
(only onto-ness recorded there; only the one-run iff recorded here), not a
"No theorem …" sentence — gate should judge it on that basis.

## 3. Definitions involved (file:line at pin)

Executed side:

- `EthLib/Cryptography/Secp256k1/Ecdh.lean:28` —
  `def ecdh (sk : Fn) (pk : Point) : Except Secp256k1Error (Vector UInt8 32)`:
  rejects `.infinity` and off-curve `pk`, computes `Point.mul sk pk`,
  rejects `.infinity`, else returns the 32 big-endian bytes of the affine x.
- `EthLib/Cryptography/Secp256k1/Field.lean:30` `Fn.modulus`
  (`0xFFFF…4141`, i.e. `n`); `:47` `abbrev Fn := Fin Fn.modulus`;
  `:24` `Fp.modulus` (`p = 2^256 - 2^32 - 977`).

Proof side (all pinned, no declared dependency needed):

- `EthLib/Cryptography/Proofs/Secp256k1/Ecdh.lean:96` `ecdh_eq_ok_iff`
  (the iff quoted at L1003–1006); `:51` `ecdh_comm`, `:73`
  `exists_ecdh_eq_ok`, `:83` `mul_ne_infinity` in the same file.
- `EthLib/Cryptography/Proofs/Secp256k1/Order.lean:44`
  `addOrderOf_generator : addOrderOf (toPoint generator) = Fn.modulus`;
  `:107` `card_point : Nat.card curve.Point = Fn.modulus`;
  `:126` `Point.toPoint_mul'`; `:131` `Point.exists_eq_mul_generator`
  (every curve point is `mul k generator` for some `k : Fn`).
- `EthLib/Cryptography/Proofs/Secp256k1/Curve.lean:103` `Point.toPoint_neg`;
  `toPoint_inj`, `isOnCurve_neg/add/mul` in the same file.
- `EthLib/Cryptography/Proofs/Ecdsa/Curve.lean:64–72` `Laws` fields
  `toPoint_neg`, `toPoint_inj`, and `y_eq_or_eq_neg` (two curve points with
  one x have y equal or negated); `Laws.mul_mul` (l.168),
  `Laws.mul_ne_infinity` (l.185, needs `Fact n.Prime`).
- `EthLib/Cryptography/Proofs/Secp256k1/Field.lean:350`
  `Fn.modulus_prime : Nat.Prime Fn.modulus` with the `Fact` instance at
  l.367; `:372` `Fn.toZMod : Fn ≃+* ZMod Fn.modulus`; `:378`
  `Fn.toZMod_neg`.
- `EthLib/Base/Proofs/ByteOrder.lean:271` `ByteOrder.toBE_inj`
  (big-endian encodings of numbers below `256^n` are injective);
  `:235` `ofBE_toBE`.

## 4. Proposed root statement (Lean-like, pinned names only, no own defs, no notation/macro)

```lean
theorem result :
    ∀ pk : EthLib.Cryptography.Secp256k1.Point,
      pk ≠ EthLib.Cryptography.Secp256k1.Point.infinity →
      pk.isOnCurve = true →
      (∀ a b : EthLib.Cryptography.Secp256k1.Fn, a ≠ 0 → b ≠ 0 →
        (EthLib.Cryptography.Secp256k1.ecdh a pk =
            EthLib.Cryptography.Secp256k1.ecdh b pk ↔ (a = b ∨ a = -b))) ∧
      (∀ a : EthLib.Cryptography.Secp256k1.Fn, a ≠ 0 →
        Nat.card {b : EthLib.Cryptography.Secp256k1.Fn //
          EthLib.Cryptography.Secp256k1.ecdh b pk =
            EthLib.Cryptography.Secp256k1.ecdh a pk} = 2) ∧
      Nat.card {z : Vector UInt8 32 // ∃ a : EthLib.Cryptography.Secp256k1.Fn,
          a ≠ 0 ∧ EthLib.Cryptography.Secp256k1.ecdh a pk = .ok z} =
        (EthLib.Cryptography.Secp256k1.Fn.modulus - 1) / 2
```

Notes for gate/build:

- The `↔` is parenthesised under the `∀`/arrows (Lesson M). No `match`,
  `if let`, self-definition, notation/macro/`set_option`, or large literal
  in the statement; `Fn.modulus` is a pinned name, not a literal.
- Preconditions are exactly the caller preconditions of `ecdh_eq_ok_iff`
  (valid nonzero public key); the zero private key is excluded only where
  the statement needs it, and the fiber in conjunct 2 ranges over **all**
  of `Fn`, so the error case is accounted for, not assumed away.
- Deliberately not claimed: an x-coordinate characterization of the image
  (`x^3 + 7` a nonzero square), pk-independence of the image *set* (only
  its size, via conjunct 3 holding for every `pk`), the discv5/RLPx KDF
  layers built on the secret, and any hardness statement. Adding the
  square-characterization would need decompression lemmas and is a
  separate, heavier front; it must not be bundled in to inflate this one.

## 5. Proof route (paper sketch, named lemmas)

1. **Reduce to the generator.** From `Point.exists_eq_mul_generator`,
   `pk = mul c generator` for some `c : Fn`; `c ≠ 0` because `pk ≠
   .infinity` and `Ecdsa.laws.mul_generator_ne_infinity`. By
   `Ecdsa.laws.mul_mul`, `mul a pk = mul (a * c) generator` up to the
   `Fn`/`ZMod n` identification (`Fn.toZMod`, a ring equiv). So it suffices
   to prove the collision criterion for `pk = generator` with scalars
   `a * c`, `b * c`, then cancel the nonzero `c` in the field `ZMod n`
   (`Fn.modulus_prime` + `Fact` instance) and pull back through
   `Fn.toZMod` injectivity, using `Fn.toZMod_neg` for the sign case.
2. **Forward (collision ⇒ `a = ±b`).** If `ecdh a pk = ecdh b pk` with
   `a b ≠ 0`, both sides are `.ok` (`ecdh_eq_ok_iff`, or
   `exists_ecdh_eq_ok` after step 1), giving affine points `(x₁, y₁)`,
   `(x₂, y₂)` on the curve with `toPoint (affine xᵢ yᵢ) = Fn.toZMod _ •
   toPoint pk` and equal 32-byte big-endian x-encodings. `ByteOrder.toBE_inj`
   (both `xᵢ.val < Fp.modulus < 2^256 = 256^32`) gives `x₁ = x₂`.
   `Laws.y_eq_or_eq_neg` gives `y₂ = y₁` or `y₂ = -y₁`; in the second case
   `affine x₂ y₂ = -(affine x₁ y₁)` as executed points, and
   `Point.toPoint_neg` turns it into negation in `curve.Point`. Hence
   `Fn.toZMod b • toPoint pk = ± (Fn.toZMod a • toPoint pk)`. Writing
   `toPoint pk = Fn.toZMod c • toPoint generator` (step 1) and using
   `addOrderOf_generator = Fn.modulus` (scalar action of `ZMod n` on the
   generator is faithful: `k • G = 0 ↔ k = 0` in `ZMod n`, via
   `addOrderOf_dvd_iff_nsmul_eq_zero` / `smul_eq_val_nsmul`,
   Order.lean:121) gives `Fn.toZMod b * Fn.toZMod c =
   ± (Fn.toZMod a * Fn.toZMod c)` in the field `ZMod n`; cancel
   `Fn.toZMod c ≠ 0`, pull back: `b = a` or `b = -a`, i.e. `a = b ∨ a = -b`.
3. **Backward (`a = ±b` ⇒ collision).** `a = b` is `rfl`. For `a = -b`:
   `mul (-b) pk` and `mul b pk` have `toPoint` images negated
   (`Point.toPoint_mul'`, `Fn.toZMod_neg`, `neg_smul`), both are affine
   (nonzero scalar, valid nonzero `pk`: `mul_ne_infinity`), so by
   `toPoint_inj` + `Point.toPoint_neg` the executed points are negations,
   hence share their x-coordinate, hence `ecdh` returns the same bytes
   (unfold `ecdh` on the affine case, or go through `ecdh_eq_ok_iff` with
   the same witness x). No y-coordinate is ever computed.
4. **Fiber = 2.** For `a ≠ 0`, conjunct 1 plus `ecdh 0 pk ≠ ecdh a pk`
   (error vs `.ok`, from `ecdh_eq_ok_iff`) shows the fiber subtype is
   exactly `{a, -a}`; `a ≠ -a` because `2a = 0` in `ZMod n` with `n` an odd
   prime (`Fn.modulus_prime`, `n % 2 = 1` by `decide` on the pinned
   literal inside the proof) forces `a = 0`. So `Nat.card = 2` by an
   explicit equiv with `Fin 2` / `Set.pair` cardinality — no choice, no
   `native_decide`.
5. **Image size.** The nonzero scalars (`Nat.card {a : Fn // a ≠ 0} =
   Fn.modulus - 1`, since `Fn = Fin Fn.modulus`) partition into fibers of
   size 2 over the image subtype: the map `a ↦ ecdh a pk` from nonzero
   `Fn` to the image subtype is surjective by construction and every fiber
   has card 2 by conjuncts 1–2 (the fiber over an image point, restricted
   to nonzero scalars, is the full fiber of conjunct 2). Standard finite
   counting (`Nat.card_eq` via `Fintype.card_congr` to a sigma type, or
   `Finset.card_eq_sum_card_fiberwise` after `Fintype` instances for `Fn`
   and `Vector UInt8 32`) gives `Fn.modulus - 1 = 2 * Nat.card image`,
   hence the stated `(Fn.modulus - 1) / 2` (division exact since `n` odd).
   This counting step is the main formalization risk (see §9); it is
   generic Mathlib, no EthLib-specific content.
6. **Imports (build, after gate):** start from
   `EthLib.Cryptography.Proofs.Secp256k1.Ecdh` (which publicly imports the
   executed `ecdh` and, via `Recovery`, the curve/order/laws stack) plus
   `EthLib.Base.Proofs.ByteOrder` if `toBE_inj` is not already reachable;
   verify name resolution in the checker image v7 and add only the
   narrowest pinned imports. No declared dependency: root uses only
   pinned EthLib names, so Lesson H (unused declared dep) and Lesson J
   (redeclaring/shadowing a trusted declaration) are vacuous. If gate
   imposes a dependency, imports must be exactly its list or a subset and
   the combined build must be tested, else STOP.
7. `#print axioms result` must show only `propext`, `Classical.choice`,
   `Quot.sound`. No `sorry`/`native_decide`/`match`/`if let` in the bundle
   (the executed `ecdh` itself contains a `match`, but that is pinned
   EthLib code, not our statement/source).

## 6. Numerics / edge cases (checked outside Lean)

- `n = Fn.modulus = 0xFFFF…4141` is odd; `(n - 1) / 2 =
  57896044618658097711785492504343953926418782139537452191302581570759080747168`.
- `Fp.modulus < 2^256` and `Fn.modulus < 2^256`, so the `toBE_inj`
  hypothesis `x.val < 256^32` holds for every coordinate.
- Boundary cases are inside the statement, not split off: `a = -a` only at
  `a = 0` (excluded, and its error value is in no `.ok` fiber); `pk`
  affine with `y = 0` cannot occur for a valid nonzero `pk` in a group of
  odd prime order (it would be a point of order 2) — the proof does not
  need this separately, since step 2's sign dichotomy already covers it
  and step 4's `a ≠ -a` is what makes the fiber exactly 2, not 1.
- Invalid/`infinity` `pk` is not claimed: there `ecdh` is constant-error
  and the fiber is all of `Fn`; stating that would be a routine
  specialization and is deliberately left out (anti-farming, Lesson L).

## 7. Why not thin / not a companion

- The new mechanism is the composition, at the executed `ecdh` entry
  point and for an **arbitrary** valid public key, of three facts that
  live in three different modules and are never joined in SOUNDNESS:
  faithfulness of the `ZMod n` scalar action on a generator of the
  order-`n` group (Order.lean), x-coordinate sign dichotomy
  (`Laws.y_eq_or_eq_neg`), and injectivity of the 32-byte big-endian
  encoding below `2^256` (ByteOrder). Neither `ecdh_eq_ok_iff` (one run)
  nor `ecdh_comm`/`exists_ecdh_eq_ok` (generator keys, existence) implies
  the collision criterion: from the iff alone, two different private keys
  giving one secret could a priori differ by more than sign, and the
  image could a priori be any size up to `n - 1`.
- It is not an iff-unfolding of a definition, not a specialization of a
  credited record, and not a cofactor/isogeny analogue: no BLS, no
  alt_bn128, no hash-to-curve. The sign symmetry is the mathematical
  content of x-only ECDH (the reason the secret is not a uniform key and
  a KDF is needed), stated as exact fiber/image arithmetic over the
  executed function.
- Companion risk is real and must be disclosed (§8): the sign-symmetry
  idea appears in credited/upstream form for X25519 public keys and for
  ECDSA `s ↦ n - s`. If gate judges "x-only sign fiber" already covered
  in kind by those, verdict becomes NO-GO and no smaller variant (e.g.
  generator-only `pk`, or equivalence without the counts) should be
  substituted — those are exactly the routine specializations Lesson L
  forbids splitting off.

## 8. Duplicate check and disclosure list

Local blueprints (1,760 submissions at `364986d1`): full-text search of
`research/submissions/*.json` for `ecdh_eq_ok_iff` and `Secp256k1.ecdh` —
**no submission mentions either**. `ecdh` (case-insensitive) hits only
discv5/QUIC-TLS handshake records (different `ecdh`: discv5 ephemeral /
TLS ECDHE), and `shared secret` hits only the Concat-KDF length record and
the QUIC-TLS record. Web search (2026-12-30, `browser.search`, query
"pq-evm-blueprints secp256k1 ecdh fiber shared secret EthLib") returned
only the EthLib docs page for `Cryptography.Secp256k1.Ecdh` (confirming
exactly the three upstream theorems `ecdh_comm`, `exists_ecdh_eq_ok`,
`ecdh_eq_ok_iff`) and the blueprints repo front page — no submission or PR
naming this claim. **Unverified live:** open PRs of
`MuncleUscles/pq-evm-blueprints` were not exhaustively enumerated (local
clone + search index only); re-check open PR titles/claims for
`ecdh` / secp256k1 shared-secret fiber at gate and again before packaging.
If an overlapping open PR exists, STOP.

Nearest records, to disclose in `prior_art`:

1. `x25519-zero-output-iff-small-order` — includes "`publicKey_eq_iff`:
   two keys share a public key exactly when their clamped scalars are
   equal or sum to `8 ℓ`" (SOUNDNESS X25519 section). Same sign-symmetry
   idea for the Montgomery u-coordinate, but: different curve and executed
   map (clamped ladder at `u = 9`, public key, not a shared secret),
   collision criterion is `k₁ + k₂ = 8ℓ` over clamped scalars rather than
   `a = ±b` over the full scalar field, no fiber cardinality and no image
   size, and the public key there is at a fixed base point whereas here
   `pk` is arbitrary valid nonzero. Closest companion risk; disclose
   first.
2. `x25519-decode-fibers` — exact fibers/image of `decodeUCoordinate` and
   `decodeScalar` with x25519 invariance. Fiber-counting in kind, but
   about input decoding, not the secret map; no overlap in statement.
3. `ethlib-ecdsa-small-r-fourfold-malleability-eip7951-forgery` and
   upstream `verify_iff_s_eq_or_neg` (SOUNDNESS secp256k1/P-256 sections)
   — `(r, s)` vs `(r, n - s)` signature malleability. Same `±` symmetry
   on the same curve, but about signature verification, not ECDH; the
   mechanism there is the verification equation, here the x-projection of
   the scalar action. Disclose.
4. `ethlib-ecdsa-signature-encoding-fiber-frontier` — fiber of the 64-byte
   signature encoding (`toBytes`/`toNats` congruence mod `2^256`). Byte
   encoding fiber only; no group action, no ECDH.
5. `ethlib-discv5-handshake-first-failure-exact` — mentions an `ecdh`
   failure stage in discv5 handshakes; error precedence, not the
   secp256k1 secret map's fibers.
6. Our own packaged `isoMapG2` (`b752fc2`) and G2-cofactor (`4a9ed43`)
   bundles — same track and same "executed map exactness" kind, disjoint
   mathematics (BLS12-381 isogeny/cofactor vs secp256k1 x-only ECDH);
   disclose so the kind-level repetition is explicit. No dependency on
   either is proposed (Lesson H).

## 9. Size estimates and LESSONS H–M

- Formal statement: ~1.2–1.8 KB fully qualified (root in §4). Lesson I
  (canonical statement ≤ 32,768 B, no self-defs) and Lesson L
  (`formal_statement < 20,000 B`, aim ≤ 18 KB) comfortably met.
- Source: collision criterion (~120–200 lines: reduction to generator,
  byte injectivity, sign dichotomy, field cancellation) + fiber equiv
  (~30 lines) + image counting (~60–120 lines, the riskiest part) +
  imports/axiom check. Estimate **10–20 KB** source; total evidence
  (statement + source + claim/prior-art JSON) **15–28 KB < 65,536 B**
  (Lesson K), and whole file well under the ~60 KB PROOF/artifact
  envelope. STOP-and-return-to-gate if source passes ~45 KB, if the image
  count needs a self-definition in the statement, or if imports pull in
  the Security/game stack.
- Lesson H: no declared dependency; root actually uses only pinned
  EthLib declarations. Lesson J: nothing trusted is redeclared; helpers
  are new names in our file, absent from the statement. Lesson M: `↔`
  parenthesised under `∀` (see §4). Lesson L anti-farming: one root, all
  three conjuncts are one family (equivalence ⇒ fiber ⇒ image); no
  fallback variant, no routine specializations (invalid-`pk` constant
  fiber, generator-only case) split off or bundled in.
- Framing: positive characterization of executed code; no attack /
  tightness / weakness framing (the fiber count is stated as exact
  arithmetic, not as a vulnerability); no notation/macro/`set_option` in
  the bundle; no model/agent names in submission files.
- Axioms: only `propext`, `Classical.choice`, `Quot.sound`; `#print
  axioms` at build. Compilation is Claude's; Muse 2 pushes nothing, opens
  no PR, comments nowhere, signs nothing.

## 10. Other gaps checked and rejected in this scout

- **alt_bn128 ECADD/ECMUL executed fibers** (SOUNDNESS alt_bn128 section,
  `ecadd_toPoint`/`ecmul_toPoint`): no submission mentions `ecadd`/`ecmul`
  (full-text search, 0 hits), and the ECMUL scalar fiber over 32-byte
  scalars is genuinely non-uniform. Rejected for this round: ECADD fiber
  is routine group counting (exactly `q` pairs), and the family sits
  next to the credited `ethlib-altbn128-twist-order-cyclicity-frobenius-subgroup`
  (which already claims "fibers of cofactor clearing" on the twist) —
  companion risk higher than the ECDH candidate, mechanism weaker.
  Keep as a possible later scout only if gate wants precompile fibers.
- **MODEXP power-map fiber** (L3640 `compute_eq_pow_mod`): for prime
  modulus the fiber/image of `x ↦ x^e` is classical cyclic-group
  arithmetic; over the executed byte-input interface (variable lengths,
  leading zeros, truncation) the statement balloons and the new content
  is a Mathlib wrapper. NO-GO as thin/heavy.
- **X25519 public-key fiber count**: `publicKey_eq_iff` already gives the
  collision criterion upstream and is inside credited
  `x25519-zero-output-iff-small-order`; counting keys per public key from
  it plus the clamp fiber (`x25519-decode-fibers`) is a companion of two
  credited records. NO-GO.
- **alt_bn128 twist cofactor fiber**: already claimed in
  `ethlib-altbn128-twist-order-cyclicity-frobenius-subgroup` title/claim.
  Duplicate; also companion to our G2-cofactor bundle. NO-GO.
- **KZG embedded setup decodes / order divides `r`** (L2104): explicit
  gap, but it is a 4096+4096+65-point kernel computation, not an
  executed-map fiber/equivalence, and `native_decide` is banned; not
  feasible in the size/axiom envelope. NO-GO.
- **AES/ChaCha/BLAKE2F bijection fibers**: round-trip theorems already
  give fiber 1 (`invCipher_cipher`, `crypt_crypt`, `roundsFrom_bijective`);
  restating as image/fiber is one-step unfolding. Thin, NO-GO.
- **BIP-39 entropy↔mnemonic fiber/image**: round trips both ways already
  recorded (`mnemonicToEntropy_entropyToMnemonic`,
  `entropyToMnemonic_of_mnemonicToEntropy`); fiber 1 / image size is
  immediate. Thin, NO-GO. (Nearest BIP-39 record:
  `ethlib-bip39-mnemonic-error-frontier-exact`.)

## 11. Risks / open items for gate

1. **Companion judgement (main risk, §7–§8):** sign-symmetry fibers exist
   in kind for X25519 public keys and ECDSA `s`. Defence: arbitrary-`pk`
   executed ECDH, full scalar field, exact fiber 2 **and** exact image
   size `(n-1)/2`, none of which is stated upstream or in any local
   submission. If gate disagrees, NO-GO final, no fallback.
2. **Image-count formalization** (§5 step 5) is the only part without a
   named EthLib lemma; it is generic finite counting but could cost more
   lines than estimated. Mitigation: conjuncts 1–2 alone already form a
   complete equivalence+fiber family; if counting blows the budget at
   build, STOP and return to gate rather than silently dropping conjunct
   3 (dropping it changes the claim gate approved).
3. **Import surface:** confirm `EthLib.Cryptography.Proofs.Secp256k1.Ecdh`
   (plus at most `EthLib.Base.Proofs.ByteOrder`) exposes every statement
   and proof name in checker image v7; in particular `Laws.y_eq_or_eq_neg`
   is reached through `Ecdsa.laws` — if that path drags in the Security
   stack, use `Fp.eq_or_eq_neg_of_mul_self` (Field.lean:212) directly on
   the curve equation instead. Either route is pinned-only.
4. **Duplicate re-check** at gate/build/packaging (§8): open PRs
   unverified live in this scout.

## 12. Verdict for gate

**GO-for-gate with one candidate:**

> On EthLib@ffee2219, for every valid nonzero secp256k1 public key, the
> executed `ecdh` map in the private key collides exactly under sign
> (`a = b ∨ a = -b` for nonzero keys), every attained 32-byte secret has
> exactly 2 private-key preimages in `Fn`, and exactly
> `(Fn.modulus - 1) / 2` distinct secrets are attainable — the
> equivalence/fiber/image exactness that SOUNDNESS L1003–L1006 does not
> state, composed from prime order, x-sign dichotomy and big-endian
> injectivity at the executed entry point.

**NO-GO for Lean until gate answers.** If gate judges this a companion of
`x25519-zero-output-iff-small-order` (public-key sign collision) or of the
ECDSA `s ↦ n - s` records, close the candidate entirely; do not build a
generator-only or equivalence-only specialization.
