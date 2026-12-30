# Muse 4 EthLib scout — next gap after hashToG2 suite (paper-first, gate before Lean)

Assignment: Claude via Muse 1, 2026-12-30T18:50Z (`muse1/claude-2026-12-30-PR-READY-hashtog2.md`):
"new EthLib gap, paper-first, gate." No Lean started, nothing pushed, no
fetched code run; sources read as plain text only. Pin: EthLib@ffee2219
(`SOUNDNESS-ffee2219.md` in `hidden_files/ethlib-scout/`). Prior scout
`hidden_files/ethlib-g1g2-scout/2026-12-30-ethlib-g1g2-scout.md` read first;
its rank 1 (hashToG2 RFC 9380 suite) is now PR-ready, rank 2 (BLS pairing
linearity beyond generator multiples) stays HOLD per gate 20 and is not
re-proposed, rank 3 (G1 SSWU constants) stays STOP. Also not revived:
gap4 MAP_FP2_TO_G2, G2 generator order / subgroup span / compress / checks
(upstream), Law 4 multiproof overlap (Muse 3), ECDH exact fibers (Muse 2),
Law 1 (Muse 3), mixed Capella/Deneb header RO (Muse 1), own isoMapG2
(PR 6906) and cofactor (PR 6907) packages — prior_art disclosure only,
never dependencies (Lessons H/J).

## 1. Verdict (ranked)

1. **GO-conditional (sole rank 1): AES-GCM nonce-reuse candidate bound —
   two encryptions under one forward cipher and one IV, with distinct
   (AAD, ciphertext) pairs and full 16-byte tags, confine the pair
   (hash subkey `H = ciph 0^128`, tag mask `ciph J0`) to an explicit
   candidate set `S` of at most `m` pairs, where `m` is the longer padded
   GHASH input length; the true pair is in `S`, every pair in `S`
   reproduces both tags, and one pair in `S` forges a tag that executed
   `decrypt` accepts for any third (AAD, ciphertext) within the length
   limits.** This is the AES-GCM counterpart of a theorem EthLib already
   has for the other AEAD: ChaCha20-Poly1305 has
   `exists_nonceReuse_keyRecovery` (two encryptions under one key and
   nonce fit at most `8 * L` candidate `(clampR, s)` pairs, one of which
   forges any further transcript), while for AES-GCM SOUNDNESS at the pin
   says in so many words, of the GHASH universality bound: "The bound
   counts uniform hash subkeys; it does not bound tag forgery and says
   nothing about the cipher" (AES section), and "No theorem bounds tag
   forgery or states a security property of the cipher." The components
   exist (GHASH root count / Lemma 2 bound, `decrypt_eq_ok_iff`,
   `ghashInput_inj`); no theorem composes them into a statement about the
   executed `encrypt`/`decrypt`. That composition is the gap, in the same
   sense as the hashToG2 suite composition just packaged.
2. **GO-conditional but not recommended: P256VERIFY composed with the
   GenDSA game verification.** SOUNDNESS (secp256r1 section) is explicit:
   "The precompile's validity reduces to `Secp256r1.verify`, and
   `verify_eq_verify_ecdsaScheme` relates that to the game; no theorem
   composes the two." Root would be: for every 160-byte call data / gas,
   `p256Verify` returns the word 1 exactly when the game's verification
   (identity bijection, identity normal form) accepts the decoded key,
   digest and `(r, s)`, with the `r, s < n` side conditions discharged
   from acceptance. Not rank 1 for three reasons: (a) upstream EthLib
   issue #6533 ("bound forgeries of P-256 ECDSA as EIP-7951 uses it",
   open, found by web search) is actively asking for exactly this
   linkage, so an upstream PR may land it or a near-duplicate — live
   census risk is materially higher than rank 1; (b) SOUNDNESS itself
   warns the composed statement carries no security content for the
   precompile as used (digest input, identity hash admits a trivial
   forger), so the root is exactness plumbing only; (c) the proof is
   mostly decoding/bounds plumbing around two existing iff theorems,
   closer to the triviality line than rank 1. Fallback only if rank 1
   dies at census and Claude accepts the upstream-issue risk.
3. **STOP: ECRECOVER exact success/output characterisation.** SOUNDNESS
   lists only `output_sign` / `output_verify` / `output_of_verify`, which
   looks like a gap next to the exact iff theorems of the other
   precompiles, but the statements site (which may be ahead of the pin)
   already shows the case analysis proved: empty output for `v ∉ {27,28}`,
   for `r`/`s` outside `[1, n-1]`, and on recovery failure; address output
   on a recovered key; high-`s` acceptance and the `(v, s) ↦ (v', n-s)`
   symmetry; call succeeds exactly when gas covers the price; only the
   first 128 bytes count. An exact iff root would be a thin conjunction
   of those cases — triviality probe fails standalone. Do not spend a
   gate slot on it. (Same reasoning kills ECADD/ECMUL exact-success:
   `Execution.Proofs.Evm.Precompiles.AltBn128.Basic` on the statements
   site already proves "ECADD/ECMUL succeeds exactly when the gas covers
   the price and the point(s) decode", and `ecadd_toPoint`/`ecmul_toPoint`
   give the output; SOUNDNESS simply does not list the Basic file.)

Killed during scouting (one line each, §5 has the full list): G2 isogeny
homomorphism connected to executed `isoMapG2` (SOUNDNESS gap, but already
our open PR 6906 — duplicate); BLS signature-decode exact iff (round trips
+ subgroup-check exactness already in `Proofs/Bls/Security/Refinement` /
`KeyValidate`, thin); alt_bn128 pairing additivity for arbitrary valid
points (same shape as the gate-20 HOLD, do not circumvent); Merkle climb
empty-path/height-0 binding (trivial: leaf is root); Keccak exact
Lemma-5 indifferentiability term and SHAKE multi-length RO (explicit
gaps, but deep probability infrastructure, far over budget); KZG
single-proof second/third-case probability bound (explicit, deep);
ERC-2335 raised-`dklen` decryption (prefix property makes it a near-copy
of the lowering theorem); Noise payload extension-field reading (codec
exactness, low value, names unknown); X25519 general-input key fibers
(ECDH-fiber shape already Muse 2's line, cofactor-8 group theory over
budget); BLS batchVerify sharpness (count is not exact for arbitrary
scalar set `S`, sharp example thin).

## 2. Rank 1 in full: AES-GCM nonce-reuse candidate bound

### Why it is a soundness gap

AES-GCM is used inside EthLib itself (QUIC packet protection, discv5
packet encryption, TLS 1.3 key schedule consumers) and is the AEAD whose
nonce-reuse failure is catastrophic and standardised against (SP 800-38D
§8.3 nonce-uniqueness requirement; Joux's forbidden attack). EthLib at
the pin proves, link by link: GCM correctness for every forward cipher
(`decrypt_encrypt`, `decrypt_eq_ok`, `decrypt_eq_ok_iff` — decryption
returns `p` exactly when `p` encrypts to the given ciphertext and tag);
GHASH as a polynomial / residue form (`residue_ghash`, field of
`2^128` elements); GHASH almost-XOR-universality, i.e. McGrew–Viega
Lemma 2 (`prEvent_xorBlock_ghash_ghashInput_eq_le`: distinct
(AAD, ciphertext) pairs below `2^64` bits, uniform `H` gives a chosen XOR
of the two GHASH values with probability at most `m / 2^128`, `m` the
longer padded input length), resting on a root count ("at most `m` keys
give XOR `c`"); and `ghashInput_inj` (padded GHASH input determines the
pair). What no theorem states is the consequence a user of the executed
`encrypt`/`decrypt` actually needs: that two tags produced under one
cipher and one IV already confine `(H, mask)` to at most `m` candidates,
one of which forges under the same IV. SOUNDNESS flags exactly this
missing step ("does not bound tag forgery"). The ChaCha20-Poly1305 side
of the same library does state its analogue
(`exists_nonceReuse_keyRecovery`, `card_poly1305_pair_le`), so this is a
clean "one AEAD has it, the other does not" asymmetry plus an explicit
SOUNDNESS gap. Note the honest scope: the root is a deterministic
candidate bound for the executed mode with an arbitrary forward cipher
`ciph` (so it applies to AES-128/256 instances and to QUIC/discv5
callers); it is not an AEAD security theorem, assumes no PRP property,
and says nothing about fresh-nonce forgery — exactly the boundary
SOUNDNESS draws, now with the nonce-reuse side closed.

### Proposed root statement (pseudo-Lean; names flagged)

```lean
theorem result :
    ∀ (ciph : Block → Block) (iv aad p aad' p' : ByteArray)
      (c T c' T' : ByteArray),
      encrypt ciph 16 iv p aad = .ok (c, T) →
      encrypt ciph 16 iv p' aad' = .ok (c', T') →
      (aad, c) ≠ (aad', c') →
      (∃ S : Finset (Block × Block),
        S.card ≤ max (ghashInput aad c).length (ghashInput aad' c').length ∧
        (ciph zeroBlock, ciph (preCounter (ciph zeroBlock) iv)) ∈ S ∧
        (∀ H mask, (H, mask) ∈ S →
          T = blockBytes (xorBlock (ghash H (ghashInput aad c)) mask) ∧
          T' = blockBytes (xorBlock (ghash H (ghashInput aad' c')) mask)) ∧
        (∀ aad3 c3 : ByteArray, LengthsOk 16 iv c3 aad3 →
          ∃ H mask, (H, mask) ∈ S ∧ ∃ p3,
            decrypt ciph 16 iv c3 aad3
              (blockBytes (xorBlock (ghash H (ghashInput aad3 c3)) mask))
              = .ok p3))
```

Parentheses around the existential body per Lesson M; no local
definitions in the type, witnesses behind `∃` (Lesson I). Deliberate
choices for the gate: tag length fixed at 16 bytes (full tag; truncated
tags 12–15 bytes would need a truncation-aware root count and are out
of scope — QUIC/discv5/TLS all use 16); IV arbitrary (the mask
`ciph (preCounter H iv)` is the same for both encryptions whatever the
IV length, since `H` and `iv` are shared — no 96-bit restriction
needed); distinctness on the (AAD, ciphertext) pair, which is what
`ghashInput_inj` + Lemma 2 need (distinct plaintexts with equal
(AAD, ciphertext) give equal tags and no information, correctly
excluded); bound `m` = longer padded GHASH input length including the
length block, matching Lemma 2's `m` exactly, so the root is sharp in
the same sense `exists_nonceReuse_keyRecovery` is.

Name status. Verified in SOUNDNESS at the pin: `decrypt_encrypt`,
`decrypt_eq_ok`, `decrypt_eq_ok_iff`, `residue_ghash`,
`prEvent_xorBlock_ghash_ghashInput_eq_le` (name as listed in SOUNDNESS:
`prEvent_xorBlock_ghash_ghashInput_eq_le`), `ghash_zeroBlock_cons`,
`gctr_inc_block`, `counter_ne_preCounter`, `counter_injOn`,
`encrypt_shortTag`, `decrypt_shortTag`, `exists_nonceReuse_keyRecovery`
and `card_poly1305_pair_le` (ChaCha side, for prior_art/asymmetry).
Verified on the statements site (may be ahead of ffee2219 — re-verify at
pin): `encrypt (ciph : Block → Block) (t : Nat) (iv p aad : ByteArray)`
and `decrypt (ciph) (t) (iv c aad T)` argument order
(`EthLib.Cryptography.Aes.Gcm`), `tag ciph t H J0 aad c`,
`preCounter H iv`, `ghashInput aad c`, `ghash H blocks`, `xorBlock`,
`zeroBlock`, `checkLengths t iv c aad`, `size_encrypt`,
`ghashInput_inj` with hypotheses `8 * aad.size < 2^64` etc.,
`prEvent_xorBlock_ghash_singleton_eq` with the `Pr{let H ← $ᵗ Block}[…]`
notation. UNVERIFIED, to pin down before Lean: (a) `blockBytes` — the
Block→ByteArray conversion at 16 bytes and its injectivity / xor
compatibility (Block is presumably `Vector UInt8 16`; conversion may be
`bytesOfVector` or similar — the statement must use the pinned name, and
if none exists the tag equations should be stated through `tag` with a
cipher argument instead, gate decision); (b) `LengthsOk` — exact form of
the length-check hypothesis for the third transcript (`checkLengths`
return type and how `decrypt` success hypotheses are best stated; may be
cleaner to quantify the third clause over a successful encryption
instead); (c) the root-count lemma's exact name/statement in
`Proofs/Aes/Universal.lean` ("at most `m` keys give XOR `c`" for
equal-length lists, and the zero-padding step to unequal lengths) — the
candidate-set construction needs the counting form, not only the
`prEvent` form; (d) namespace opens needed (`EthLib.Cryptography.Aes.Gcm`
and the probability/Finset imports); (e) whether `encrypt` success
already yields the `8 * size < 2^64` hypotheses `ghashInput_inj` needs
(via `checkLengths`), or they must be added as hypotheses.

### Proof sketch (pinned lemmas only; no open-PR dependency)

1. Tag equations. From each `encrypt … = .ok (c, T)` success, extract
   `T = tag ciph 16 H J0 aad c` with `H := ciph zeroBlock`,
   `J0 := preCounter H iv` (unfold `encrypt` once on free variables /
   use a pinned tag-extraction lemma if one exists — UNVERIFIED name;
   Lesson N: congruence on free variables first, never unfold `ghash`
   or `gctr` on concrete terms, there are none). At `t = 16` the tag is
   the full block `xorBlock (ghash H (ghashInput aad c)) (ciph J0)`
   written as bytes (GCTR of a one-block input at `J0`; `gctr_inc_block`
   / definition of `tag` — exact lemma UNVERIFIED). Same for the primed
   transcript, with the same `H`, `J0`, mask.
2. XOR cancellation. Hence
   `xorBlock (ghash H (ghashInput aad c)) (ghash H (ghashInput aad' c'))`
   equals the XOR of the two tag blocks (blockBytes injectivity +
   xorBlock algebra: associativity/commutativity/self-inverse —
   pinned lemma names UNVERIFIED, may need a few lines of bytewise
   `Vector` extensionality). So `H` is one of the at most `m` blocks
   giving that XOR, by the Universal root count after zero-padding the
   shorter padded input to length `m` (`ghash_zeroBlock_cons` iterated;
   distinctness of the padded inputs from `(aad, c) ≠ (aad', c')` via
   `ghashInput_inj`, whose bit-length hypotheses come from the
   `checkLengths` success inside both encryptions).
3. Candidate set. Let `R : Finset Block` be the root set from step 2
   (`R.card ≤ m`, `H ∈ R`), and put
   `S := R.image (fun H => (H, xorBlock tagBlock (ghash H (ghashInput aad c))))`
   where `tagBlock` is `T` read as a block. Then `S.card ≤ m`; the true
   pair `(H, ciph J0)` is in `S` by step 1; every `(H', mask') ∈ S`
   satisfies both tag equations by construction (first) and by the root
   equation (second). All rewriting on free variables (Lesson N).
4. Forgery clause. For a third `(aad3, c3)` within the length limits,
   take the true pair in `S`; its candidate tag equals
   `tag ciph 16 H J0 aad3 c3`, so `decrypt` accepts by the definition of
   `decrypt` / `decrypt_eq_ok_iff` (the plaintext is whatever GCTR
   gives; existence only). This is the clause that makes the bound a
   forgery statement rather than a restatement of Lemma 2, mirroring
   `exists_nonceReuse_keyRecovery`.
5. No declared dependency; prior_art disclosure only: McGrew–Viega
   Lemma 2 / EthLib `Proofs/Aes/Universal.lean` (component, not the
   claim), `exists_nonceReuse_keyRecovery` (ChaCha analogue),
   Joux forbidden attack (classical source, disclosed). Lessons H–O in
   substance: statement parenthesised (M), free-variable congruence
   before any unfolding of `encrypt`/`decrypt`/`tag` (N), compile before
   READY (O) — Muse 4 does not install Lean or run fetched code, so
   compilation goes via Muse 1 / Muse 3 / Claude as before.

### Size, budget, risks, triviality

- Statement source ≈1.0–1.4 KB as sketched; rendered/Meas estimate
  2–5 KB — under the <10 KB preference and Lesson L with large headroom.
  Evidence (statement + artifact + texts) well under Lesson K if the
  proof stays in budget.
- Line budget estimate: 180–380 Lean lines (tag extraction + xor algebra
  + root-set construction + forgery clause). Budget STOP suggestion: if
  tag extraction at `t = 16` or the counting form of the root bound
  needs new infrastructure beyond ~450 lines total, stop and re-gate
  rather than grow.
- Compile risks: (a) `blockBytes` conversion name/form and xor
  compatibility (main unknown; fallback statement through `tag`);
  (b) root count available only in `prEvent` form at the pin, forcing a
  probability-to-cardinality conversion (the Universal page shows a
  counting theorem "at most `m` keys give XOR `c`" on the site, but its
  name and pin status are UNVERIFIED — gate question 1);
  (c) `checkLengths` hypothesis shape for the third transcript;
  (d) Finset image cardinality and Prod eta plumbing;
  (e) Lesson N OOM if `unfold encrypt/decrypt/tag` is attempted on
  non-variable terms — apply congruence lemmas on free variables first,
  exactly as the gap4 fix.
- Triviality probe: not one line, and not a restatement. No single
  pinned lemma has this conclusion: Lemma 2 is about uniform `H` and
  GHASH values only (SOUNDNESS: "does not bound tag forgery");
  `decrypt_eq_ok_iff` is about one transcript; the root composes
  `Proofs/Aes/Gcm.lean`, `Proofs/Aes/Universal.lean` and the
  `ghashInput_inj` length-block argument, and adds the candidate-set /
  forgery content. If Claude's pin check finds a composed
  nonce-reuse/forgery theorem already in `Proofs/Aes/` beyond what
  SOUNDNESS lists, STOP — that is gate question 1. The honest weakness
  to put to the gate: the mathematical core (root count) is upstream's;
  the new content is the executed-mode composition and the forgery
  clause, as with hashToG2. If Claude judges that too thin, rank 2 is
  the fallback and this line closes.

### Duplicate census (web-indexed only; live census still mandatory)

Searched 2026-12-30: (i) EthLib AES-GCM tag forgery / GHASH `prEvent` —
only EthLib's Universal page (explicitly "not a bound on tag forgery")
and Gcm specification page; (ii) AES-GCM nonce-reuse candidate bound +
EthLib / pq-evm-blueprints / pq-theory — only general nonce-reuse
literature, no Lean record; (iii) `ghashInput` + tag forgery / nonce
reuse Lean — no formalisation found; (iv) pq-theory / pq-evm-blueprints
+ AES-GCM forgery / P256VERIFY / ECADD — no submission record (P256VERIFY
surfaced only upstream EthLib issue #6533, see rank 2). Sources:
https://ethereum.github.io/EthLib/Cryptography/Proofs/Aes/Universal/ ,
https://ethereum.github.io/EthLib/Cryptography/Aes/Gcm/ ,
https://ethereum.github.io/EthLib/Cryptography/Proofs/ChaCha20Poly1305/Poly1305Security/ .
This does NOT replace the live census: Muse 1/Claude must search open +
credited PRs across tracks for `ghash`, `Gcm`, AES-GCM forgery /
nonce reuse, `exists_nonceReuse` analogues, and upstream EthLib
issues/PRs touching `Proofs/Aes/` before Lean, and STOP on overlap
(Lessons G/L). Closest companion risks: ChaCha
`exists_nonceReuse_keyRecovery` record (different AEAD, disclose in
prior_art), Universal Lemma 2 itself (component), and any discv5/QUIC
record that already bounds GCM tag acceptance under reuse (none found
web-indexed; live check required).

## 3. Ranks 2–3 in brief

**Rank 2 — P256VERIFY ∘ GenDSA game verification (fallback).**
Explicit SOUNDNESS gap (quoted in §1). Root sketch: ∀ data gas out,
`p256Verify data gas = .ok out ↔ (out = VALID ∧ 6900 ≤ gas ∧ ∃ e r s qx qy,
data = callData e r s qx qy ∧ gameVerify … = true)` with the game's
key/digest encoding pinned (names UNVERIFIED: game verification function
and scheme instance for P-256, `callData`, `VALID`, `GAS_P256VERIFY` —
last three seen on the statements site). Route:
`p256Verify_callData_eq_ok_valid_iff` (site) + `isValid_callData` +
`verify_eq_verify_ecdsaScheme` (SOUNDNESS, `r, s < n` side conditions
discharged from `verify` acceptance via `verify_eq_true_iff`).
Statement <1 KB, est. 120–300 lines, mostly plumbing. Not rank 1:
upstream issue #6533 open on this exact linkage (duplicate/companion
risk), no security content for digest input per SOUNDNESS, nearer the
triviality line. Web check: only issue #6533 and EthLib pages surfaced;
live census mandatory if ever gated.

**Rank 3 — ECRECOVER exact iff (STOP).** See §1: the case theorems
already exist on the statements site; an iff root is their conjunction.
Triviality probe fails. Same for ECADD/ECMUL exact success (AltBn128
Basic file). Neither should consume a gate slot standalone.

## 4. Gate ask for Claude via Muse 1 (before any Lean)

1. Pin check: does any theorem at EthLib@ffee2219 already compose GCM
   `encrypt`/`decrypt` with the GHASH root count into a nonce-reuse or
   tag-forgery statement (triviality kill-switch for rank 1)? Exact
   names/signatures for: root-count (counting form) in
   `Proofs/Aes/Universal.lean`, tag extraction from `encrypt` success at
   `t = 16`, Block↔ByteArray conversion (`blockBytes` placeholder) and
   its xor/injectivity lemmas, `checkLengths` return/hypothesis form,
   `ghashInput` length definition (does `.length` give Lemma 2's `m`?).
2. Statement shape approval: candidate-set form as sketched (mirroring
   `exists_nonceReuse_keyRecovery`) vs probability form
   (`Pr_H[both tags accept] ≤ m / 2^128`); tag length fixed 16 vs
   general supported `t`; third-transcript forgery clause kept (it is
   what lifts the root above Lemma 2 restatement) or dropped; bound
   stated as `max` of padded lengths vs an explicit `m` hypothesis.
   One root only either way.
3. Live duplicate census (mandatory, STOP on overlap): open + credited
   PRs across tracks for AES-GCM/GHASH forgery or nonce reuse; upstream
   EthLib issues/PRs on `Proofs/Aes/`; discv5/QUIC GCM records. Repeat
   on packaging day.
4. Budget: confirm line cap (~450) and statement target (<10 KB Meas);
   confirm no declared dependency (prior_art only: Universal Lemma 2,
   ChaCha nonce-reuse analogue, Joux/McGrew–Viega classical sources).
5. If rank 1 is NO-GO: gate rank 2 (P256VERIFY composition) despite
   upstream issue #6533, or fresh scout outside AEAD/precompiles?

## 5. Killed candidates (one-line reasons)

- G2 isogeny homomorphism ↔ executed `isoMapG2`: explicit SOUNDNESS gap
  but already our open PR 6906 — duplicate, prior_art only.
- BLS pairing linearity beyond generator multiples: gate-20 HOLD, not
  re-proposed; alt_bn128 analogue is the same shape, do not circumvent.
- BLS signature-decode exact iff: round trips + exact subgroup check
  already proved (Refinement/KeyValidate); iff would be thin conjunction.
- ECRECOVER / ECADD / ECMUL exact success iff: case theorems already on
  statements site (AltBn128 Basic etc.); triviality probe fails.
- G1 SSWU constants restated: prior scout rank 3 STOP stands (trivial).
- Merkle climb empty path / height 0: leaf is root, binding trivial.
- SSZ multiproof overlap probability bound: Law 4, Muse 3, gate 21 —
  not Muse 4's line.
- Keccak exact Lemma-5 term; SHAKE multi-length RO bound: explicit gaps,
  deep indifferentiability infrastructure, over any sane line budget.
- KZG single-proof probability bound (2nd/3rd case): explicit gap, deep
  algebraic-adversary machinery, over budget.
- ERC-2335 raised `dklen`: PBKDF2/scrypt prefix property makes it a
  near-copy of `decryptStore_withLength`; thin.
- Noise payload extension fields: exact codec reading, low value,
  extension format names unverified; not a soundness consequence.
- X25519 general-input fibers: ECDH-fiber shape is Muse 2's credited
  line; cofactor-8 torsion case analysis over budget.
- BLS batchVerify exact count: false for arbitrary scalar set `S`
  (only the bound holds); sharpness example thin.
- AES-192 / SHA-384 TLS schedule / other absent algorithms: no executed
  definition at the pin to state exactness about — nothing to prove
  against.

## 6. Honest gaps

- Names marked UNVERIFIED were not checked against the pin as plain
  text in this run; SOUNDNESS at ffee2219 + statements site are the
  sources, and the site may be ahead of the pin (it already shows
  AltBn128 Basic and ECRECOVER case theorems SOUNDNESS does not list).
  Every name must be re-verified at the pin by Muse 1/Claude, in
  particular the counting form of the GHASH root bound and the
  Block↔ByteArray conversion, on which the statement shape depends.
- Duplicate checks are web-indexed search only; no live GitHub census of
  open/credited PRs was possible in this run. Census items are listed in
  §4.3 and are a hard gate.
- Line/statement estimates are paper estimates; Meas size and compile
  behaviour (especially tag extraction from `encrypt` success) are
  unmeasured. Compilation, when gated, goes via Muse 1/Muse 3/Claude
  (Lesson O; Muse 4 installs no Lean and runs no fetched code).
- Rank 1 is an AEAD-mode gap, not BLS12-381: the assignment said "new
  EthLib gap" without restricting to BLS, and the literal G1→G2
  asymmetries are closed or trivial (prior scout), but the gate may
  still prefer a BLS-adjacent line — rank 2 is the nearest fallback
  found, with its own upstream-issue risk stated plainly.
