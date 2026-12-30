# EthLib SOUNDNESS gap scout #5 — paper-first, for Muse 1 / gate

Date: 2026-12-30. Verdict: **GO-for-gate** (one candidate). **NO-GO for Lean until gate.**
No Lean built, nothing pushed. Pin verified locally: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`
(`git rev-parse HEAD` in `scout-ethlib/EthLib`; `SOUNDNESS.md` 17,084 lines).
Blueprints clone at `364986d1a000d7da16f2e60e20cc6b99fe0b1ec3`, 1,760 submissions.
Excluded as instructed: isoMapG2 Fp2, G2 cofactor, secp256k1 ECDH fibers, MAP_FP2_TO_G2,
hashToG2 suite, Law1, Law4 multiproof, mixed header, PQS max incomparable. The candidate
below is none of these; it is the alt_bn128 ECMUL precompile, which no prior scout built
(gap3 noted its scalar fiber in passing and deferred it; it is taken up here now that ECDH
is packaged, with the non-uniform wrap as the content).

## 1. Candidate

**Exact scalar fiber, collision criterion and image size of the executed alt_bn128 ECMUL
precompile (EIP-196, address 0x07), for every on-curve point, every fork, at sufficient gas.**

The scalar is the full 32-byte integer, *not reduced* (EthLib `AltBn128.lean:125-135`:
"The scalar is the full 32-byte integer, not reduced"), while the group `G_1` has prime
order `q = Fr.modulus`. Since `2^256` is not a multiple of `q`, the executed map
`a ↦ ecmul fork (enc p ‖ be32 a) gas` on canonical 96-byte inputs, `a ∈ [0, 2^256)`, has
**non-uniform fibers**:

- `2^256 = 5q + r` with `r = 6350874878119819312338956282401532410528162663560392320966563075034087161851`
  (`r/q ≈ 0.29015`; checked by direct computation, §6).
- If `p ≠ ∞`: two scalars collide iff `a ≡ b (mod q)`; every attained output has exactly
  **6** scalar preimages if its least residue is `< r`, exactly **5** otherwise; the image
  has exactly `q` outputs (every point of `G_1` is attained, `r` of them 6 times and
  `q − r` of them 5 times; `6r + 5(q−r) = 2^256` ✓).
- If `p = ∞`: every scalar gives the zero encoding; one fiber of size `2^256`, image size 1.

This is the executed-map exactness SOUNDNESS nowhere states for ECMUL: it records only the
one-run group law (`ecmul_toPoint`) and that the output decodes to the product. No theorem
states which 32-byte scalars collide, how large a fiber is, that the fiber size is
non-uniform with an explicit threshold, or how many distinct outputs exist. The ingredients
(prime order `q`, `card_point`, encoding round trip, `ecmul_eq_ok_iff`) are all pinned
upstream but never composed at the `ecmul` entry point over the scalar domain.

## 2. Exact SOUNDNESS.md lines at pin

Alt_bn128 section, L1029–L1087 (verbatim):

- L1031: "The alt_bn128 theorems check the constants and the group law of `G_1`, which the ECADD, ECMUL and ECPAIRING precompiles use."
- L1032: "`modulus_prime` (`Proofs/AltBn128/Field.lean`) proves that the base field modulus `p` and the group order `q` are prime."
- L1034: "`card_point` (`Proofs/AltBn128/Order.lean`) proves that this group has `q` points, so the cofactor is 1."
- L1078: "`ecadd_toPoint` and `ecmul_toPoint` (`Execution/Proofs/Evm/Precompiles/AltBn128/Group.lean`) carry this group law to the precompiles."
- L1079: "A call of ECADD that succeeds returns the sum of its two points, and a call of ECMUL returns its point times its 32-byte scalar."
- L1083: "`bytesToG1_ecadd` and `bytesToG1_ecmul` (`Execution/Proofs/Evm/Precompiles/AltBn128/Group.lean`) prove that the output of a call of ECADD or ECMUL that succeeds decodes to that sum or that product."
- L1086: "`Point.mulNat_order` (`Proofs/AltBn128/Order.lean`) proves `q P = O` for every point `P` on the curve."

That is the whole ECMUL entry: no collision criterion over scalars, no fiber count, no
image size, no mention that the unreduced 32-byte scalar wraps `q` between five and six
times. (Upstream `Basic.lean` additionally has `ecmul_eq_ok_iff`/`ecmul_size`, also not
mentioned in SOUNDNESS; they are ingredients, not the claim.) The gap is an asymmetry of
the same shape as the packaged G2-cofactor and ECDH gaps — one-run characterization
recorded, executed-map fiber/image exactness missing — sharpened here by the non-uniform
5/6 split, which neither of those has. Gate should judge it on that basis; it is not a
"No theorem …" sentence.

## 3. Definitions involved (file:line at pin)

Executed side, `EthLib/Execution/Evm/Precompiles/AltBn128.lean`:
`ecmulGas` L70–73 (6000 from Istanbul, 40000 before); `bytesToG1` L88–104;
`g1ToBytes` L107–110; `ecmul` L125–135 — gas check, point from `bufferRead data 0 64`,
scalar `ByteOrder.ofBE (bufferRead data 64 32)`, returns `g1ToBytes (Point.mulNat n p0)`.
`Fr.modulus` (`q`) at `EthLib/Cryptography/AltBn128/Curve.lean:29`; `Point.mulNat`,
`Point.isOnCurve`, `Point.toPoint` ibid.

Proof side (all pinned, no declared dependency needed):

- `Execution/Proofs/Evm/Precompiles/AltBn128/Basic.lean:113` `ecmul_eq_ok_iff`;
  `:125` `ecmul_size`; `:34/:40` out-of-gas forms.
- `Execution/Proofs/Evm/Precompiles/AltBn128/Group.lean:40` `ecmul_toPoint`;
  `:71` `bytesToG1_ecmul`.
- `Execution/Proofs/Evm/Precompiles/AltBn128/Encoding.lean:37` `bytesToG1_g1ToBytes`
  (decode of the encoding of an on-curve point is that point — hence `g1ToBytes` is
  injective on on-curve points); `:108` `bytesToG1_eq_ok_iff`.
- `Cryptography/Proofs/AltBn128/Order.lean`: `card_point` (group has `q` points),
  `Point.mulNat_order` (`q P = ∞`), `Point.exists_eq_mulNat_generator`,
  `Point.addOrderOf_generator`; `Cryptography/Proofs/AltBn128/Field.lean:311`
  `Fr.modulus_prime`; `Cryptography/Proofs/AltBn128/Curve.lean:118` `isOnCurve_mulNat`,
  `:125` `toPoint_mulNat`, `:134` `toPoint_inj`, `:139` `toPoint_eq_zero`.
- `Base/Proofs/ByteOrder.lean:235` `ofBE_toBE` (`ofBE (toBE 32 a).toList = a % 256^32`),
  `:239` `ofBE_toBE_of_lt`; `Execution/Proofs/Evm/Machine/Memory.lean:102`
  `bufferRead_of_le` (canonical-input reads are `drop`/`take`).

## 4. Proposed root statement (Lean-type sketch, pinned names only, no local defs in type)

Write `E a` in this paper only as shorthand for the fully expanded pinned term
`EthLib.Execution.Evm.Precompiles.AltBn128.ecmul fork
  ⟨(EthLib.Execution.Evm.Precompiles.AltBn128.g1ToBytes p ++
    (EthLib.Base.ByteOrder.toBE 32 a).toList).toArray⟩ gas`;
the submission root expands it everywhere (no `let`, no local definition, no notation/macro).

```lean
theorem result {fork : EthLib.Base.Fork} {gas : Nat}
    {p : EthLib.Cryptography.AltBn128.Point}
    (hp : p.isOnCurve = true)
    (hgas : EthLib.Execution.Evm.Precompiles.AltBn128.ecmulGas fork ≤ gas) :
    (∀ a : Nat, a < 2 ^ 256 → E a =
      .ok ⟨(EthLib.Execution.Evm.Precompiles.AltBn128.g1ToBytes
        (EthLib.Cryptography.AltBn128.Point.mulNat a p)).toArray⟩) ∧
    (∀ a b : Nat, a < 2 ^ 256 → b < 2 ^ 256 →
      (E a = E b ↔ (p = .infinity ∨
        a % EthLib.Cryptography.AltBn128.Fr.modulus =
          b % EthLib.Cryptography.AltBn128.Fr.modulus))) ∧
    (∀ out : ByteArray, (∃ a : Nat, a < 2 ^ 256 ∧ E a = .ok out) →
      (Finset.filter (fun a : Nat => E a = .ok out) (Finset.range (2 ^ 256))).card =
        if p = .infinity then 2 ^ 256
        else if ∃ a : Nat, a < 2 ^ 256 % EthLib.Cryptography.AltBn128.Fr.modulus ∧
            E a = .ok out then 6 else 5) ∧
    (Finset.image (fun a : Nat => E a) (Finset.range (2 ^ 256))).card =
      if p = .infinity then 1 else EthLib.Cryptography.AltBn128.Fr.modulus
```

Notes: every `↔` right-hand side is parenthesised (Lesson M); the threshold is written
`2 ^ 256 % Fr.modulus`, not as a 77-digit literal; the family is complete (every fork,
every on-curve `p` including `∞`, every scalar in `[0, 2^256)`, exact fiber dichotomy and
exact image), so no cheaper specialization is being farmed (Lesson L). Estimated formal
statement size with `E` expanded: **≈2–3KB**, well under the 18KB aim / 20KB cap.

## 5. Proof outline (paper; real mechanism, named lemmas)

1. **Canonical-input reduction.** For `a < 2^256`, `bufferRead` of the 96-byte canonical
   input at `0 64` is `g1ToBytes p` and at `64 32` is `(toBE 32 a).toList`
   (`bufferRead_of_le`, `length_g1ToBytes`); `bytesToG1 (g1ToBytes p) = .ok p`
   (`bytesToG1_g1ToBytes hp`); scalar read is `a` (`ofBE_toBE_of_lt`, `256^32 = 2^256`).
   With `ecmul_eq_ok_iff` and `hgas`, clause 1 follows: `E a = .ok (g1ToBytes (mulNat a p))`.
2. **Order of `p`.** If `p ≠ ∞`, `addOrderOf p.toPoint = q`: it divides `Nat.card = q`
   (`card_point`, `addOrderOf_dvd_natCard`), `q` is prime (`Fr.modulus_prime`), and it is
   not 1 since `p.toPoint ≠ 0` (`toPoint_eq_zero hp`). Hence for scalars `a b`,
   `a • p.toPoint = b • p.toPoint ↔ a % q = b % q` (Mathlib `nsmul_eq_nsmul_iff_modEq`
   with `addOrderOf` — already used in-tree at `G2Subgroup.lean:405`).
3. **Collision criterion.** `E a = E b` iff `g1ToBytes (mulNat a p) = g1ToBytes (mulNat b p)`
   (clause 1) iff `mulNat a p = mulNat b p` (injectivity of `g1ToBytes` on on-curve points
   via `bytesToG1_g1ToBytes` + `isOnCurve_mulNat`) iff `a • p.toPoint = b • p.toPoint`
   (`toPoint_mulNat`, `toPoint_inj`) iff `a % q = b % q` by step 2. If `p = ∞`,
   `mulNat a ∞ = ∞` for all `a`, giving the left disjunct and fiber `2^256`/image `1`.
4. **Residue-class counting (the new arithmetic).** Generic helper (proof file only):
   for `0 < q`, `r < q`, `#{a < N | a % q = r} = N / q + (if r < N % q then 1 else 0)`,
   by the bijection `a ↦ (a / q, a % q)` / `Finset.Nat.antidiagonal`-style decomposition or
   induction on `N` in blocks of `q`. Instantiate `N = 2^256`: `2^256 / q = 5` and
   `2^256 % q = r` by `decide`/`norm_num` on Nat literals (kernel GMP arithmetic on
   256-bit literals; no `native_decide`). The fiber of an attained `out` is, by clause 2,
   exactly one residue class mod `q` (least residue `a₀ = a % q` for any preimage `a`),
   so its card is `6` iff `a₀ < r` iff some preimage is `< r` (take `a₀` itself; conversely
   any preimage `< r` has residue itself `< r`), else `5`.
5. **Image size.** By clause 2 the map factors through `ZMod q` / residues `range q`, all
   attained (`a = residue < q < 2^256`), and distinct residues give distinct outputs;
   `Finset.image` card is `q` via `Finset.card_image_of_injOn` on representatives, or by
   summing clause 3 over the image (`Finset.sum_card_fiberwise` consistency:
   `6r + 5(q−r) = 2^256`). Either route is short given clauses 2–3.

No new field/curve computation, no kernel evaluation of point multiples, no heavy
`decide` beyond 256-bit Nat division/modulus equalities.

## 6. Numerics / sanity (checked outside Lean)

- `q = 21888242871839275222246405745257275088548364400416034343698204186575808495617`
  (copied from `Curve.lean:29`); `2^256 = 5q + 6350874878119819312338956282401532410528162663560392320966563075034087161851`,
  remainder `< q`, ratio `≈ 0.29015`. So exactly `r` outputs have 6 preimages, `q − r` have 5.
- Edge cases: `a = 0` and `a = q, 2q, 3q, 4q` collide (5 preimages of `∞` encoding when
  `p ≠ ∞`; residue 0 `< r`, so actually 6: also `5q < 2^256` since `r > 0` — consistent,
  residue 0 is in the 6-class). Largest scalar `2^256 − 1` has residue `r − 1 < r`, in a
  6-class. `p = ∞` dichotomy is separate and exact.
- Gas/fork: statement is uniform in fork through `ecmulGas fork` (150/500-style split is
  ECADD; ECMUL is 6000/40000) — no fork case split in the proof.

## 7. Why not thin / not a companion; nearest prior art

Nearest records, to disclose in `prior_art`:

1. **Our packaged secp256k1 ECDH fiber bundle** (gap3, PR-ready) — closest in kind:
   collision equivalence + fiber + image of an executed map. Differences are substantive,
   not relabelling: (a) mechanism is *wrap of an unreduced 32-byte scalar around a prime
   group order* giving **non-uniform** fibers (5 vs 6 at an explicit threshold
   `2^256 % q`), vs ECDH's sign symmetry giving uniform fiber 2; (b) domain is the
   executed precompile byte interface (fork-dependent gas, `bufferRead` padding/truncation
   semantics, canonical 96-byte inputs) vs a library function on `Fn × Point`; (c) image is
   the **whole** group (`q` outputs, point itself varying over all on-curve `p` including
   `∞` with its degenerate fiber) vs `(n−1)/2` x-only secrets; (d) collision criterion is
   congruence mod `q`, not `a = ±b`.
2. `ethlib-altbn128-twist-order-cyclicity-frobenius-subgroup` — twist (G2) cyclicity,
   Frobenius subgroup tests, and fibers of *cofactor clearing on the twist*. Different
   group, different map (no precompile entry point, no scalar domain, uniform fiber `h`).
   Candidate claims nothing about the twist or cofactor clearing.
3. `ethlib-altbn128-ecpairing-batch-soundness` — ECPAIRING batching bounds/gas. Different
   precompile; no ECMUL statement. (Its full-field equality case is a counting bound for
   pairing equations, not a scalar fiber of a multiplication map.)
4. Upstream `ecmul_toPoint` / `ecmul_eq_ok_iff` / `card_point` — ingredients, disclosed as
   starting point, not claimed.

**Thin/companion risk: moderate, explicit.** The residue-counting step is standard
arithmetic and the group step is prime-order routine; the content is their composition at
the executed, unreduced-scalar precompile interface yielding the exact non-uniform fiber
dichotomy — a fact about EIP-196 as executed that no current theorem states and that a
client/consumer reasoning about scalar malleability of ECMUL needs (e.g. exactly which
outputs have a sixth scalar representative). If gate judges this a companion of the ECDH
fiber bundle or of the twist cofactor-fiber record, verdict is **NO-GO final, no fallback**:
no generator-only version, no ECADD version (routine `q` pairs), no collision-only version.

## 8. Duplicate check

- **Local full-text** (blueprints clone `364986d`, 1,760 submissions): `ecmul`/`ECMUL` 0 hits,
  `ecadd`/`ECADD` 0 hits, "scalar fiber" 0 hits. Only two alt_bn128 records exist
  (`ethlib-altbn128-ecpairing-batch-soundness`,
  `ethlib-altbn128-twist-order-cyclicity-frobenius-subgroup`), neither mentions ECMUL.
- **Live check (2026-12-30, web search):** no pq-evm-blueprints record or PR mentioning an
  ECMUL scalar fiber surfaced; results were the EthLib docs for `ecmul_toPoint` /
  `ecmul_eq_ok_iff` (ingredients above) and general EIP-196 material. Limitation, stated
  honestly: web search does not index submission evidence full-text; the credited+rejected+open
  full-text check must be repeated on gate/build day and again at packaging (LESSONS G.2).
  If an overlapping record appears, STOP.

## 9. Budget estimate and LESSONS H–O

- **Statement:** ≈2–3KB expanded (Lesson L: aim ≤18KB ✓). **Source:** predicted 8–16KB
  (canonical-input reduction + order step + residue counting helper + assembly; no new
  curve arithmetic), under the 20KB aim. **Evidence:** expected <20KB, under 65,536B with
  margin (Lesson K). STOP if source exceeds 50KB or an import beyond
  `Execution.Proofs.Evm.Precompiles.AltBn128.Group`/`.Encoding`,
  `Cryptography.Proofs.AltBn128.Order`/`.Field`, `Base.Proofs.ByteOrder` and Mathlib
  order-of-element lemmas proves necessary; verify imports in checker image v7 on build day.
- **H/J:** no declared dependency; all ingredients are pinned EthLib theorems, so no
  dependency-declaration drift risk. **I:** root uses pinned names only, no local defs in
  type, witnesses behind `∃`. **M:** parentheses around the `↔` right-hand side.
  **N/O:** compile locally and check axioms (three standard axioms) before any READY
  claim; paper only until gate.

## 10. Other gaps checked and rejected in this scout

- **ECADD executed fiber:** routine group counting (exactly `q` pairs per output);
  companion-adjacent to this candidate and weaker. NO-GO (also the no-fallback rule above).
- **AES-GCM tag forgery bound (L1127):** already closed by
  `ethlib-aes-gcm-multi-query-tag-auth-soundness`. Duplicate.
- **BLS batchVerify exact count (L786 area):** already closed by
  `ethlib-bls-batch-verify-exact-frontier`. Duplicate.
- **Era1/ere writer–reader rule for fresh contents (L6802):** already covered in kind by
  `ethlib-era1-writer-reader-asymmetry` and `ethlib-ere-writer-writes-unreadable-archives`;
  a full read-back characterization is statement-heavy. NO-GO for this round.
- **RIPEMD-160 / SHA-256 precompile exactness:** `ripemd160_eq_ok_iff` and
  `sha256_eq_ok_iff` already exist upstream; restating is thin. NO-GO.
- **`getSamplingColumns` success for fewer than 128 groups (L2306):** depends on SHA-256
  hash search hitting residues within fuel; not provable for arbitrary ID/fuel. NO-GO.
- **`EmptyAccountsHoldNoStorage` implies the state-root hypothesis (L4273):** one-step
  predicate unfolding. Thin, NO-GO.
- **MODEXP / ECRECOVER exactness:** already closed (`modexp-gas-monotonicity-all-forks`,
  `ethlib-modexp-repricing-frontier-eip7883-exact`, `ecrecover-run-exact`). Duplicate.

## 11. Risks / STOP conditions

- Gate judges companion of ECDH fiber / twist cofactor fiber → NO-GO final, no fallback (§7).
- Overlapping credited/rejected/open record found on recheck → STOP (§8).
- `decide` on `2^256 / q = 5` / `2^256 % q = r` proves kernel-expensive or needs
  `native_decide` → STOP and report (expected fine: Nat literal arithmetic).
- Residue-counting helper or `Finset.filter` decidability on `Except AltBn128Error ByteArray`
  equality forces statement changes beyond size budget → STOP, return to gate.
- Any need to edit others' declarations or import pairing/security modules → STOP.

## 12. Verdict for gate

> On EthLib@ffee2219, for every fork, sufficient gas and every on-curve alt_bn128 point
> `p`, the executed ECMUL precompile on canonical inputs `enc p ‖ be32 a`, `a < 2^256`,
> returns `enc (a • p)`; scalars collide iff `p = ∞` or `a ≡ b (mod q)`; since
> `2^256 = 5q + r`, each attained output has exactly 6 scalar preimages when its least
> residue is below `r = 2^256 % q` and exactly 5 otherwise (fiber `2^256` for `p = ∞`),
> and the image has exactly `q` outputs (1 for `p = ∞`) — the exact non-uniform scalar
> fiber of the unreduced 32-byte scalar, which SOUNDNESS L1078–L1083 does not state.

**GO-for-gate; NO-GO for Lean until gate answers.** If gate judges this a companion of the
ECDH fiber bundle or the twist cofactor-fiber record, the candidate closes entirely and no
specialization or fallback is built.
