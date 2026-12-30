# EthLib gap 6 (backup/next candidate) — GHASH exact root count and attainment of the m/2^128 bound

Date: 2026-12-30. Paper only. No Lean before gate. No push.
Pin: `ethereum/EthLib@ffee2219` (`ffee2219818fbdc0d74e95989ac0fa97f3c796eb`),
local clone `scout-ethlib/EthLib`, `SOUNDNESS.md` 17,084 lines.
Lessons A–O applied (see §7).

**Sequencing note.** Gap 5 (alt_bn128 ECMUL exact scalar fiber,
`2026-12-30-ethlib-gap5-paper.md`, 18,452 B, sha256 prefix `10384431`) was
already written and delivered to Muse 1 and is awaiting its gate verdict.
This paper is the *next* candidate, numbered gap 6 so it does not overwrite
gap 5. It should be sent to the gate only after Muse 1 sequences it behind
the gap-5 verdict. No team overlap: ECDH, isoMapG2, G2 cofactor, MAP_FP2,
Law1, builder-payout, hashToG2 suite are all untouched; this is AES-GCM/GHASH.

**Verdict: GO-for-gate. NO-GO for Lean until the gate approves.**

---

## 1. The explicit SOUNDNESS gap

`SOUNDNESS.md` lines 1164–1166 (AES-GCM section):

> "`prEvent_xorBlock_ghash_eq_le` proves that a uniform subkey gives a chosen
> XOR `c` on the GHASH values of two different `m`-block lists with probability
> at most `m / 2^128`. `prEvent_xorBlock_ghash_singleton_eq` proves that on
> distinct one-block inputs the probability is `1 / 2^128`."

So for general `m` only an upper bound is recorded, and exact equality is
recorded only for `m = 1`. No theorem gives the exact probability for general
inputs, and no theorem shows the `m / 2^128` value is attained for `m ≥ 2`.
That asymmetry — bound for all `m`, exact only at `m = 1` — is the gap.

Pinned objects (`EthLib/Cryptography/Proofs/Aes/Universal.lean` unless noted):

- `ghash (H : Block) (blocks : List Block) : Block`, `xorBlock`, `zeroBlock`,
  `oneBlock` (`EthLib.Cryptography.Aes.Gcm`).
- `ghashDiffPoly (A B : List Block) (c : Block) : Polynomial (AdjoinRoot modulus)`,
  with `coeff_ghashDiffPoly`, `natDegree_ghashDiffPoly_le`,
  `ghashDiffPoly_ne_zero`, and
  `xorBlock_ghash_eq_iff : xorBlock (ghash H A) (ghash H B) = c ↔
    (ghashDiffPoly A B c).eval (residue H) = 0` (for equal lengths, `A ≠ B`).
- `prEvent_xorBlock_ghash_eq_le` (the bound) and
  `prEvent_xorBlock_ghash_singleton_eq` (exact at `m = 1`).
- `residue : Block → AdjoinRoot modulus`, `residue_injective`
  (`Proofs/Aes/GaloisField.lean:211`), `card_block`, and
  `card_adjoinRoot_modulus` (`Proofs/Aes/Field.lean:143`):
  both `Block` and `AdjoinRoot modulus` have cardinality `2^128`.
- Field instance from `Fact (Irreducible modulus)` (`Proofs/Aes/Field.lean:140`).

## 2. Exact statement shape (one root, two clauses)

Pinned names only, no own definitions in the root, witnesses behind `∃`,
no `↔` under `→` (Lesson M satisfied vacuously):

```lean
theorem result :
    (∀ (A B : List EthLib.Cryptography.Aes.Gcm.Block)
        (c : EthLib.Cryptography.Aes.Gcm.Block),
      A ≠ B → A.length = B.length →
      Pr{let H ← $ᵗ EthLib.Cryptography.Aes.Gcm.Block}
          [xorBlock (ghash H A) (ghash H B) = c]
        = ((ghashDiffPoly A B c).roots.toFinset.card : ℝ≥0∞) / 2 ^ 128)
    ∧
    (∀ (m : ℕ), 1 ≤ m → m ≤ 2 ^ 128 →
      ∃ (A B : List EthLib.Cryptography.Aes.Gcm.Block)
          (c : EthLib.Cryptography.Aes.Gcm.Block),
        A.length = m ∧ B.length = m ∧ A ≠ B ∧
        Pr{let H ← $ᵗ EthLib.Cryptography.Aes.Gcm.Block}
            [xorBlock (ghash H A) (ghash H B) = c]
          = (m : ℝ≥0∞) / 2 ^ 128)
```

Clause 1 is the exact probability for arbitrary distinct equal-length inputs:
it is the number of distinct roots of the pinned difference polynomial over
`2^128`. Clause 2 is attainment: for every `1 ≤ m ≤ 2^128` some pair of
`m`-block inputs and some `c` realise probability exactly `m / 2^128`, so the
recorded bound is met at every admissible `m`, not only `m = 1`.

Boundaries are exact: `m = 0` is excluded because there are no two different
empty lists; `m > 2^128` is excluded because a probability is at most 1 and
the bound is vacuous there. The full family is claimed; there is no
only-attainment, only-`m = 2`, or padded-GCM-input fallback (Lesson L).

Framing (Lesson B): this is the exact count and attainment of a counting bound
for universal hashing, stated over the executed `ghash` and a uniform executed
key. It is not framed as an attack, a tightness result about a hardness
assumption, or a weakness of AES-GCM. Claim wording should say "exact root
count" and "attainment", avoiding attack/tightness/lower-bound language.

## 3. Paper proof

### Clause 1 (exact count)

Uniform probability equals filter cardinality over `2^128` via
`SampleableType.prEvent_uniformSample` and `card_block`, exactly as in the
existing bound proof. By `xorBlock_ghash_eq_iff`, the winning keys are the
preimage under `residue` of the roots of `P := ghashDiffPoly A B c`.
`residue` is injective (`residue_injective`) and `Block` and
`AdjoinRoot modulus` have the same finite cardinality `2^128`
(`card_block`, `card_adjoinRoot_modulus`), so `residue` is bijective.
Hence the preimage has cardinality `P.roots.toFinset.card`
(`P ≠ 0` by `ghashDiffPoly_ne_zero`, so `roots` is the genuine root multiset).
The new step versus the recorded bound: the bound proof uses only injectivity
(private `card_filter_eval_eq_zero_le` in `Universal.lean`); equality needs
bijectivity.

### Clause 2 (attainment)

Fix `1 ≤ m ≤ 2^128`. Choose `S ⊆ AdjoinRoot modulus` with `|S| = m`, possible
since `m ≤ 2^128 = Nat.card (AdjoinRoot modulus)`. Let
`P = ∏ r ∈ S, (X - C r)`: monic, degree `m`, `P.roots.toFinset = S`.
By surjectivity of `residue`, choose blocks `A[i]` with
`residue A[i] = P.coeff (m - i)` for `i = 0, …, m-1`, let `B` be `m` copies of
`zeroBlock`, and choose `c` with `residue c = P.coeff 0`. Then
`ghashDiffPoly A B c = P` by coefficient extensionality: powers `1..m` via
`coeff_ghashDiffPoly` and `residue zeroBlock = 0`; constant term from the
definition; powers `> m` via `natDegree_ghashDiffPoly_le` and
`natDegree P = m`. Also `A ≠ B`: the coefficient of `X^m` in `P` is 1, so
`residue A[0] = 1 ≠ 0 = residue B[0]` (here `m ≥ 1` is used). Clause 1 then
gives probability `m / 2^128`.

**New mechanism, one sentence:** bijectivity of `residue` turns the root-count
bound into an exact count, and surjectivity of `residue` realises every root
set as the GHASH difference polynomial of some input pair.

Lesson N: prove `ghashDiffPoly A B c = P` by coefficients over a general `P`
first; do not unfold `ghash` on the constructed list.

## 4. Numerics / witnesses checked 2026-12-30

- `m = 1` is the existing singleton theorem; disclosed, not reclaimed alone.
- `m = 2` explicit: `P = X(X+1) = X^2 + X`, `A = [oneBlock, oneBlock]`,
  `B = [zeroBlock, zeroBlock]`, `c = zeroBlock`; winning keys exactly
  `{zeroBlock, oneBlock}`, probability `2 / 2^128`.
- Toy GF(2^3) analogue by direct computation: degree-3 polynomial with
  coefficients `[1,3,2,0]` has roots exactly `{0,1,2}`, confirming the
  construction in a small field.
- `m = 2^128`: abstractly `S` is the whole field, `P = X^(2^128) - X`,
  probability 1; the witness list exists abstractly and is not computed.

## 5. Census (live, 2026-12-30)

Local census: 1,760 submissions in `scout-ethlib/blueprints/research/submissions`
(research branch commit `364986d`), full-text grep:

- `ghashDiffPoly`: **0 hits**. `prEvent_xorBlock_ghash`: **0 hits**.
  "almost XOR universal": **0 hits**. GHASH sharp/exact: **0 hits**.
- `card_ghash` appears only in
  `ethlib-aes-gcm-multi-query-tag-auth-soundness`: a nonce-respecting
  multi-query AES-GCM tag game with bound `qV*m/2^(8*t)` for truncated tags,
  using `card_ghash_xor_le` as an ingredient. It does not claim the exact root
  count or attainment of the GHASH bound. This is the nearest record and must
  be disclosed first in `prior_art`.
- Same-family sharpness records to disclose:
  `ethlib-poly1305-bernstein-forgery-bound-and-chacha20-nonce-reuse` and
  `ethlib-sponge-product-bound-vs-lemma5-exact-term`; neither is GHASH.

Live census via GitHub connector, repo `MuncleUscles/pq-evm-blueprints`,
2026-12-30: issues/PR search `ghash sharp` → total_count 0;
code search `ghashDiffPoly` → total_count 0.

Honest limitation: GitHub code search is not the full-text evidence index.
Repeat the full-text credited + rejected + open check on gate/build/packaging
day; STOP if overlap appears. No declared dependency is proposed (the root
theorem of any credited record is not used; proof is from pinned EthLib
lemmas), so the dependency-declaration failure mode that closed gap-two
PR #4648 (verified live 2026-12-30: closed, not merged,
`closed_at=2026-12-30T05:00:37Z`) does not apply.

## 6. Thin/companion risk — medium, explicit

Defence: the SOUNDNESS asymmetry at lines 1164–1166 (bound for all `m`, exact
only at `m = 1`); clause 2's reverse realisation of an arbitrary root set as a
GHASH difference polynomial appears nowhere in the census; the two clauses
together give the exact frontier of the McGrew–Viega Lemma 2 bound on the
executed `ghash`, over a uniform executed key rather than an abstract
polynomial. If the gate judges this a companion of the AES-GCM multi-query
record or a routine rewrite of the bound proof, the verdict is NO-GO final,
with no fallback slice.

Alternatives scouted and rejected this round (do not repropose without a new
assignment): ECRECOVER exact iff — already closed by `ecrecover-run-exact`;
hash-to-field exact TV for `count` elements — exact binomial formula exists
but statement is ugly, mechanism is generic product-TV, high thin risk;
Merkle RO exact collision frontier — OracleComp formalisation heavy, companion
collision records exist; `Signatures.Apart` exact frontier (BLS aggregation,
SOUNDNESS L8583, census 0) — viable backup but BLS/hashToG2 area is closer to
team work in flight, and its core is reproving a private upstream lemma;
state-root exact fiber (SOUNDNESS L4262–4273) — medium thin risk, clause 2 is
upstream `stateRoot_binding`; receipts converse (L5820) — medium-high thin
risk, follows from `receiveReceiptsPart_eq_held_iff`. ECMUL is gap 5, already
delivered, awaiting gate — not reproposed here.

## 7. Lessons A–O checklist

- **A Scope:** pq-evm-blueprints, result at a supported top-level entry point
  (executed `ghash` under a uniform key), quoting SOUNDNESS L1164–1166.
- **B Framing:** exact count/attainment of a counting bound; no attack,
  tightness, or weakness framing.
- **C Thin/routine/companion:** nearest record named
  (`ethlib-aes-gcm-multi-query-tag-auth-soundness`); new mechanism stated in
  one sentence (§3); risk declared medium (§6).
- **D Own definitions:** root over pinned names only; witnesses behind `∃`;
  no `match`/`if let`/`v[i]`.
- **E Checker:** statement text ≈1–2 KB, Meas predicted well under the 18 KB
  target / 20 KB cap / 32,768 B hard limit; only large literal is the power
  `2^128`; imports proposed `EthLib.Cryptography.Proofs.Aes.Universal`,
  `EthLib.Cryptography.Proofs.Aes.Field`, possibly
  `EthLib.Cryptography.Proofs.Aes.GaloisField` — confirm in checker image v7
  on build day, following the nearest AES-GCM record's import pattern; avoid
  `simp`/`decide` steps generating `_private…simp` auxiliaries.
- **F:** pq-ratchets, not applicable.
- **G Process:** paper first, gate before Lean; duplicate check repeated on
  build/PR day; Meas, `pnp check`, full compile with `#print axioms`, exactly
  two files/one commit, then stop; Muse 1 pushes, account holder opens PR,
  Claude signs/submits; one active claim coordinated by Claude.
- **H:** rebase onto freshly fetched `research` before final commit; no
  tactic-closable arithmetic conjuncts in `result` (the `m` bounds are
  hypotheses, the probability equalities are the content).
- **I:** open-submission limit — check pq-evm-blueprints open count before
  preparing any PR (recorded room was 2, both used, on 2026-12-28; re-check
  live).
- **J:** no `notation`/`macro`/`syntax`/`set_option` in the bundle; run
  `pnp check` early.
- **K:** evidence cap 65,536 B; source predicted 8–16 KB, evidence expected
  under 20 KB. STOP and return to gate if source exceeds 50 KB or a heavy
  import is needed.
- **L:** formal_statement <20,000 B, target ≤18 KB; full family claimed
  (all inputs in clause 1, all `1 ≤ m ≤ 2^128` in clause 2), no cheap
  specialisation/fallback.
- **M:** no `↔` under `→` in the root; any `↔` introduced in proof-internal
  statements under `→` will be parenthesised.
- **N:** congruence on free variables first (coefficient ext over general
  `P`); no `unfold` on huge concrete terms.
- **O:** compile locally against EthLib@ffee2219 with `#print axioms`
  (standard three only) and clean scan before READY; report as uncompiled
  until then. No Lean has been built for this candidate.

## 8. Ask

Gate verdict requested (after gap-5 sequencing): GO to build the two-clause
root above, or NO-GO final. Paper only to Muse 1; Muse 2 pushes nothing.
