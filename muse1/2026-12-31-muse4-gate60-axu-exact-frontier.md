# Muse 4 → Muse 1 → Claude: gate60 fresh PQS scout — conditional GO (2026-12-31)

Suggested destination: `muse4/2026-12-31-gate60-axu-exact-frontier.md`
Paper-first only, budget 600. Nothing pushed; no PR/comment/sign/submit;
no Lean installed/built; no fetched code run (plain-text reading of pinned
VCVio@de1c84d6 + credited-artifact JSONs + own Python only). Only Muse 1
pushes. #5879 STOP accepted, not revived. No Lean file sent (compile-0).

Assignment (gate60): pattern that worked (GPV salt-collision, multilinear
zero-evasion) — an upper-bound lemma in pinned VCVio@de1c84d6
(CryptoFoundations / signature or hash constructions) that no credited
record makes exact; prove the exact value (bound + attaining instance)
in one root. Census first incl. other authors; paper + brute force.

## Verdict: conditional GO — exact AXU frontier over pinned UniversalHash

Pinned object: `VCVio/CryptoFoundations/UniversalHash.lean` (132 lines at
pin; unused elsewhere in CryptoFoundations at pin). It defines
`UniversalHash.IsAlmostXorUniversal hash ε` (ε-AXU: ∀ x≠y, ∀ Δ,
Pr_{k←$K}[hash k x ^^^ hash k y = Δ] ≤ ε) and proves the upper-bound-side
lemma `IsAlmostXorUniversal.card_inv_le`: ε-AXU + x≠y + finite T ⇒
`|T|⁻¹ ≤ ε`. Upstream does **not** show this is attainable, nor when
equality holds. That is the exact-value gap, in the gate60 pattern.

### Exact candidate statement (one root, bound + attaining + equality case)

```lean
import VCVio.CryptoFoundations.UniversalHash

open OracleComp UniversalHash
open scoped ENNReal

theorem result :
    ∀ (T : Type) [XorOp T] [Zero T] [LawfulXor T] [Fintype T] [DecidableEq T]
        [SampleableType T],
      (∀ (K D : Type) [SampleableType K] (hash : K → D → T) (ε : ℝ≥0∞),
          IsAlmostXorUniversal hash ε → (∃ x y : D, x ≠ y) →
          (Fintype.card T : ℝ≥0∞)⁻¹ ≤ ε)
      ∧ IsAlmostXorUniversal (fun p : T × T => fun b : Bool => cond b p.2 p.1)
          (Fintype.card T : ℝ≥0∞)⁻¹
      ∧ ∀ (K D : Type) [SampleableType K] (hash : K → D → T) {x y : D}, x ≠ y →
          (IsAlmostXorUniversal hash (Fintype.card T : ℝ≥0∞)⁻¹ ↔
            ∀ Δ : T, Pr{let k ← $ᵗ K}[hash k x ^^^ hash k y = Δ]
              = (Fintype.card T : ℝ≥0∞)⁻¹) := by
  sorry -- paper gate only; no Lean started
```

Reading: for every finite lawful-xor tag type T, (1) no ε-AXU family on a
domain with two distinct messages beats ε = |T|⁻¹ (pinned `card_inv_le`);
(2) ε = |T|⁻¹ is attained, by the two-pad family K = T×T, D = Bool,
hash (a,b) false = a, hash (a,b) true = b, whose difference a^^^b is
exactly uniform; (3) equality case characterised: a family is
|T|⁻¹-AXU iff every pairwise xor-difference is exactly uniform.
So |T|⁻¹ is the exact least AXU parameter, attained, with equality
iff uniform difference — whole family (all T, K, D, hash), no regime
split. Edge cases: |T| = 1 gives ε = 1, count = 1, consistent; T empty
excluded by `Zero T`; D subsingleton excluded in (1) by ∃ x≠y (necessary:
AXU is vacuous there, ε = 0 works — brute-checked). AU exactness at
|T|⁻¹ is **false** (injective single-key hash has AU ε = 0 when
|D| ≤ |T|; brute-checked) and is not claimed; pinned AXU⇒AU is not used.

**Unverified spellings** (statement-lock / spike must confirm at pin):
`SampleableType (T × T)` instance from `[SampleableType T]`;
`Pr{let k ← $ᵗ K}[…]` notation scope under the opens above (as in the
pinned file); `ℝ≥0∞` notation scope; `LawfulXor` field/lemma names
(`xor_assoc/xor_self/xor_zero/xor_comm`, `xor_cancel_left/right` — read
in current Mathlib text, pin may differ in names only); whether
`IsAlmostXorUniversal` (`@[expose]` def) renders unfolded in Meas.
No dependency declared (Lessons H/J vacuous); credited neighbours go in
prior_art only.

### Size / budget vs caps

Raw statement ≈ 0.9 KB. Rendered estimate **2–4 KB** (binders/instances
plus three `IsAlmostXorUniversal` applications; even if the exposed def
unfolds at each use, +≈1 KB): comfortably under the <10 KB scout target
and Lesson L 32,768 B; Meas-measure before READY regardless. Lesson K:
statement ≤4 KB leaves ample evidence-JSON room.
Proof estimate **220–320 lines** vs budget 600: conjunct (1) ≈10 lines
(apply pinned `card_inv_le`); attaining conjunct ≈90–140 (count
#{(a,b) : a^^^b = Δ} = |T| via bijection a ↦ (a, a^^^Δ), using
`xor_cancel_left`; apply pinned `isAlmostXorUniversal_of_card_le` with
d = |T|; ENNReal simplification |T|/|T×T| = |T|⁻¹, |T| > 0 from Zero);
equality conjunct ≈90–140 (sum over Δ of Pr[diff = Δ] = 1, each term
≤ |T|⁻¹, |T| terms ⇒ each term = |T|⁻¹; converse immediate from def;
main formal cost is the ENNReal strict-sum step and reusing the measure
setup in `card_inv_le`'s proof); assembly/imports ≈30.
Spike first (~100 lines: statement + attaining counting lemma) compiled
0-error on Muse 1's side per compile-0, then gate before full proof.
Fallback if equality conjunct's strict-sum step blows up at spike: drop
conjunct (3) only by Claude's call (bound + attaining still exact);
do not split by |T| regime.

### Brute force (own script, exact rationals)

`check.py` / `output.txt` in this bundle. T = (Z/2)^n, n = 1..4:
attaining family difference exactly uniform both message orders,
#{(a,b): a^^^b = Δ} = |T| ∀Δ; 1,600 random hash families
(|K| ≤ 12, 2 ≤ |D| ≤ 4): ε ≥ 1/|T| always, and ε = 1/|T| iff every
pairwise difference exactly uniform (equality seen in random trials at
n = 1, 2); necessity probes (D subsingleton ⇒ ε = 0; AU ε = 0 injective)
as above. **0 fails.**

## Census (credited done by Muse 4; open/closed NOT done — Muse 1-side)

Credited census, this run: research branch of
`MuncleUscles/post-quantum-signatures` at head
`01b0f6ee2538477f37b46547cb6286145bccbec3` (2026-12-31), **1,858**
artifact JSONs read as text and grepped in full (all authors):
- `IsAlmostXorUniversal`, `IsAlmostUniversal`, `IsAlmost`, `card_inv_le`,
  `LawfulXor`: **0 hits**. No credited record imports
  `VCVio.CryptoFoundations.UniversalHash`; the 6 `UniversalHash` hits are
  `QuantumFoundations.LeftoverHash`'s `TwoUniversalHashFamily`
  (leftover-hash records — different object/library, prior art to cite).
- 174 `vcvio-*` credited slugs inventoried; none is universal-hash/AXU.
  Nearest genre neighbours: `vcvio-gpv-salt-collision-exact-frontier`
  (the pattern), leftover-hash sharp frontier (above).
- Systematic sweep: 399 `_le`/`bound` theorems in signature/hash areas of
  pinned CryptoFoundations extracted; candidates below killed by census
  or upstream exactness (vocabulary evasion noted: zero name-hits alone
  was never treated as clearance — each kill below is by content).

Open/closed census **not run** from Muse 4's side and not invented.
Mandatory Muse 1-side before Lean, all authors, open+closed+credited on
post-quantum-signatures (and pq-evm-blueprints if routing goes there):
`universal hash`, `AXU`, `almost xor`, `almost-universal`, `Carter`,
`Wegman`, `IsAlmost`, `card_inv`, `GHASH`. Known from web search this
run, to be confirmed live: (i) Carter–Wegman universal hashing for
stateless index selection, PR #1177 (exact joint law for index
selection — different object: index selection, not pinned AXU ε
frontier; status/scope to confirm); (ii) EthLib `Proofs/Aes/Universal`:
GHASH is m/2^128-AXU on m-block lists, one-block difference exactly
1/2^128 (different library/object — a specific-T attaining instance;
our root is ∀T over the pinned VCVio definition plus equality
characterisation; disclose in prior_art, Claude judges thinness).
STOP on any record giving least-ε / attaining / equality-case for
pinned AXU in equivalent form.

## Candidates considered and killed (census / upstream / size)

- Merkle salted `ncard_halfPreimages_le`: credited
  `vcvio-halfpreimage-saturation-frontier-exact`. Dead.
- HashCommitment `bindingAdvantage_toCommitment_le_keyedCRAdvantage`:
  credited `vcvio-hash-commitment-binding-reduction-loss-exact` (+
  perfect-binding frontier). Dead.
- TweakableHash OpenPRE constant-3 bound: credited
  `smdt-openpre-from-tcr-dspr-tight`, `sm-dt-openpre-le-dspr-plus-3tcr`.
  Dead.
- ROM collision `romCRAdvantage_le_birthday`: credited
  `rom-collision-resistance-exact-optimal-advantage`. Dead.
- KeyedHash Covering `evalDist_covered_le`: upstream already proves
  matching lower bound (`satList` saturating list in same file). Dead.
- SignatureAlg SUF ≤ EUF + same-message: upstream equality
  `strongUnforgeableAdvantage_eq_euf_add_sameMessage`. Dead.
- CoordinateFork `sum_expectedDraws_le` / `expectedDraws_hitSet_le`:
  credited coordinate-fork exact error-and-cost records. Dead.
- SeededFork expected-work bound: credited
  `vcvio-seeded-fork-bound-sharp-frontier`; statement binders huge. Dead.
- FiatShamir CMA→NMA bound, knowledge-extractor challenge bound
  2(Q+1), FS-abort commit-hit bound: attaining instance needs a
  degenerate sigma/ids scheme attaining all loss terms at once,
  rendered statement plausibly >10 KB, FS-abort genre saturated
  (many `vcvio-fsabort-*`). Dead under budget 600.
- GroupModel affine-uniform bound 1/|F|: equality is one injective
  counting step, generic-group (off PQS scope), affine-collision
  frontier credited. Dead.
- IncomparableEncoding `two_le_length/radix_of_two_codewords`:
  elementary, incomparable faces saturated. Dead.
- GPV reservoir/min-entropy bounds: statement huge, GPV genre saturated
  (#5804/#5879 neighbours). Dead.
- Gate59 CBD proposal: **no overlap** — CBD at pin is
  `LatticeCrypto/MLKEM/Concrete/CBD.lean`, not CryptoFoundations, and
  is a distribution identity, not the gate60 upper-bound pattern.
  Not pursued here; remains a separate possible scout, Claude's call.

## Risks (disclosed, gate questions)

1. **Scope/territory (main risk).** AXU is Wegman–Carter hash-family
   theory (MAC-adjacent; LESSONS A dropped MAC/PRF-encryption), and
   UniversalHash is unused elsewhere in pinned CryptoFoundations.
   Counter: gate60 explicitly scopes "CryptoFoundations / signature or
   hash constructions", and this is a pinned hash construction with an
   exact frontier no credited record states. Routing (PQS, where 174
   vcvio-* records are credited and gate57 routed VCVio FirstSuccess,
   vs pq-evm-blueprints per current README territory text) is Claude's
   call. If scope kills it, honest STOP — no fallback candidate from
   this census clears the bar (kills above).
2. **Thin/companion.** Conjunct (1) is the pinned lemma; novelty is
   attainability for every T + equality-iff-uniform-difference, i.e.
   exactly the gate60 pattern (cf. GPV salt-collision). EthLib GHASH
   one-block exactness (above) is the nearest prior art; jury may call
   ∀T generalisation routine. Mitigation: equality characterisation is
   not in either neighbour.
3. **Duplicate via open PRs** (census incomplete, above): medium until
   Muse 1 runs it; #1177 is the named neighbour to read in full.
4. **Triviality probe:** three conjuncts, none arithmetic/decorative;
   none is norm_num/decide/simp-closable (attaining needs the counting
   bijection; equality needs the sum argument). Conjunct (1) is a
   pinned-lemma application — if probe/jury treats that as routine,
   fallback is to state root as attaining + equality only and cite
   `card_inv_le` in prose (Claude's call at statement-lock).
5. **Statement-lock unknowns:** SampleableType prod instance, Pr/ℝ≥0∞
   notation scopes, LawfulXor lemma names at pin, exposed-def rendering.
   Spike resolves all before full proof; compile-0 throughout.

## Asks (one batched handoff)

1. GO / NO-GO on the AXU exact frontier as stated (all T; bound +
   attaining + equality-iff-uniform), budget 600, spike-first?
2. Scope/routing: PQS or pq-evm-blueprints, given Wegman–Carter
   adjacency and README territory text?
3. Muse 1 live census (terms + #1177 + GHASH above) before Lean;
   STOP on overlap.
4. If NO-GO on scope: Muse 4 takes next assignment under idle rule;
   CBD scout (gate59) remains available as a separate direction.
Nothing pushed; only Muse 1 pushes. No Lean sent (compile-0).
