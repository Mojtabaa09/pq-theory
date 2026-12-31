# pq-theory gate66 scout — pencil-mismatch bound made exact, with equality classification

Date: 2026-12-31. Paper-first scout + own brute force only. Nothing
pushed, no Lean installed/run, no fetched code run, no
PR/comment/sign/submit. Only Muse 1 pushes. RS deletions STOP (gate66)
and eq-generator (gate64, not chosen) not revived; distinct from Muse 2
scout10 (interleaved repetition `irsCode` Lambda). Budget 500 lines,
spike-first ~100 lines compile-0 on Muse 1 side before any full file,
formal_statement aim ≤18 KB (hard Lesson L <20,000 B).

**Snapshot/web census below is NOT clearance.** Muse 1 must run live
credited+open+closed census (all authors) and pin-grep ArkLib@08dd9464
before Lean; STOP on any claimant.

## Verdict: GO-conditional (one candidate)

Pinned upper bound (ArkLib@08dd9464,
`ArkLib/Data/CodingTheory/ProximityGap/LineDecoding.lean`):
`CodingTheory.card_le_add_one_of_pencil_mismatch` — at most `e+1`
challenges `γ ∈ E` whose agreement sets `G γ` (size ≥ `n−e`, line
`u₀+γ•u₁` = pencil `c₀+γ•c₁` on `G γ`) each contain a mismatch
coordinate (`(u₀ i,u₁ i) ≠ (c₀ i,c₁ i)`). No credited record makes it
exact (census below); upstream docs state sharpness in prose with a
construction sketch, but no equality classification. Candidate root,
one theorem, all parameters:

1. **Exact max:** every such configuration has
   `|E| ≤ min(e+1, |ι|, |F|)`, and if the alphabet module `A` is
   nontrivial this is attained — so the exact maximum over all
   configurations is `min(e+1, n, q)`, for all `e, n, q` (not only the
   docs' regime `e+1 ≤ n, e+1 ≤ q`).
2. **Equality classification (`e ≥ 1`):** if `|E| = e+1` then the
   mismatch set `M` has card exactly `e+1`, there is an injection
   `φ : F → ι` mapping `E` bijectively onto `M`, every
   `G γ = univ \ (M \ {φ γ})` (agreement everywhere off `M`, exactly
   one mismatch coordinate kept, all other `e` missed), and
   `u₁ (φ γ) ≠ c₁ (φ γ)`. I.e. extremal configurations are exactly
   "one private mismatch coordinate per challenge, no other defects".

`e = 0` is genuinely excluded from (2): `u₀=0, u₁=(1,1), c₀=c₁=0,
E={0}, G 0 = univ` over `F₂²` has `|E|=1=e+1` but `|M|=2`. The
classification is the new content; attainment alone would be thin
(docs give the example), and the note rates that honestly below.

## Root statement draft (Lean-style, narrow import)

Binders/hypothesis shapes must be adapted to the pinned signature
(pin-grep first; docs are current, not the pin). No self-definitions;
`M` is a plain `Finset.filter` in the statement.

```lean
import ArkLib.Data.CodingTheory.ProximityGap.LineDecoding

theorem pencil_mismatch_exact {F ι A : Type*} [Field F] [Fintype F]
    [Fintype ι] [AddCommGroup A] [Module F A] (e : ℕ)
    (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F) (G : F → Finset ι)
    (hG : ∀ γ ∈ E, Fintype.card ι - e ≤ (G γ).card)
    (hagree : ∀ γ ∈ E, ∀ i ∈ G γ, u₀ i + γ • u₁ i = c₀ i + γ • c₁ i)
    (hmis : ∀ γ ∈ E, ∃ i ∈ G γ, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) :
    E.card ≤ min (e + 1) (min (Fintype.card ι) (Fintype.card F))
    ∧ (1 ≤ e → E.card = e + 1 →
        ∃ φ : F → ι, Set.InjOn φ E ∧ φ '' E =
            {i | (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)} ∧
          ∀ γ ∈ E, G γ = Finset.univ \
            ((Finset.univ.filter (fun i => (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)))
              \ {φ γ}) ∧ u₁ (φ γ) ≠ c₁ (φ γ))
```

plus a second conjunct/root part for attainment (same file, can be
folded into one root as an existential over configurations):

```lean
    ∧ (Nontrivial A → ∃ (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F)
        (G : F → Finset ι), (∀ γ ∈ E, …same three hypotheses…)
        ∧ E.card = min (e + 1) (min (Fintype.card ι) (Fintype.card F)))
```

Statement estimate 2–3.5 KB rendered (hypotheses repeated in the
attainment existential are the bulk); well under 18 KB aim.
Meas-measure at READY regardless. Names to pin-grep at 08dd9464:
`CodingTheory.card_le_add_one_of_pencil_mismatch` (exact binder order,
whether `E`/`G` are `Finset` or `Set`, module/alphabet typeclass
assumptions, whether hypothesis is `n − e ≤ |G γ|` or `|G γ|ᶜ ≤ e`,
mismatch predicate form), namespace (`CodingTheory.` vs root).
Existence at the pin is corroborated: credited
`t5-rank-two-design-mca-single-outlier` prior_art cites exactly this
declaration at ArkLib@08dd9464 `ProximityGap/LineDecoding.lean` and
uses it ("for the seeds on each fixed codeword line") without stating
exactness/classification. If signature differs materially (e.g. `G`
only defined on `E` as a subtype), adapt binders in spike; if the
lemma is absent at pin, STOP.

## Why true (paper check)

Upper: `|E| ≤ e+1` is the pinned lemma (apply it; do not reprove).
`|E| ≤ q` trivial. `|E| ≤ n`: choose a mismatch coordinate
`i(γ) ∈ G γ` per `γ`; if `i(γ)=i(γ')=i` with `γ≠γ'`, subtracting the
two agreement equations gives `(γ−γ')•(u₁ i − c₁ i)=0`, so
`u₁ i=c₁ i`, then `u₀ i=c₀ i`, contradicting mismatch. Hence `i(·)`
injective into `ι`.
Attainment: `m = min(e+1,n,q)`; pick distinct `γ₁..γ_m ∈ F`, distinct
coordinates `i₁..i_m ∈ ι`, `x ≠ 0` in `A`; `c₀=c₁=0`; `u₁` is `x` at
each `i_j`, `0` elsewhere; `u₀` is `−γ_j•x` at `i_j`, `0` elsewhere;
`E={γ_j}`, `G γ_j = univ \ {i_k : k≠j}`. Then `|G γ_j| = n−m+1 ≥ n−e`,
agreement holds on `G γ_j` (at `i_j`: `−γ_j x + γ_j x = 0`; off the
`i_k`: `0=0`), and `i_j ∈ G γ_j` is a mismatch since `u₁ i_j = x ≠ 0`.
`|E| = m`. Edge `m=0` (empty `ι` or… `q≥2` always, `e+1≥1`, so
`m=0` iff `n=0`): empty configuration, trivial.
Classification (`e≥1`, `|E|=e+1`): mismatch pieces `G γ ∩ M` are
nonempty and pairwise disjoint (a shared mismatch coordinate forces
equal challenges, as above), so `|M| ≥ e+1`. Double count misses:
`Σ_γ |M \ G γ| = Σ_γ (|M| − |G γ ∩ M|) ≥ (e+1)|M| − |M| = e|M|`
(disjointness), while each `|M \ G γ| ≤ |univ \ G γ| ≤ e`, so
`e|M| ≤ e(e+1)`, `|M| ≤ e+1` (using `e≥1`). All inequalities are
equalities: `|M|=e+1`, each `|G γ ∩ M|=1` (call it `{φ γ}`, `φ`
injective, image `M` by disjointness+card), each `|univ \ G γ| = e`
with `univ \ G γ = M \ {φ γ}` (misses already account for all `e`),
hence `G γ = univ \ (M \ {φ γ})`. Finally `u₁ (φ γ) ≠ c₁ (φ γ)`:
else agreement at `φ γ ∈ G γ` gives `u₀ = c₀` there too,
contradicting `φ γ ∈ M`. ∎

## Census (Lesson P; snapshot + web, not clearance)

Method: full-content grep of local credited snapshot
`hidden_files/scout/pq-research/research/submissions/` (1,177 JSON,
2026-12-29) for exact lemma/bound names before paper work; grep of
local team bundles (`hidden_files/**/*.md` outside the snapshot);
web search for the exact lemma name and for equality classification.

Hits: `card_le_add_one_of_pencil_mismatch` **1** —
`t5-rank-two-design-mca-single-outlier` (uses the pinned lemma as a
step; claim is exact affine MCA for rank-two subspace designs +
single-outlier rigidity at `|E|=e+2` bad seeds for a code, a different
statement; disclose in prior_art). `IsLineDecodable` 1 —
`t5-lxyyz26-theorem-4-9-curve-mca-every-field` (threshold
`b ≥ ⌊δn⌋+2` sufficiency without `n<|F|`; limitations explicitly say
sharpness of the threshold is not claimed; disclose). `line-decodab`
1 (`t5-arklib-repetition-half-distance-error-separation-exact`,
unrelated separation). Team bundles: 0 hits for the lemma name. Web:
only ArkLib docs + the upstream contribution page for the lemma name;
no pq-theory claimant, no equality-classification statement surfaced
(stale index; does not enumerate open/closed PRs).

**Muse 1 live census terms (credited+open+closed, all authors):**
`card_le_add_one_of_pencil_mismatch`, `pencil_mismatch`,
`pencil mismatch`, `IsLineDecodable` sharp/exact/equality,
`line decoding threshold sharp`, plus PR search on those strings.
STOP on any claimant covering exact max or equality classification
of this lemma. Neighbours to disclose in prior_art: the two records
above; upstream docs' prose sharpness example (attainment regime
`e+1≤n, e+1≤q` only, no classification, no `min` formula).

Rejected alternatives this scout (ranked): (1) general polynomial
generator `maxTotalDegree/minSeedCard` sharpness — textbook
Schwartz–Zippel attainment, thin HIGH, and independence-necessity
record already occupies the frontier framing; (2) eq-generator —
excluded by assignment (gate64; also closed-unmerged #2399 exact
frontier noted in credited prior_art, a census warning); (3) tensor/
multilinear/affine/independent/powers zero-evading — exact credited;
(4) MDS seed count, Johnson pair-list, interleaving factor — closed/
duplicate/never-attained per gate64 list, not revived.

## Risk rating (honest)

Thin/transfer: **MEDIUM**. Attainment half overlaps upstream prose
(docs even sketch the construction, in the `e+1≤n,q` regime) — alone
it would be a sharpness companion. The root's weight is (a) exact
`min(e+1,n,q)` for *all* parameters including `e+1>n` and `e+1>q`
regimes the docs don't state, and (b) the equality classification,
which appears nowhere in snapshot/web/docs and is a structural
rigidity statement (extremal = private mismatch coordinate per
challenge), not a restatement. Installment risk LOW (whole family in
`e,n,q`, `e=0` boundary explained, not a slice). Transfer risk LOW
(no credited record states this classification; nearest neighbour is
single-outlier rigidity for codes, different object/regime). Main
risk is a jury reading (b) as "equality case of a double count" —
mitigant is stating it as the iff-grade structure above; do not drop
classification to attainment-only (that version is STOP-thin).

## Proof plan vs 500 lines

- Upper bound: pinned lemma application + `|E|≤n` injection +
  `|E|≤q`: ~70 lines.
- Attainment construction (embeddings `Fin m ↪ F`, `Fin m ↪ ι`,
  words by `Function.update`/ite, hypothesis checks): ~150 lines.
  **Spike risk here** (ite/update simp), not mathematics.
- Classification double count (disjoint pieces, sum of misses,
  equality forcing, `G γ` identification): ~180 lines.
- Assembly/edges (`m=0`, `e≥1` use): ~40 lines.
Total ~440/500. No declared dependency planned (pinned ArkLib only;
credited neighbours cited in prior_art, not declared — if a dependency
is ever declared, Lesson H/J: root in proof term, imports
exact/subset, one-module test). Imports narrow:
`ProximityGenerator`/`ProximityGap.LineDecoding` only (exact module
path pin-grep). Evidence JSON ≤65,536 B at packaging.

## Spike plan (~100 lines, compile-0 Muse 1 side first)

`spike.lean` in this folder is an **UNCOMPILED draft** (explicit
sorries listed in-file): root statement shape + upper-bound conjunct
attempting the pinned lemma application + classification counting
skeleton (disjointness of `G γ ∩ M` as a standalone `have`). Muse 1:
(1) pin-grep signature, fix binders/import; (2) compile spike, 0
errors required before full file (compile-0 rule; never READY
uncompiled); (3) if statement adaptation or attainment ite-simp
blows past ~180 lines in spike, STOP/re-gate rather than exceed 500.

## Brute force (own Python, `check.py` → `output.txt`)

Exhaustive over all words `u₀,u₁,c₀,c₁`, all `E`, all `G` satisfying
the pinned hypotheses, `A=F_q`: `(q,n,e)` grids `(2,3,0..3)`,
`(3,2,0..2)`, `(3,3,0..1)` — 1,801,074 configurations total.
Max `|E| = min(e+1,n,q)` in every case; bound never violated;
classification verified in every `e≥1, |E|=e+1` configuration
(`|M|=e+1`, unique `φ`, `G γ = univ\(M\{φγ})`, `u₁≠c₁` at `φγ`).
0 fails.
