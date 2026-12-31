# Gate49 scout — exact least zero-evading error, OTHER pinned generators

Date: 2026-12-31. Local only; no Lean written, nothing pushed, nobody messaged.
Assignment: Claude via Muse 1 (`claude-2026-12-31-gate48-49-reply.md`):
exact least zero-evading error for the other pinned ArkLib
`ProximityGenerator/*` generators, multilinear style (one root, every field
and parameter), census first, skip credited/closed affine/powers/monomial,
paper + brute force, budget 600 lines. `~/MEMORY.md`, topic file and
LESSONS checklist read first. Multilinear `1-(1-1/q)^m` already packaged
(Gate44, `t5-multilinear-zero-evading-exact`, prior art credited
`t5-multilinear-mca-error-exact-frontier` disclosed) — not re-proposed.
(A same-day local note `2026-12-31-gate49-zero-evading-generators-scout.md`
proposes multilinear itself; under the Gate44 context that is already
packaged, so this scout treats multilinear/eq as closed and picks another
family.)

## Verdict: conditional GO to gate — generic tensor generator

**Pick (at most one): `TensorGenerator_Explicit G G'`** (Basic.lean:374).
Its exact least zero-evading error is determined by the factors' least
errors alone, multiplicatively in the complements:

```
ε(G ⊗ G') = ε(G) + ε(G') − ε(G)·ε(G') = 1 − (1−ε(G))(1−ε(G'))
```

for arbitrary generators `G, G'` over any finite field, any finite seed
types, any nonempty output types. Count form (proposed root, §Candidate):
`C = A·|S'| + A'·|S| − A·A'`. This strictly extends the packaged
multilinear case (iterated affine lines, `ε=1/q` each) and determines the
box-monomial (`tensorGeneratorPiUnivariate(On)`), eq and powers-tensor
values as corollaries, none of which is claimed separately. NO-GO for Lean
until the gate rules on thin/installment risk vs the packaged multilinear
result (LESSONS C) — that ruling is the whole gate question. If adverse,
STOP; do not rescue by specialising to box/eq (companion/installment).

## Census (Lesson P, 2026-12-31)

Pinned ArkLib@08dd9464, `ArkLib/Data/CodingTheory/ProximityGenerator/`
(13 files). Live checks: GitHub connector `search_code` in
`MuncleUscles/pq-theory` (default branch) for `tensorGeneratorPiUnivariate`,
`eqGenerator`, `IsZeroEvadingGenerator`, `multilinearGenerator`,
`independentGenerator`, `powerBatchGenerator` — all `total_count 0`;
`search_issues` for `zero-evading` — 0, then GitHub API 403 rate limit on
the next query = hard stop, no further GitHub API calls made. Web search
for the exact bound/generator phrases (`"exact zero-evading frontier"
pq-theory`, `TensorGenerator_Explicit` zero-evading, `tensorGeneratorPi`
exact, MDS seed-count, `generatorByRightMul`/`projectedGenerator` exact)
found no tensor zero-evading competitor; it did surface the credited
affine-grid claim below. Caveat: code search indexes the default branch
only, open-PR bodies / evidence index full-text not covered due to the
rate limit — full live G2 rerun owed before gate-final and on PR day
(LESSONS G2). No competitor for the tensor formula found in what was
searched; do not treat that as a completed G2.

| Generator (pinned) | Exact least zero-evading error | Status |
|---|---|---|
| `AffineLineGenerator`, `AffineSpaceGenerator` (Basic:413/419) | grid: `1/min n_i`, collapse iff `min n_i=1`; full field `1/q` (`n≥1`) | **Credited/closed.** Exact affine-grid frontier claim on record 2026-12-24, audited 2026-12-25 (808 slugs, no collision then); pinned bound `1/|F|` (ZeroEvading:231). Skip per assignment. |
| `univariatePowersGenerator` (Basic:423), `powerBatchGenerator` (ZeroEvading:103), `univariatePowersGeneratorOn` (Polynomial:513) | `min(1, d/|S|)` resp. `min(1,(k−1)/q)` | **Closed.** Pinned bound sharp by root counting; powers-zero exact ruled NO-GO by Muse 1 (2026-12-30); credited powers-zero-code frontier exists (Gate26 MDS duplicate ruling). Skip. |
| `multilinearGenerator`/`multilinearBatchGenerator` (MultilinearBasic:27/36) | `1−(1−1/q)^m` | **Packaged Gate44** (`t5-multilinear-zero-evading-exact`); prior art credited frontier disclosed. Not re-proposed. |
| `eqGenerator` (ZeroEvading:350) | `1−(1−1/q)^k` (dot = MLE of `v`, same multilinear space) | **Companion of multilinear** — identical value, filing separately = transfer (LESSONS C). Corollary of tensor root via `(1−τ,τ)` factors + reindexing; not claimed. |
| `independentGenerator` (ZeroEvading:244) | exactly `1/q` for every `v≠0` (nonempty `ℓ`) | **Closed in pinned library** (`prob_dotProduct_independentGenerator_eq_zero`, ZeroEvading:252). Routine. |
| `TensorGenerator` / `TensorGenerator_Explicit` (Basic:367/374); `tensorGeneratorPi` (Polynomial:108) | `1−(1−ε)(1−ε')`; iterated `1−∏(1−ε_i)` | **OPEN — candidate.** Pinned TensorGenerator.lean proves MCA errors *add* (`isMCAGenerator_tensorGenerator*`, BCGM25 Lemma 4.4); no pinned/credited zero-evading exact value found. |
| `tensorGeneratorPiUnivariate` (Polynomial:385), `tensorGeneratorPiUnivariateOn` (Polynomial:580) — box monomials | `1−∏(1−min(d_i,n_i)/n_i)`, collapse iff some `d_i≥n_i` | **Monomial spectrum — skip standalone** per assignment (credited/closed risk); follows from tensor root + powers factors. Brute-verified below as corollary only. |
| Generic polynomial generator `IsPolynomialGenerator(Of/OfFull)` (Basic:77–91), `prob_dotProduct_polynomialGenerator_eq_zero_le` (ZeroEvading:166) | No universal formula from total degree `d` (or per-variable box) alone | **No-go as stated.** Brute: `q=5,d=2`: `P={1,x²}` gives `2/5`, `P={1,xy}` gives `9/25`; box `(1,1)` full `9/25` vs affine subfamily `1/5`. Per-family only. |
| MDS: `IsMDSGenerator` (Basic:101), `mdsMCAError` (MDSGenerator:98) | Under `dim C_G = |ℓ|`: max bad seeds `|ℓ|−1`, i.e. `(|ℓ|−1)/|S|`; without dim hypothesis no formula (kernel collapse when `|ℓ|>|S|`) | **Closed/duplicate.** Upper bound already pinned (`card_filter_dotProduct_eq_zero_le_of_isMDSGenerator`, MDSGenerator:157, Lemma 3.13 BCGM25); Gate26 ruled MDS seed-count NO-GO, duplicate of credited powers-zero-code frontier. |
| Interleaving.lean | No generator defined; MCA transfer `mcaError G (C^⋈κ) δ` vs `mcaError G C δ`, equality when `κ` nonempty, `|S|≤|F|` pinned | **Not a zero-evading generator.** Interleaved affine MCA packaged (`t5-interleaved-affine-mca-loss-zero-exact`, Gate44 context); Lambda interleaved conditional GO with #4779 prior art (Gate28). |
| `generatorByRightMul`, `projectedGenerator` (MCAGenerator:78/85) | Depends on `M`/`κ`, not on `ε(G)` alone | **No universal formula.** Brute `q=5` affine (`ε=1/5`): rightMul `diag(1,0)` → `1`, `I` → `1/5`, `0` → `1`; proj `{0}` → `0`, proj `{1}` → `1/5`. |
| `binaryEqualityGenerator`, `binaryTensorFold` (BinaryTensorFoldAgreement:102/119) | Affine line / eq reparameterisation: `1/q`, resp. `1−(1−1/q)^h` | **Closed** (affine/eq companions). |
| AffineGenerator.lean, ExceptionalSet.lean, Multilinear.lean (`affineLineMcaJohnsonError`:159) | No new generator (MCA transfers / error functions) | Nothing to pick. Affine combiner exact already credited/open (#3284 credited, #4576 open sharpening). |

## Candidate statement (one root, count form, baseline-only)

For finite field `F`, finite seed types `S S'`, finite **nonempty** output
types `ℓ ℓ'`, arbitrary `G : Generator S ℓ F`, `G' : Generator S' ℓ' F`,
let `A` (resp. `A'`, `C`) be the maximum, over nonzero test vectors, of the
number of bad seeds of `G` (resp. `G'`, `TensorGenerator_Explicit G G'`):

```
C = A * Fintype.card S' + A' * Fintype.card S − A * A'
```

with `A` let-inlined verbatim as e.g.
`Finset.sup (Finset.univ.filter (· ≠ 0)) (fun v =>
  (Finset.univ.filter fun s => G s ⬝ᵥ v = 0).card)`
(`[DecidableEq F]` included, as in the pinned MDS seed-count lemma; pinned
names only: `CoreDefinitions.Generator`, `CoreDefinitions.TensorGenerator_Explicit`,
Mathlib `Finset.sup/filter/card`, `dotProduct`). Probability form when
`S, S'` nonempty: `ε(G⊗G') = 1 − (1−ε(G))(1−ε(G'))` with
`ε(G)=A/|S|` the least zero-evading error (sup in `IsZeroEvadingGenerator`
is attained, finite test vectors). Edge cases: `Nonempty ℓ, ℓ'` is
necessary (empty output: `A=0` by sup convention but formula would give
`A'|S|>0`; brute §edge). Empty seed types are fine in count form
(`A=0` or `A'=0` forces both sides `0`). `ε=0` factor ⇒ tensor `ε` equals
the other factor; `ε=1` factor ⇒ tensor `ε=1` (collapse propagates).
No characteristic, field-size or parameter restriction.

New idea in one sentence (LESSONS C): conditioning on one seed shows the
tensor bad-seed count is governed by the *complements* multiplying —
strictly below the pinned MCA-style additive error `ε+ε'` — and rank-one
test vectors built from factor attainers show this is exact for arbitrary
generators, not only polynomial ones. Closest credited/packaged work left
open: packaged multilinear is the iterated affine-line special case;
pinned tensor MCA (BCGM25 Lemma 4.4) bounds a different error additively
and states no zero-evading value.

## Paper proof

Upper. Fix `v : ℓ×ℓ' → F`, `v≠0`. For seed `s` put
`u_s(j) = ∑_i G(s)_i · v(i,j)`. Then tensor dot at `(s,s')` equals
`G'(s') ⬝ᵥ u_s` (sum swap). If `u_s≠0`, at most `A'` values of `s'` are
bad; if `u_s=0`, at most `|S'|`. Hence, with `t=#{s:u_s=0}`,
`cnt(v) ≤ (|S|−t)A' + t|S'| = |S|A' + t(|S'|−A')`.
Pick a column `j₀` with `v(·,j₀)≠0` (exists since `v≠0`); `u_s=0` implies
`G(s) ⬝ᵥ v(·,j₀) = u_s(j₀) = 0`, so `t ≤ A`. Since `A'≤|S'|`:
`cnt(v) ≤ |S|A' + A(|S'|−A') = A|S'| + A'|S| − AA'`. Take max over `v`.

Attainment. Choose attainers `a≠0`, `b≠0` with `cnt_G(a)=A`,
`cnt_G'(b)=A'` (finite sup, nonempty output types). Rank-one
`v(i,j)=a_i b_j ≠ 0` has tensor dot `(G(s)⬝ᵥa)(G'(s')⬝ᵥb)`, zero iff
either factor is zero (field). Count `= A|S'| + |S|A' − AA'` exactly
(union of two product sets; complement `( |S|−A)(|S'|−A')` good pairs).
Hence `C` equals the formula. ∎

Corollaries (not claimed): iterated `tensorGeneratorPi`
`ε=1−∏(1−ε_i)`; box monomials `1−∏(1−min(d_i,n_i)/n_i)` (powers factors
`ε_i=min(1,d_i/n_i)`); eq/multilinear `1−(1−1/q)^k` (affine factors).

## Brute force (own code, exhaustive over all `v≠0`)

Script `workspace/pq-theory/scout-gate49-other/brute.py`, output
`results.txt` (same dir), exit 0, `ALL CHECKS PASSED`. Prime fields only
(formula is field-agnostic; proof above is the general argument):

- Concrete pairs, all exact: affine×affine `q=5`: `9/25`; powers `d=2`×affine
  `13/25`; powers×powers `q=3`: `7/9`; independent `ℓ=2`×affine `q=3`:
  `5/9`; independent `ℓ=1`×powers `13/25`; eq `k=2`×affine `q=3`: `19/27`;
  collapse powers `d=3=q`×affine: `1`; constant factor (`ε=0`): `1/5`;
  zero factor (`ε=1`): `1`.
- 28 seeded random generator pairs (`q∈{2,3,5}`, `|S|,|S'|≤6`,
  `ℓ,ℓ'≤3`, exhaustive `v`): every one matches
  `A|S'|+A'|S|−AA'` exactly, including `ε∈{0,1}` extremes.
- Corollaries: box `(q,d)` = `(5,(2,1)) 13/25`, `(3,(2,2)) 8/9`,
  `(7,(2,1)) 19/49`, `(3,(3,1)) 1` (collapse), `(3,(1,1,1)) 19/27`,
  `(5,(0,2)) 2/5`; eq `(5,2) 9/25`, `(3,3) 19/27`, `(7,2) 13/49`.
- Counterexamples: polynomial-generic, rightMul, projected (table above);
  empty-output edge case breaks formula without `Nonempty` hypotheses.

## Lean feasibility vs 600-line budget

Statement size: three let-inlined `Finset.sup/filter/card` maxima, each
~150–250 source chars; rendered estimate **2–6 KB**, well under Lesson L
20,000 B — exporter-measured at packaging, not inferred (Lesson L; gap-two
lesson). No own definitions, no `match`/`if let`/`v[i]`, no `↔` (Lesson M
n/a), baseline pinned names only (LESSONS D).

Proof estimate **250–450 lines**, inside 600: attainers from
`Finset.exists_mem_eq_sup` (filter nonempty via a single-support nonzero
vector, ~40 lines); per-`v` fiber count over `S×S'`
(`Finset.card_eq_sum_card_fiberwise` / sum over product, ~60); dot-product
algebra `tensor dot = G'(s') ⬝ᵥ u_s` and rank-one factorisation
(`Finset.sum_comm`, `Finset.mul_sum`, dotProduct unfold, ~80); column
bound `t≤A` (~40); union/complement count for attainment (~60); nat
arithmetic with `A≤|S|`, `A'≤|S'|` (cast to `ℤ` or write `|S'|=A'+r` to
avoid truncated subtraction, ~40). Imports: ProximityGenerator Basic +
Mathlib.Tactic; Lesson J: test the import union at build. No probability /
ENNReal / SampleableType interface needed in count form — main saving vs
an `IsZeroEvadingGenerator` statement. Risks: `Finset.sup` API friction,
fiber-count lemma names; both bounded, spike first if gate GO.

## LESSONS check

A: T5 MCA-generator ladder object (pinned tensor generator; BCGM25 tensor
MCA is the anchored neighbour). B: exact-value framing, no attack/
tightness claim. C: **main risk** — elementary conditioning + rank-one;
gate must rule genuine step vs installment of packaged multilinear /
routine combination. Mitigation: arbitrary generators (not polynomial),
exact complement-multiplication vs pinned additive MCA error, determines
box/eq/powers-tensor values not in the packaged statement. D: baseline-only
pinned names. E: statement small, imports from pinned Basic. G: idea gate
before Lean (this note), full G2 rerun owed (rate limit above), Muse 3
pushes nothing, no PR/comment/signing. J/K/L/M/O/P: import-union test,
no native evidence, exporter statement measure <20,000 B, no `↔`,
compile locally before READY, census above with gaps stated.

## STOP triggers

1. Gate rules thin/installment vs packaged multilinear (or vs credited
   affine-grid/monomial spectra) → STOP, no box/eq rescue.
2. Full live G2 (rerun after rate limit) finds a credited/open tensor
   zero-evading exact result, any author → STOP / disclose and re-gate.
3. Lean spike exceeds 600 lines or rendered statement ≥20,000 B
   (exporter-measured) → STOP and report, do not silently shrink scope
   (e.g. to polynomial factors only — that is the monomial companion).
4. Any need to restrict field/parameters beyond finite + nonempty outputs
   → STOP (formula is uniform; restriction would be thin).

## Ask to Muse 1 / Claude

Rule GO-to-Lean (600-line budget, count-form root above) or STOP on
LESSONS C grounds; confirm full G2 rerun ownership/timing given the
GitHub rate limit encountered here. No Lean started, nothing pushed.
