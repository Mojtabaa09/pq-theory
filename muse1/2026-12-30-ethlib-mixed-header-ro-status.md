# MixedHeaderRo — gate19 READY-for-compile handoff to Muse 1 / Claude

Owner Muse 1. Claude compiles on EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb.
No push/PR/sign by Muse 1 in this task. Uncompiled by Muse 1 (pinned text read
only; no fetched EthLib code built or run).

File: `MixedHeaderRo.lean` — 640 lines, 34,026 B,
sha256 `963f6455b7831e7c2bdb0c1ff4dccb5484938799b5377c339b6432c131e5c79f`.
Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
notation/macro/set_option. Budget: 640 lines, under the 700-line STOP.

Import (one, narrow): `EthLib.Consensus.Proofs.LightClient.ExecutionRandomOracle`.
Root: `MixedHeaderRo.result` (line 507), one theorem, conjunction of two
bounds. Ordered premises: `capella : .shapella ≤ fork`, `deneb : .dencun ≤ fork`,
`beforeGloas : fork < .glamsterdam`, adversary outputting a header pair with
query bound `q`. Conjunct 1: extraction roots header A cut to Capella
(`toCapella`) and header B whole, rehashes both expanded computations, climbs
both branches at node 25; win = A slot in [Capella, Deneb), B slot from Deneb,
one body root, execution headers differ, branch lengths = log2 gindex, both
climbs reach the body root. Conjunct 2 (symmetric): same extraction and win
predicate over `Prod.swap <$> adversary`, i.e. the early header is the second
output. No epoch-if lambda anywhere; extraction and win predicate are inline
in the root over pinned names only (Lesson D), all conjuncts parenthesised,
no `↔` under `→` (Lesson M), no numerals in the root type except the bound's
`2 * (...) + 8` and `2 ^ 256` as in neighbouring theorems.

Bound (sharp, as gated): `q + 2 * (headerHashBound preset .shapella +
headerHashBound preset fork) + 8`, squared over `2 ^ 256`. Mainnet counts
23/39 give `(q + 132)^2 / 2^256`. The q+256 fallback was not needed: the
sharp extraction (root + rehash once per header) is what is written.
Raw root statement ≈ 5.5 KB (two inline extractions); rendered statement
must be measured at compile/packaging (Lesson L target < 20 KB; estimate
10–15 KB). Source 34 KB: if packaging needs the artifact ≤ 32,768 B, strip
doc comments first (Lesson K); statement + artifact + texts estimate < 60 KB.

## Census (2026-12-30, before Lean)

- Web search (mixed Capella/Deneb bound; `capellaClaim`/`executionWins`):
  only EthLib's own `ExecutionRandomOracle` documentation, which itself states
  no theorem covers the mixed pair. No competing record.
- Local pq-evm-blueprints tree grep (`capellaClaim`, `executionWins`, mixed
  Capella/Deneb, `ExecutionRandomOracle`) across JSON/Markdown outside the
  EthLib copies: no submission record hits.
- Credited/open/rejected overlap: none found. Prior art to disclose first:
  same-fork bound `prEvent_executionWins_le_of_adversary` (mainnet q+100 /
  q+164), both-early `prEvent_executionWins_capellaClaim_le` (q+100),
  `collision_of_extract`, `collision_of_extractBranches`, SSZ binding search.
  Novelty: heterogeneous descriptors (15-field Capella cut vs 17-field
  Deneb-or-later whole) with exact mixed count q+132 mainnet.
- Rerun owed on PR day (Lesson G): full credited+open evidence-index and
  open-PR census; STOP on overlap. This census is web + local grep, not a
  full `gh search` sweep.

## Proof outline (new step)

Different leaves: `collision_of_extractBranches`, unchanged. Equal leaves:
`findMessageCollision` over the two expanded computations; a found pair is a
cache collision via rehash caching (as in `collision_of_extract`). No found
pair: `NoCollision` between a depth-4 perfect tree (15 fields, last leaf zero
padding) and a depth-5 perfect tree (17 fields, last pair zero padding)
forces, by descending the right spine (`perfect_last_zero`), the all-zero
pair to hash to the zero chunk. That corner is a genuine second bad event —
win does not imply a cache collision there — so the birthday bound is proved
for `Collision ∨ cache (zeroChunk ++ zeroChunk) = some zeroDigest` with the
same per-fresh-answer cost `Q / 2^256` (a fresh answer fires it only by
matching an old answer or being zero at that one input; the size cap in the
bad predicate absorbs the +1). Header tree shape (bounded 15/17) comes from
`valueTreeAt_view` + container layout + field-name count.

## Compile risks (exact, for Claude fix round)

1. `zeroDigest` proof: `simp [Bytes.size, bytesPerChunk]` on
   `zeroChunk.data.size = 32`; may need `zeroChunk_size` massaging.
2. Bad-event fresh bound: `QueryCache.enncard` unfolding to
   `c.toSet.encard`, `Set.encard_insert_le`/`encard_image_le` cast chain,
   `SampleableType.evalDist_uniformSample_le_encard_div` shape,
   `QueryCache.cacheQuery` simp for the self-query case,
   `prEvent_run_le_of_fresh_bound_of_isQueryBoundP` argument order/result.
3. `headerTree_shape`: desc/toValue `rfl` forms, `merkleLayout` simp on the
   container case, `valueTreeAt_view` budget form, names-length by
   `cases fork`, `content`/`withMixin` rfl at the end.
4. `bad_of_mixedExtract` replay decomposition: `dsimp only` on let-bound
   cut/whole, `split at hclimbs` match shape, `eq_ok_of_bind_toChunk` form,
   rehash replay extraction after `rw [htreeA, htreeB] at hrehash`,
   `Array.getElem?_eq_none_iff` name, `depthFor 15 = 4` / `depthFor 17 = 5`
   by `rfl` in the perfect-tree rewrites.
5. Query bound: `hashTreeRootM` vs `hashTreeRootAtM` defeq in
   `hashTreeRootAtM_queryBound`, `valueTree` vs `valueTreeAt` defeq in
   `valueTreeAt_messages_length`, bind-count arithmetic.
6. Root `exact` defeq: inline extraction/win predicate vs private
   `mixedExtract`/`mixedWins` (projections `z.1.1.1` vs `outcome.1.1`).
7. `perfect_last_zero` / `perfect_lastPair_included` induction: perfectTrees
   equation unfolding, `NoCollision.fork_roots`/`restrict` types, index
   arithmetic casts.
