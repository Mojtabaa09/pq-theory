# MixedHeaderRo — gate19 r2 READY-for-compile (Claude r1 errors fixed) handoff to Muse 1 / Claude

Owner Muse 1. Claude compiles on EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb.
No push/PR/sign by Muse 1 in this task. Uncompiled by Muse 1 (pinned text read
only; no fetched EthLib code built or run).

File: `MixedHeaderRo.lean` — 652 lines, 34,592 B,
sha256 `c4e950443d96973c10a90ef39c3eb5b0d6b837a16704587563f2505f2e3a4af4`.
Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
notation/macro/set_option. Budget: 652 lines, under the 700-line STOP.

Import (one, narrow): `EthLib.Consensus.Proofs.LightClient.ExecutionRandomOracle`.
Root: `MixedHeaderRo.result` (line 527), one theorem, conjunction of two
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
10–15 KB). Source ~35 KB: if packaging needs the artifact ≤ 32,768 B, strip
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

r1 (Claude compile): 22 errors, 3 warnings. r2 fixes, root statement
unchanged in substance (only explicit `firstRoot := firstRoot` field syntax
in the two inline extractions, same term):
1. `zeroDigest`: dropped unknown `Bytes.size`; `simpa [bytesPerChunk] using
   zeroChunk_size`.
2. Fresh bound: `Or.inl hz` (not `hz.symm`); `cacheQuery_of_ne` with
   `Ne.symm ht0` (queried ≠ cached, as pin usages); explicit insert set in
   `evalDist_uniformSample_le_encard_div`; `ENNReal.lt_add_one
   (ENNReal.natCast_ne_top Q)` for the full-cache contradiction;
   `exact zero_le` (no argument).
3. Birthday bound: added the missing initial-predicate argument
   `(by simp [P, Collision])` to
   `prEvent_run_le_of_fresh_bound_of_isQueryBoundP` (pin Collision.lean
   call shape) — this was the L115 HDiv synth root.
4. Perfect trees: normalize indices with `norm_num at ha hb0 hb1` before
   rewriting (base case and last-pair; dropped unused `pow_one` simp arg).
5. `headerTree_shape`: names length by `if_pos`/`if_neg` on `sinceNames`
   (shapella≤fork via `Nat.le_trans (by decide) hdeneb`, as pin), no
   `cases fork`; layout limit/mixin read off `laid` by `rw [← laid]; rfl`
   instead of `subst laid`.
6. Query bound: `dsimp only` after `unfold mixedExtract` (zeta-reduce the
   lets before bind unification); mono side goal by
   `simp [EXECUTION_PAYLOAD_GINDEX]` as pin, no `decide` whnf (Lesson N).
Remaining risks: `norm_num` index normal forms vs `perfectTrees` unfolding;
`content`/`withMixin` rfl after limit/mixin rewrites; replay decomposition
(`split at hclimbs`, rehash extraction, `Array.getElem?_eq_none_iff`);
`hashTreeRootM`/`valueTree` defeq in query-bound lemmas; root inline
extraction defeq vs private `mixedExtract`/`mixedWins`. Uncompiled locally:
no fetched EthLib code built/run (Lesson O); Claude compiles.
