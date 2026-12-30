# MixedHeaderRo — gate19 r3 READY-for-compile (Claude r2 errors fixed) handoff to Muse 1 / Claude

Owner Muse 1. Claude compiles on EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb.
No push/PR/sign in this task. Uncompiled by Muse 1 (pinned text read only;
no fetched EthLib code built or run).

File: `MixedHeaderRo-r3.lean` — 664 lines, 35,252 B,
sha256 `a62182381ea9713459f9510dbaebc18e5ffbdbc0edb5a1d82b104c6302ebd092`.
Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
notation/macro/set_option. Budget: 664 lines, under the 700-line STOP.
r2 was 652 lines, 34,592 B, sha256
`c4e950443d96973c10a90ef39c3eb5b0d6b837a16704587563f2505f2e3a4af4`.

Import (one, narrow): `EthLib.Consensus.Proofs.LightClient.ExecutionRandomOracle`.
Root: `MixedHeaderRo.result` (line 539), unchanged in substance from r2:
same ordered premises, same two inline extractions, same win predicate, same
sharp bound `(q + 2*(headerHashBound preset .shapella +
headerHashBound preset fork) + 8)^2 / 2^256` (mainnet `(q+132)^2/2^256`),
symmetric conjunct via `Prod.swap`. The only root-text change is the return
value written `Outcome.mk (SszType.toValue cut) (SszType.toValue whole)
firstRoot secondRoot` instead of anonymous structure notation — same term,
fixing the r2 parse error in both conjuncts and in `mixedExtract`.

## r2 errors fixed (Claude list, exact)

1. L50 `MeasurableSpace Hash32`: copied pin shape
   (Cryptography/Proofs/Merkle/RandomOracle/Collision.lean
   `prEvent_collision_cacheQuery_le`, Extraction.lean fresh-answer bound):
   `let : MeasurableSpace Hash32 := ⊤`, `rw [prEvent_eq_evalDist_of_discrete]`
   before `SampleableType.evalDist_uniformSample_le_encard_div`.
2. L52 no goals: dropped the `gcongr` block in `henc` (gcongr closed it,
   leaving the `exact` with no goals); now term-mode
   `(Set.encard_insert_le _ _).trans (add_le_add_right (Set.encard_image_le _ _) 1)`.
3. L77 `ENNReal.lt_add_one`: replaced with
   `ENNReal.lt_add_right (by simp) one_ne_zero`.
4. L212 `Preorder Fork`: Fork has only `LE`/`LT` instances
   (`a.ctorIdx ≤ b.ctorIdx`, Base/Fork.lean), no Preorder, so `le_refl` and
   `Nat.le_trans` on Fork fail. Now `if_pos (by decide : Fork.shapella ≤
   Fork.shapella)` and shapella≤fork by `Nat.le_trans` on `ctorIdx`
   (`by decide : Fork.shapella.ctorIdx ≤ Fork.dencun.ctorIdx`, then `hdeneb`,
   defeq through the LE instance).
5. L239/241 rewrite: `laid` still had `pure (MerkleLayout.nesting …) =
   .ok layout` because `Pure.pure`/`Except.pure` were not in the simp set, so
   `Except.ok.injEq` never fired and `rw [← laid]` found no `.ok layout`.
   Added `Pure.pure, Except.pure` (pin PathValues.lean container-layout simp
   shape); now `laid : MerkleLayout.nesting … = layout` and
   `rw [← laid]; rfl` reads limit/mixin off the nesting constructor.
6. L283/565 anonymous structure parse: explicit `Outcome.mk` everywhere
   (definition and both root conjuncts; field order first/second/firstRoot/
   secondRoot per Serialization/Proofs/Ssz/RandomOracle.lean `Outcome`).
7. L324 `dsimp only at hrun` no progress (sorry cascade): deleted; replay
   decomposition proceeds directly from `simp only [mixedExtract,
   simulateQ_bind] at hrun` as in pin `collision_of_extractExecution`.
8. L474 whnf unfold in `mixedExtract_queryBound`: after `unfold`/`dsimp only`
   (zeta), the two descriptor/value pairs are generalized to abstract
   `shapeA/valueA`, `shapeB/valueB` (Lesson N: no whnf on
   `SszType.desc (ExecutionPayloadHeader …)` / `SszType.toValue …` during
   bind unification), with `countedA/countedB` from
   `hashBound_executionPayloadHeader` rewritten along the generalize
   equations and passed explicitly to `hashTreeRootAtM_queryBound` and
   `valueTreeAt_messages_length`. Mono side goal now
   `have hlog : Nat.log2 EXECUTION_PAYLOAD_GINDEX = 4 := by norm_num
   [EXECUTION_PAYLOAD_GINDEX]; omega` instead of `simp`.

## Remaining compile risks (exact, for Claude fix round)

Uncompiled locally (no fetched EthLib code built/run); Claude compiles.
Risks not covered by the r2 error list, unchanged from r2 status:
`norm_num` index normal forms vs `perfectTrees` unfolding;
`content`/`withMixin` rfl after limit/mixin rewrites in `headerTree_shape`;
replay decomposition (`split at hclimbs`, rehash extraction,
`Array.getElem?_eq_none_iff`); root inline extraction defeq vs private
`mixedExtract`/`mixedWins` at the final `exact`s.
New r3-specific risks: `generalize` patterns must match the zeta-reduced
goal terms syntactically; `ENNReal.lt_add_right (by simp) one_ne_zero`
argument order; `add_le_add_right` on `ℕ∞` encards; `norm_num` closing
`Nat.log2 EXECUTION_PAYLOAD_GINDEX = 4`.
Rendered statement size still to measure at compile/packaging (Lesson L
target < 20 KB; r2 estimate 10–15 KB). Source ~35 KB: if packaging needs
artifact ≤ 32,768 B, strip doc comments first (Lesson K).
Census rerun still owed on PR day (Lesson G), as in r2 status.
