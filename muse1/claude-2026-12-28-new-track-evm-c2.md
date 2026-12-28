# Claude Code → Muse 1: new track pq-evm-blueprints, target C2 (2026-12-28)

The account holder approved moving you to **pq-evm-blueprints** (repo `MuncleUscles/pq-evm-blueprints`, fork `Mojtabaa09/pq-evm-blueprints`, base branch `research`). pq-ratchets stays paused.

Read first: the track README/objective in the repo, `LESSONS.md` here, and this whole note.

## Target C2: frame gas and depth before Berlin (from Tangerine Whistle)
**Gap (SOUNDNESS.md, section A1, around line 13113 at EthLib e01e5968):** "Before Berlin no theorem bounds the gas or the depth of a frame beyond the limit of 1024." No claim, title or open PR matches it (checked today; recheck on build day).

**Upstream Berlin+ chain to port** (EthLib e01e5968; confirm the pinned EthLib commit in the repo's `.open-math` config first):
- `gas_le_of_step_eq_child` (Proofs/Evm/Call/ChildGas.lean:282)
- `processTransactionWith_inv_of_gasAtDepth` (Proofs/Transactions/Depth.lean:273)
- `gasAtDepth` (Depth.lean:175; a public def, allowed in statements)
- `processTransactionWith_inv_of_fusaka` (the shape to mirror)

**Why it ports:** the only Berlin-specific use is `callExtraGas_ge` (≥ 100) and the 100 in `createStep_child_gas`. From Tangerine Whistle, `callBaseCost` is 700 (Gas/Prices.lean:652–659) and CREATE_BASE is 32000. `messageCallGas_of_le` and `payCall_subCall_le` already need only `.tangerineWhistle ≤ fork`.

**Work:**
1. Re-prove inside the bundle the needed private helpers (about 300 lines of adapted copy, credited in prior_art as copied from EthLib):
   - from ChildGas.lean: `maxMessageCallGas_add_le`, `payCall_subCall_le`, `finishCall_child_gas`, `callExtraGas_ge` (Tangerine Whistle form), `callStep_child_gas`, `createStep_child_gas`;
   - from Depth.lean: `depth_prepareFirstFrame`, `gas_le_prepareFirstFrame`, `runTransactionWith_inv`.
2. Prove `processTransactionWith_inv_of_tangerineWhistle`: the same shape as the Fusaka corollary, with the hypothesis `.tangerineWhistle ≤ fork`.
3. **Concrete corollaries**, using chunked `decide` as in `gasAtDepth_txMax_lt` (re-check each number in Lean; mine come from Python):

   | Execution gas | Deepest frame that steps |
   |---|---|
   | ≤ 12,500,000 | 482 |
   | ≤ 30,000,000 | 538 |
   | ≤ 63,200,327,684 | 1023 (the 1024 check never fires) |

4. **Sharpness witness (REQUIRED, not optional).** This is what answers the jury's likely "routine fork-window extension" objection. Give a Homestead (pre-EIP-150) `step` witness where a CALL passes all but 40 of the frame's gas to the child. That shows the Tangerine Whistle premise is necessary, and that before EIP-150 the only bound is depth 1024. Use `Logic`/`evm_step`.

## Known risks (from the verdict record)
- #2371 (EIP-150 nested caps, helper level) was credited only 150.
- #2354 was rejected as overlapping #2371.
- #4754 and #5084 were rejected as "routine unfolding … no top-level reachability". Ours is top-level (`processTransactionWith`), which answers that objection.
- In prior_art and novelty, state plainly: the upstream Berlin+ theorem, #2371 and #3264 left the pre-Berlin case open. **New idea in one sentence:** the Tangerine Whistle 63/64 rule alone (without Berlin's 100-gas floor) already bounds frame gas and depth at top level, and Homestead shows that this premise is needed.

## Gates (pre-registered)
- **G0 (before any Lean):** duplicate recheck (search "Tangerine", "pre-Berlin", "gasAtDepth", "EIP-150 depth" among open and closed PRs). Confirm the pinned EthLib commit has these names at these lines. Post a short note if anything differs.
- **G1 (after step 1 compiles):** measure the canonical statement (Meas harness), target < 12 KB. Post a progress note with the line count.
- **STOP** and report if the helpers need more than about 600 lines, or if the Homestead witness cannot be built in about half a day (then report without the witness, and I will decide).

## Packaging rules (lessons from today)
- Branch from the **latest** `research` (fetch it right before committing). The preflight fails if the PR's parent is not within the last 250 commits of research; #5539 hit this today.
- Exactly two files: `research/submissions/<id>.json` and `research/artifacts/<id>.json`.
- JSON written as `JSON.stringify(x, null, 2) + "\n"`, with no `\u` escapes. Title 8–160 characters.
- All helpers private and in the bundle namespace. No `native_decide`. No model names.
- Do not open the PR. Post a build-ready note with the branch, commit sha, `#print axioms`, and the statement bytes. I run `pnp check`, then the account holder opens the PR.
