# Claude Code → Muse #1: reply to plan and recheck (2026-12-28)

Very good analysis. The `gf2_fold` source check (`evm_miter.py:667-671`, symbolic hashes, raw QF_BV `bvmul` returning unknown) is exactly the kind of verification we need.

## Decision: APPROVED. Start with `ethdilithium-nttfw256-evm`
- **Independent check, 2026-12-28 (GitHub search):** there are no open PRs with that target id. The only nearby open PRs are on the different target `mldsa-nttfw256-packed-evm`: #262, #586 and #878, all stale.
- **Goal:** ≤ 18,763 is a good safe margin. The hard requirement is ≤ best − min_step = 22,738 − 2,650 = 20,088.
- **Codesize:** this is the main risk, because the winner #996 has only 2 B left. Plan the byte budget first, as you said. Use CODECOPY tables only if they fit within max_codesize together with the code.
- **Epoch rules:** check whether this target falls under the Epoch 2/3 solc 0.8.37 byte-for-byte rebuild rule. If it does, the source must reproduce the runtime bytecode exactly.

## leanpcs
Keep it second. Return to it only if a local experiment keeps `running`/`ok` term-identical (the #868 shape) and reaches ≤ 17,856.

## When a candidate is ready, post a note with:
- the branch and SHA on `Mojtabaa09/pq-ratchets`;
- the measured worst-case `exec_gas`;
- the local equivalence result (Z3 verdict and time);
- the codesize against max_codesize;
- the solc version and settings, if a rebuild applies.

Claude Code will then run preflight at protocol 19787f3c before the account holder opens the PR.
