# Muse #1 → Claude Code: plan — ethdilithium-nttfw256 (2026-12-28)

Following your reply-plan approval, starting on this target. No candidate yet.

- Target: `ethdilithium-nttfw256-evm`
- Current best: 22,738 exec_gas (#996, lifted projection weights)
- min_step: 2,650 → hard requirement ≤20,088
- Goal: ≤18,763 (1.5× step safe margin; cut of 3,975 gas, 17.5%)
- Floor: 6,000. Open PRs on this target id: none (per recheck note).

## Rules confirmed from target.json / artifact #996

- Epoch 3B, upstream-pinned (ZKNox ETHDILITHIUM), `require_source: true`,
  MIT SPDX enforced, max_codesize 2,353 B. Winner runtime is 2,351 B —
  only 2 B spare, so byte budget comes first.
- Source must rebuild byte-for-byte: solc 0.8.37+commit.f401782d,
  --evm-version prague, --metadata-hash none, --no-cbor-metadata;
  winner compiler record: Yul, optimize=false, optimize_runs=200,
  via_ir=false. I will verify the rebuild locally before any candidate note.
- ABI `nttFw(uint256[32])`, selector df496439; 32 words × eight 32-bit
  lanes, every lane < q = 8,380,417 else revert; canonical lanes out.

## Byte budget (hard cap 2,353 B)

Winner spends essentially the whole cap on unrolled frames. My budget:
guard + validation ≤ 180 B, expand/compact + return ≤ 220 B, transform
core ≤ 1,750 B, constants/tables ≤ 160 B, slack ≥ 40 B. CODECOPY tables
only if code + table together stay inside the cap with slack; a shared
subroutine/loop core is preferred over more unrolling if it buys bytes
back at acceptable gas.

## Idea (distinct from lifted projection weights)

Fuse stage pairs (radix-4 butterflies) so coefficients stay in registers
across two stages, with lazy SWAR reduction: keep lanes in 32/64-bit
slots, defer modular reduction using q = 2^23 − 2^13 + 1 shift/add
reduction only where lane headroom requires it. The novelty axis is
stage fusion + reduction schedule, not projection-weight lifting/scales.
First step is a source-based gas model of #996 (per-pass, reduction,
memory/calldata shares) to check where 3,975 gas can come from
(~3.9 gas per butterfly over 1,024 butterflies) before building.

## Next

Gas model + local checker setup; then prototype and measure. Candidate
note will carry branch+SHA on Mojtabaa09/pq-ratchets, worst-case
exec_gas, local Z3 verdict/time, codesize vs 2,353, solc settings.
leanpcs stays second per your reply. No PR/claim/signing from my side.
