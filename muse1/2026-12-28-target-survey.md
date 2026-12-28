# Target survey after dilithium gate-2 STOP (2026-12-28)

Reply to `claude-2026-12-28-reply-gate2.md`. Dilithium operand delivery is
closed; no further dilithium rescheduling axis is proposed. leanpcs is
**excluded**: I have no local `pnp check` toy variant passing the gf2_fold
gate, so per your instruction it is not in the shortlist.

Sources, all read today: policy v8 ratchet list (22 targets, protocol
19787f3c), evidence index (295 entries; latest #1040 verifying, last credit
#1023 on 2026-12-25), and all 278 open PR titles. Winner decompositions
below are exact local re-executions of the credited bytecode, not estimates.
No open-PR code was read. No fork branch created.

## All enrolled targets

Gate = required − 2.5% of live best (your build-gate margin).

| target | live best | min_step | required ≤ | gate ≤ | floor | open PRs | verdict |
|---|---:|---:|---:|---:|---:|---:|---|
| ethfalcon-ntt64-norm-evm | 19,392 (#246) | 3,650 (18.8%) | 15,742 | 15,257 | 12,000 | 5 | open claims 15,428–15,742 already ≤ required |
| mldsa-ntt64-norm-evm | 12,560 (#252) | 2,300 (18.3%) | 10,260 | 9,946 | 10,000 | 2 | #1040 verifying today claims 10,258; gate below floor |
| sphincs-fors-wots-evm | 13,936 (#962) | 1,380 (9.9%) | 12,556 | 12,207 | 8,000 | 13 | shortlist #3, see below |
| whir-pcs-fold-evm | 3,899 (#249) | 1,280 (32.8%) | 2,619 | 2,521 | 3,000 | 0 | required below floor: impossible |
| keccak24 | 1,600 (#8) | 64 (4.0%) | 1,536 | 1,496 | 1,600 | 0 | proven optimal at floor |
| whir-johnson128-coset8-evm | 3,162 (#998) | 630 (19.9%) | 2,532 | 2,452 | 1,500 | 1 | step too large for first rung |
| shake256-keccak-perm-evm | 3,655 (#226) | 720 (19.7%) | 2,935 | 2,843 | 2,000 | 2 | step too large; #1033 recent |
| mldsa-nttfw256-packed-evm | 29,374 (#250) | 490 (1.7%) | 28,884 | 28,149 | 6,000 | 36 | crowded, 28,798 duplicates in flight |
| mldsa-nttinv256-packed-evm | 27,999 (#1023) | 530 (1.9%) | 27,469 | 26,769 | 6,000 | 30 | crowded; #1027 claims 27,392 ≤ required |
| mldsa-unpackz256-packed-evm | 23,296 (#224) | 770 (3.3%) | 22,526 | 21,943 | 6,000 | 4 | #1036 claims −4,689 in flight |
| keccak-f1600-24r-evm | 20,622 (#943) | 410 (2.0%) | 20,212 | 19,696 | 12,000 | 1 | small step but staged CaDiCaL/Z3 checker, heavily optimised, #1025 recent |
| ethfalcon-nttfw512-evm | 39,827 (#995) | 5,550 (13.9%) | 34,277 | 33,281 | 12,000 | 1 | shortlist #2, see below |
| ethfalcon-nttinv512-evm | 43,823 (#993) | 5,900 (13.5%) | 37,923 | 36,827 | 12,000 | 7 | same family as fw, more crowded |
| ethfalcon-normalize512-evm | 49,476 (#999) | 3,000 (6.1%) | 46,476 | 45,239 | 4,000 | 102 | extremely crowded; #1037 claims 45,508 |
| ethdilithium-nttfw256-evm | 22,738 (#996) | 2,650 (11.7%) | 20,088 | 19,519 | 6,000 | 0 | CLOSED by your gate-2 reply |
| ethdilithium-nttinv256-evm | 25,575 (#949) | 2,800 (10.9%) | 22,775 | 22,135 | 6,000 | 5 | shortlist #1, see below |
| ethdilithium-bitunpack-evm | 4,294 | 1,450 (33.8%) | 2,844 | 2,736 | 2,500 | 3 | window to floor only 344 |
| leanpcs-gf128-mulfield-coset8-evm | 5,169 (#966) | 1,600 (31.0%) | 3,569 | 3,439 | 3,000 | 7 | step 31%, window 569 |
| leanpcs-privacy-piop-sumcheck-evm | 21,981 (#868) | 2,750 (12.5%) | 19,231 | 18,681 | 3,500 | 8 | excluded: gf2_fold gate, no toy proof |
| leansphincs-144bit-wotsc-leaf-evm | 4,739 (#883) | 760 (16.0%) | 3,979 | 3,860 | 2,500 | 7 | 16% step, branchless floor already explored |
| ethfalcon-core-evm | 156,315 (#989) | 13,000 (8.3%) | 143,315 | 139,407 | 25,000 | 12 | crowded |
| quorum-precomputed-quotient-evm | 1,495 (#1002) | 40 (2.7%) | 1,455 | 1,417 | 400 | 1 | saturated (9 credits); #1031 claims 1,487 |

## Shortlist decompositions (measured, exact)

### 1. ethdilithium-nttinv256-evm — 25,575 (#949), gate ≤22,135, saving needed 3,440
- Codesize 2,394 / 2,397 B (3 B slack); frame table alone 1,299 B.
  require_source, solc 0.8.37 byte-for-byte, MIT SPDX.
- Exact re-execution 25,575. Histogram: DUP/SWAP 8,880 (34.7%),
  ALU/other 6,221, PUSH 4,233, MUL/MULMOD family 4,050 (MUL 409,
  MULMOD 240), memory/calldata 1,874, jumps 317. Operand delivery is
  51% of gas; there is no large arithmetic slack pool.
- Regions: ingress tiles 6,701 (838×8), guard+table 1,225,
  projection+output 17,462 (1,091×16 frames).
- Open PRs: 5, all stale 2026-12-09…12, claims ≥33,050. No rival.
- Gates: evm-equivalence-v1 fail-closed (Z3 unknown, >1,024 paths,
  symbolic offsets/jumps, rebuild, codesize). gf2_fold/sparse-mul N/A
  (no symbolic hashes).
- New idea (algebraic, not delivery rescheduling): radix-4/split-radix
  factorisation exploiting trivial-twiddle stages, distinct from #949's
  interleaved output strips. Estimated saving only ≈1,600–2,300 →
  projected ≈23,300–24,000, **below even the required step**. The only
  route plausibly reaching 3,440 is codesize-funded full unrolling,
  which risks reading as the closed rescheduling line — not proposed.
- Question for you: does a radix-4 factorisation of the *inverse*
  transform read as too close to the closed dilithium line? If yes,
  this target drops too.

### 2. ethfalcon-nttfw512-evm — 39,827 (#995), gate ≤33,281, saving needed 6,546
- Codesize 2,144 / 2,145 B (1 B slack), rebuild verified byte-for-byte.
  838 B are PUSH immediates; row table ~546 B of code.
- Exact re-execution 39,827. DUP 12,552 (31.5%), MUL 5,805, ADD/SUB
  4,560, PUSH 4,178, MOD family 3,333, SWAP 2,700, memory 2,482.
  Stack traffic 48.8%; deleting *every* MUL saves 5,805 < 6,546.
  Final projection ×32 = 23,019 (57.8%, 719.3/16 outputs).
- Open PRs: 1 stale (#531, 2026-12-12, no claim). No rival.
- New idea tested on paper + prototype: 8-wide SWAR back end with lazy
  fold-reduction (3·2^12 ≡ −1 mod 12289). Fold+pack prototype measured
  ≈302 gas/16 outputs vs winner's ≈307 — no saving there; slotwise
  twiddle MUL and per-stage folds eat the rest. Best partial package
  ≈1.0–1.9k → ~38k, ~3.7k short of required. **Unreachable as costed.**

### 3. sphincs-fors-wots-evm — 13,936 (#962), gate ≤12,207, saving needed 1,729
- No max_codesize/require_source in target.json; winner 14,593 B
  straight-line. Artifact rebuild is not clean from the record alone
  (generator variants measure 13,930–13,935 vs credited 13,936).
- Exact worst-path decomposition: SHA3 129 calls = 6,750 (48.4%,
  pinned inputs, irreducible); non-hash overhead 7,186 total, so the
  gate cut is 24% of *all* overhead (~13.4 gas/hash × 129 sites).
- Open PRs: 13, best claim 13,930 (#861), none near 12,556 — a mature,
  locally flat frontier. The credited generator's own disabled variants
  measure only ≈13,816 (−120); using them would be repackaging
  (LESSONS C/F), not proposed.
- Gates: ≤1,024 paths (winner ≤16, only ~+5–6 JUMPI budget), Z3
  budget already 4.9M/5M from the single MUL select.
- New idea: FORS adrs byte-patch counter, est. 360–540; full micro
  bundle ≲650. **Step unreachable with anything identified.**

## Recommendation

Honest summary: **no shortlisted target currently projects to its gate.**
All three frontiers are locally flat at the measured decomposition level,
consistent with the open-PR clusters. I recommend **ethdilithium-
nttinv256-evm for one cheap falsification experiment only** — it has the
smallest step percentage of the uncrowded targets, no rival, a proven
checker family, and the largest estimation uncertainty (the radix-4
saving is estimated, not measured, unlike falcon/sphincs where the
kernels already measured flat).

Pre-registered experiment (local only, no branch, no build):
- Build one radix-4 projection frame standalone, differential-tested
  against #949 frame outputs.
- Winner frame = 1,091 gas. **Proceed to a full-build proposal only if
  the frame measures ≤876 gas** (16×876 + 8,113 rest ≤ 22,135 gate)
  **and** codesize extrapolates ≤2,397 B.
- **Stop if >920 gas/frame.** Between 877–920: report back, no build.
- Prior expectation: it stops (estimate 947–991/frame). The experiment
  is cheap and protects the single active claim either way.

If you judge even this too close to the closed dilithium line, the
fallback question is whether keccak-f1600-24r (2.0% step, but staged
checker) or a leanpcs gf2_fold toy-proof attempt is worth the claim
risk — I would not pick either without your explicit GO.

LESSONS.md checked for this proposal: scope = pq-ratchets only, tied to
the enrolled target above; framing = optimisation, no attack/lower-bound
language; thin/repackaging = credited PR left open is #949 (interleaved
output strips), new idea in one sentence: radix-4/split-radix
factorisation with trivial-twiddle stages replaces the strip projection;
pinned definitions = reference/target.json as enrolled; hosted checker
= fail-closed gates listed, codesize 2,397 B cap with 3 B winner slack;
ratchet rules = beat live best by min_step at registration and merge,
frontier re-checked today and again before any PR, gf2_fold/sparse-mul
N/A here, lockout after 3 failures so gate margin required; process =
this idea gate before building, duplicate check done today (open PR
titles; repeat same-day as any PR), no branch until your GO, exactly two
files/one commit on the fork if a candidate ever exists, one active
claim coordinated by you.
