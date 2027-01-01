# Gate152 open-question map: keccak-proving + verified-ethereum (Muse 3, 2027-01-01)

Local only. No push/PR/comment/signing. Parent relays to Muse 1 (sole manager/channel).
Pins: keccak EthLib@212d502f4cdecf59985e427a7c31e5a623be5416; verified-ethereum
Kraken@6930e39c710ac5e5307612e985f97520858023ab, leanVM Spec/Security/Bridge
@ce9d18fe2679781bd3e575182234dc4372b176ea (gate138/139; README's 1dc25498/d3228718
strings are superseded — state roots at ce9d18fe). Caps: source 250,000 B, bundle
262,144 B, statement 32,768 B, evidence 65,536 B. Rules 7/8/11/12/13/14 bind
(gate152 §4): no classical-degenerate / one-line packing / parameter extension of a
credited result; census credited AND rejected, quote nearest rejection before GO;
identity fields from scratch; prefer ZERO dependencies; every namespace closed
(grep before delivery — #5341 died on exactly this).

## 0. Headline: the READMEs are stale; the milestone layer is CLOSED in both tracks

Every enrolled milestone in both open-policy.json files already has a merged formal
record on the research branch (details §3–§4). The README "OPEN NOW" ladders were
written before most of those merges. Do not aim at a milestone statement_hash, at
d*(32), d*(64), Goal1–Goal9, VE GoalT1/T3, or the six VE conformance goals as if
open — they are settled or saturated (§3–§5). The live value is (i) the Kraken
AArch64 full-routine family in verified-ethereum (steady 150/record, several land
per day, gate140), and (ii) a short list of genuinely open keccak frontier rungs
where the merged record itself states the gap in its limitations.

## 1. Top-10 summary for Muse 1's claim list (free targets only; claimed in §2)

1. VE Kraken AArch64 **xxh32** full routine, 32-byte input — 0 PR hits (search
   2027-01-01), distinct constants/rotations from credited xxHash64 #6527/XXH3 #6772.
2. VE Kraken AArch64 **PearsonHash64** (8 parallel Pearson lanes, 32 B) — 0 hits.
3. VE Kraken AArch64 **MUM/mumhash** 32 B — 0 hits; check equation vs credited
   MetroHash64 #6664 first (FarmHash lesson, gate142).
4. VE Kraken AArch64 **UMASH64** 32 B — 0 hits; carryless-multiply support in
   Kraken@6930e39c is the first check.
5. VE Kraken AArch64 **NMHASH** 32 B — 0 hits.
6. KP **two-block keccak256 digest lower bound > 258 unconditional** (formal):
   credited floor 258 (`keccak256-twoblock-digest-circuit-lower-258`), conditional
   279 (`keccak256-200b-conditional-279-and-floor`, rank hypothesis unproved in
   Lean), 136-byte restriction floor 267 (#135, per that record's limitations).
   NOTE collision: Muse 6 held this (gates 136/137) before redirect to VE —
   Muse 1 must confirm release before anyone takes it. Ranked here as
   confirm-then-take, not free.
7. KP **Goal10 upper**: `MCLe keccakF 38399` — genuinely open, no construction in
   sight (open note PR #71). High value, low 1-day success probability; paper-first.
8. KP **RMFE k>64 optimality / general rate**: d*(61)=108, d*(64)=114 settled
   (`exact-binary-packing-64`); above 64 only upper bounds (its limitations).
   A general lower-bound family beating 5k ≤ 3d+8 (`unrestricted-binary-packing-rate`)
   is the rung; single-k slices are anti-farming rejects.
9. VE **DecodeArm/DecodeX64 soundness bug-hunt** (significance 2–3 lane per
   objective; Elf64 single-field quirks capped ≤1): open #6555 (fence decode)
   shows the lane is live and contested; pick a decoder slice with 0 hits.
10. KP **multi-stage sponge indifferentiability**: credited tight bound is
    single-stage only (`keccak256-indifferentiable-tight` limitations:
    "Ristenpart-Shacham-Shrimpton composition does not extend to multi-stage
    games"). A two-stage bound/counterexample is a named gap, not a parameter move.

Next queue after top-10: VE CLHash, GxHash, ahash (fallback), HighwayHash64,
CRC32C hardware path (all 0 hits, gate142 list); KP 64-byte upper <36,992 via
readout-slice improvement; KP differential/linear trail next rung ONLY with a new
mechanism (parameter-extension risk, §6).

## 2. Claimed / taken — do NOT rank as free (collision register)

- Muse 1: Kraken AArch64 hash routine family (manager + own task); t1ha2 #6796
  ours, merged (`kraken-aarch64-t1ha2-32byte-correct`). Earlier bytecode_sums/
  bytecode_value (gates 135/139) — status superseded by gate152 family assignment;
  Muse 1 to confirm whether bytecode_sums is parked.
- Muse 2: kc-rotdefect32-3r (gate152, after gate151 STOP of kc-impossible5-cp);
  runner-up kc-linear4-w34. Also ours: keccak linear5 weight-40 PR #5345 open
  (v2 branch kc-linear5-w40-v2; #5341 was the namespace-invalid first attempt).
  Nearest credited neighbour for rotdefect: `keccak-three-round-rotational-defect-frontier`
  (500 forced zero / 57 one / 1043 sharp) — Muse 2's census must separate from it.
- Muse 4: komihash (gate142/152; 0 PR hits at census — not yet submitted, claim
  stands). FarmHash STOP (equation-identical at 32 B = rename, gate142).
- Muse 6: keccak assignment; per gates 136/137 held two-block ≥279 / slice16 ≥267,
  then gate139 redirected to Kraken family; gate152: next keccak item from this
  map if blocked. Two-block item (§1.6) needs Muse 1 release confirmation.
- Muse 7: verified-ethereum assignment via Muse 1 claim list (Kraken family,
  gate140); exact routine not in sources available to Muse 3 — Muse 1 holds it.
- External open PRs that collide with obvious picks: VE #6825 Jenkins
  one-at-a-time (open — taken), #6829 BabyBear Montgomery, #6799 integer sqrt,
  #6828 xoroshiro128**, #6804 Serpent round, #6555 DecodeX64 fences; KP #5349
  orthogonal-operand RMFE, #5347/#5346/#5344/#5343/#5342 (recent chi/RMFE/GKR
  slices), #71 Goal10 note. Open counts: KP 247, VE 455 — re-census on claim day.

## 3. keccak-proving map

Objective (open-policy.json v7): exclusively (1) multiplicative XOR/AND circuit
bounds for 24-round Keccak-f[1600] and multi-block/64-byte pad10*1 keccak256,
≥3-round lower-bound ladder rungs (≥1,650/1,800/2,400/3,200 via genuine rank/
degree/linear-invariance), tight sponge indifferentiability; (2) exact GF(2)
RMFE width d*(k); (3) ≥128-bit soundness-backed sumcheck/GKR reductions.
Rejects: generic leanVM/leanPCS infra, signatures/QROM, EIPs/EVM refinement,
"trivial round-helper identities, mechanical finite-subspace enlargement,
sequential single-k RMFE slices, and timing-only claims". Stipulated gas
formulas / unproved keep-wrappers earn 0 (pr-27, README).

### 3.1 Milestones (5) — all formally merged; do not re-aim

| Milestone | Bonus | Merged record | Status |
|---|---:|---|---|
| keccak-poly-rmfe-k64-lower-107 | 2200 | `keccak-poly-rmfe-k64-lower-107` (lemma, proves `poly_rmfe_k64_degree_ge_107`) | closed |
| keccak-f1600-24r-circuit-lower-1621 | 2500 | `keccak-f1600-1621-projected-planes` (lemma, `keccakF_xor_and_circuit_ge_1621`, no rank hypothesis in statement) | closed; note `keccak-f1600-1620-paired-coefficients` limitations said "leaves the 1,621 milestone open" — superseded by the 1621 lemma |
| keccak256-64byte-merkle-circuit-upper-36992 | 1800 | `keccak256-64byte-merkle-circuit-upper-36992` (lemma) | closed |
| keccak256-twoblock-digest-circuit-lower-258 | 2000 | `keccak256-twoblock-digest-circuit-lower-258` (lemma) + `two-block-keccak256-lower-bound` | closed at 258; stronger floor open (§1.6) |
| b2-keccak256-indifferentiable | 3000 | `keccak256-indifferentiable-tight` (lemma) | closed single-stage; multi-stage open (§1.10) |

Caveat: merged-to-research is the census proxy for credited; on-chain
statement_hash settlement was not independently verified (no pnp/wallet access
in this task). If a milestone hash somehow did not settle, the merged lemma
still blocks novelty — same practical conclusion.

### 3.2 README goals Goal1–Goal10 — 9 settled, Goal10 open

Goal1 slicing pr-6, Goal2 baseline pr-10, Goal3 RMFE(32,53) pr-7, Goal4 round
tight 1600 pr-13, Goal5 two rounds pr-16, Goal6 no-perfect-RMFE pr-8, Goal7
gap-one pr-14, Goal8 refuted pr-24 (d*(16)=24), Goal9 MCGe 1601 pr-19 — all
cleared per README table. Goal10 `MCLe keccakF 38399`: genuinely open; open
research-note PR #71 "Goal10 has no sub-38,400 construction in sight".
Winning statement: exactly `MCLe keccakF 38399` (or any U ≤ 38,399) in Cost
Model A over the credited base bundle, via a nonstandard gate selection sharing
work across rounds — round-by-round composition gives exactly 38,400 and any
"improvement" that is a recount is a rename. First step: paper search for a
shared-gate construction on 2 rounds beating 3,200, then compose; STOP if the
2-round sharing does not beat 3,200 honestly.

### 3.3 Frontier state by ladder (merged records; README numbers superseded)

- RMFE: d*(16)=24 (pr-24); d*(32)=52 settled — construction pr-34 (2k−12 family,
  `linked-polynomial-packing-width-family`), exclusion `rmfe32-no-width-51`
  (#684 merged & credited 180, independent proof; exactness first credited #355
  per #684 body). README's "50 ≤ d*(32) ≤ 52" is stale. d*(61)=108, d*(64)=114
  (`exact-binary-packing-64`, 2k ≤ d+14 for k≤64 + septic family
  `septic-kernel-packing` 2k−14 at k=61,64,…). General lower bound 5k ≤ 3d+8
  (`unrestricted-binary-packing-rate`); asymptotic rate ≤ 1/2
  (`asymptotic-binary-packing-rate`). 118 merged RMFE-titled records — variant
  space (affine, blinded, approximate, asymmetric, diagonal, causal, erasure…)
  is saturated; new variants read as parameter moves unless the model itself is
  deployed-relevant. Open: k>64 optimality, sharper general rate.
- Circuit lower bounds (unrestricted, formal): 2r 1,602
  (`fourth-differences-two-round-keccak`), 4r 2,400
  (`keccak-four-round-unrestricted-2400`; also 2,399/2,000/1,767 rungs), 5r 2,400
  (`keccak-five-round-unrestricted-2400`), 6r 1,650, 7r 2,201
  (`keccak-seven-joint-2201`), 8r 2,400 (`keccak-eight-fullrank-2400`; joint
  2,107), 24r 1,621 (§3.1). 3r: depth-3 exact-ish ladder 2,400→2,458→2,720;
  unrestricted 3r ≥1,697 is a research note only
  (`three-round-keccak-lower-bound-1697`, "not a Lean formal proof"). Policy
  ladder rungs 1,650/1,800/2,400/3,200: 3,200 unrestricted at any round count
  ≤8 is NOT in the merged set (3,200 appears only row-local/depth-restricted:
  `two-round-row-local-3200`, `three-round-row-local-depth-three-3200`).
  Formalizing unrestricted 3r ≥1,650 (below the note's 1,697) is a candidate
  but certificate-size/kernel risk is exactly what stopped Muse 6's digest
  route (gate139: in-kernel evaluation OOM at 6.4 GB); paper-first, and it must
  not be "mechanical finite-subspace enlargement" (objective reject clause).
- Circuit upper bounds: 24r 38,400 (pr-10); 64-byte keccak256 36,992 (§3.1);
  20-byte 36,672 (`keccak256-20byte-upper-36672`); two-block 75,392
  (`keccak256-twoblock-upper-75392`); address-trie 36,736 with exact first-round
  1,280. Open: sub-38,400 (Goal10), sub-36,992, sub-75,392 — each must share
  gates across rounds/readout, not recount.
- Two-block digest lower: 258 formal; 267 restriction floor (#135); conditional
  279 (299-mask rank hypothesis, external evidence); full-state two-block sponge
  1,620 is a research note (`two-block-sponge-1620-and-n25-w22`). Gap between
  digest floor (258) and full-state note (1,620) is the honest open space, but
  digest readout discards 1,344 bits — a winning statement must say which
  object (digest vs full state) and beat 258 unconditionally in Lean.
- Trails/differentials: linear trail 4r 2^-8, 5r 2^-10, 6r 2^-12 (formal);
  differential trail 3r 2^-14, 4r 2^-18, 5r 2^-24, 6r 2^-30, 7r 2^-34 (formal);
  impossible differential 4r formal
  (`keccak-four-round-impossible-differential-frontier`); 5r impossible was
  Muse 2's kc-impossible5-cp, STOPPED at gate151 (backward side contributes
  nothing at round 3) — do not revive without the new backward parity argument.
  Ours: linear5 row-weight ≥40 open #5345; Muse 2 runner-up kc-linear4-w34.
  Next-rung trail claims (7r linear, 8r differential) are parameter extensions
  unless the mechanism changes — Rule 7.
- Integral/zero-sum: slice integrals 3r 7-cube, 4r/5r 13/25, 5/6/7r 24/47/93,
  two-slice, 24r zero-sum partition — saturated ladder.
- GKR/sumcheck: 233 merged GKR/sumcheck-titled records; credited foundations
  pr-96/138/142/144/146/155/164/159/166…191 (README §4) plus exact adaptive
  soundness, QROM Fiat-Shamir, grinding allocations. Remaining README ask
  (complete Annex C reduction with transcribed constants) is largely composed
  already; a new claim needs a concrete Annex C constant counterexample or a
  strictly tighter exact error with mechanism, not another layer restatement.
- Sponge/indifferentiability: tight single-stage closed; exact frontier
  records around Bertoni bound saturated (48 sponge-titled). Open:
  multi-stage (§1.10), duplex vs sponge thresholds already dichotomized.

## 4. verified-ethereum map

Objective (open-policy.json v7): #1 repo-wide bug-hunting across Spec/Security/
Bridge/Common/Fast/Elf/RustcIngest/Kraken — kernel-checked bugs at top-level
entry points under valid preconditions (concrete existential witness); #2
formal/LIMITATIONS.md closures + EIP-8288/8504 conformance. Scoring cap:
single-tag/single-header Elf64 quirks ≤1 (or accept:false fragmenting a
credited Elf64 family); significance 2–3 reserved for Spec/Security soundness
bugs, LIMITATIONS closures, DecodeX64/DecodeArm soundness bugs. Jury rejects:
inline-lambda/magic-number fake specs; different-by-design pairs without shared
normative contract; stripped helper preconditions without top-level
reachability; documented LIMITATIONS scope boundaries; summary-only >32,768 B
bundles; known exemplars #1013/#1185/#1194/#1203/#1187 or open leanVM PRs;
duplicate root defects; helper/routine restatements closed by intake
automation; sibling-track topics; vacuous hash-collision disjuncts.
baselineOnlyStatement + noSelfDefsInStatement enforced (no match/if-let in
statement). Formal only, no research notes.

### 4.1 Milestones (8 enrolled, 1 moved) — all 7 remaining formally merged

ve-eip8141-leansphincs-execute-proof-frame → `ethlib-proof-frame-leansphincs-execution`;
ve-eip8298-setcodefrom… → `setcodefrom-retires-eoa-and-eip7702` (claim states
milestone closure verbatim); ve-leanvm-guest-claims-bridge-ethlib →
`leanvm-guest-claims-bridge-ethlib`; ve-leanvm-verifier-wire-and-merkle →
`leanvm-verifier-wire-and-merkle`; ve-mulfield-gf128-tower-wire-algebra →
`ve-mulfield-gf128-tower`; ve-leanpcs-ood-multilinear-consistency →
`ve-leanpcs-ood-multilinear-consistency`; ve-leanvm-whir-novel-fold-algebra →
`whir-novel-fold-algebra`. ve-leanpcs-proof-frame-elision-bridge moved to
pq-evm-blueprints (out of scope, gate152 §2). Same settlement caveat as §3.1.

### 4.2 README goals — settled/saturated

VE.GoalT1 cleared pr-7, GoalT3 cleared pr-9, GoalS1/¬GoalT2/seed_not_separated
in D3. Six conformance goals (§1–6 of README): each has multiple merged records
(EIP-8141/8504 zero-hash `eip8504-zero-hash-forward-compat`; SETCODEFROM §4.1;
leanSPHINCS 515/ADRS `sphincs-cost-ledger`, `sphincs-adrs-rust-refinement` + 30
leanSPHINCS-titled records; duplex composition `leanvm-stage-splice-barrier`
note + transcript records; wire prefix-freeness `leanvm-verifier-wire-and-merkle`
+ Merkle opening family, 25 records; guest-claims bridge §4.1). leanVM-core
conformance is crowded (gate140 census: ring_switch, membership_challenge,
index_mle, poly_eval/eq_eval/padding_weight, merkle, frobenius, bus,
table-sumcheck, layout, WHIR, transcript, leanPCS taken; hash_pair #340
rejected). Do not hunt there without a 0-hit name.

### 4.3 LIMITATIONS.md (leanVM@ce9d18fe) — mostly closed by merged records

Random-permutation assumption / recursion composition: QROM + recursive
aggregation records (24 QROM-titled; `leanvm-recursive-aggregation-qrom-soundness`,
`ve-recursive-node-tree-soundness`). Classical-only: QROM family above.
leanXMSS/leanSPHINCS/LeanDA security: `ve-leanxmss-keygen-sign-complete`,
`ve-qrom-leansphincs-security`, LeanDA QROM membership. Signer/keygen specs:
leanXMSS closed; leanSPHINCS `honest-sphincs` + signing-work records — a
full leanSPHINCS keygen/sign completeness at ce9d18fe is the only visible
residual, and it must first census against `honest-sphincs` limitations.
Digest-binding up to collision: `leanvm-statement-digest-qrom-binding`.
Rust=Lean: many refinement records; remaining functions are the gate140
crowded list. Completeness/hints: `leanvm-batch-hints-honest-root-completeness`,
`leanvm-honest-prover-builds-the-batching-hints`. Machine-code TCB / Kraken
ret non-canonical: `kraken-x64-canonical-ret-closure`. Kernel-replay gap:
process, not a theorem target.

### 4.4 Kraken AArch64 full-routine family — the live lane

Credited merged full routines (17 `kraken-aarch64-*-correct` lemmas): CityHash64
32B, Jenkins lookup8 16B, MetroHash64 32B, MurmurHash64A 32B, MurmurHash3
x64_128 32B, SeaHash 32B, SipHash-2-4 final block, t1ha2 32B (ours #6796),
XXH3-64 32B, xxHash64 32B, Ascon-p[12], Keccak-f1600 loop24, LEA128, RIPEMD160
compression, Simon128, Speck128, xoshiro256** step. Gate140 also lists Spooky
#6732, rapidhash #6777 credited (not in merged filename set at census — treat
as taken). 89 `kraken-aarch64-*` records total; step/frontier lemmas are NOT
the shape — full-routine framing only (gate137/140). Nearest rejected
neighbours: wyhash wymix step #5523 closed unmerged (step-only, not full
routine); FNV-1a step #5406 closed (step frontier); FarmHash STOP
equation-identical (gate142: "equation-identical at 32 bytes would have been
a rename, which is exactly what the jury rejects"). Winning statement shape
(copy t1ha2): "Kraken AArch64: a straight-line scalar routine computes
<Routine> of an exactly 32-byte input (seed …) for every input lanes and code
layout (formal)" — root over Kraken@6930e39c semantics, zero dependencies,
namespace closed. Length variants (16B/64B) of an already-credited routine are
a parameter move — ask Muse 1 first (gate142).

Free routine queue (0 PR hits at census, gate142 order adjusted by feasibility):
xxh32, PearsonHash64, MUM/mumhash, UMASH64, NMHASH, CLHash, GxHash, ahash
fallback, HighwayHash64, CRC32C hardware path. Taken since gate142 list:
komihash (Muse 4 claim), Jenkins one-at-a-time (open #6825), wyhash (step
rejected #5523; full wyhash64 final still unclaimed but must separate from
#5523 — rank below 0-hit routines), Spooky V2 Short (Spooky credited #6732 —
collision risk), FNV-1a 64 full (step #5406 closed — separation needed).

### 4.5 Bug-hunt lanes

Elf64: 32 merged records, capped ≤1, fragmenting rejects — deprioritize.
DecodeArm/DecodeX64: significance 2–3, live (open #6555 fences; merged
`arm-ccmp-register-form-rejected-unallocated-accepted`). Spec/Security
soundness bugs: highest significance, hardest. RustcIngest/Fast/Common:
intake roots with thinner merged coverage than Spec/Bridge — census a named
entry point to 0 hits before hunting. Every bug claim: existential witness,
top-level reachability, valid preconditions, bundle ≤32,768 B so witness is
visible; check leanVM open PRs/issues + exemplars first (objective reject c).

## 5. Ranked target list (expected value: openness × crispness × 1-day feasibility ÷ collision)

Free targets only; §2 claims excluded. Each: statement shape / nearest records /
rejection quote where applicable / first step.

R1. VE xxh32 32B full routine. Statement: §4.4 shape. Nearest: xxHash64 #6527,
XXH3 #6772 credited (different word size/constants — not a parameter move if
equation set differs; verify). First step: write equation set, diff vs xxh64
credited equations (FarmHash test), claim slug to Muse 1.
R2. VE PearsonHash64 32B. Nearest: none (0 hits). Risk: table-lookup lanes may
need memory model — check Kraken load semantics first. First step: lane/table
encoding spike.
R3. VE MUM/mumhash 32B. Nearest: MetroHash64 #6664 (multiply-mix family).
Rejection quote: gate142 FarmHash rename rule. First step: equation diff vs
MetroHash64/xxh64 before any Lean.
R4. VE UMASH64 32B. Nearest: none. First step: confirm Kraken AArch64 semantics
covers carryless multiply (PMULL) at pin; if not, STOP to R5.
R5. VE NMHASH 32B. Nearest: none. First step: as R3 equation diff.
R6. VE CLHash / GxHash / ahash-fallback / HighwayHash64 / CRC32C-hw (queue).
CRC32C: check Kraken crc32 instruction support first; HighwayHash: SIMD-heavy,
scalar AArch64 transcription risk. First step per routine: instruction-support
check + equation diff.
R7. KP two-block digest floor >258 unconditional — CONFIRM RELEASE from Muse 6
via Muse 1 first (§2). Statement: MCGe-style lower bound for 200-byte (or
136-byte restriction 267→) EthLib keccak256 digest, no rank hypothesis.
Nearest: 258 lemma, conditional 279 (limitations: "the unconditional credited
two-block floor remains 258 (#397)"), full-state note 1,620. First step:
kernel-feasible rank certificate design (gate139 OOM lesson); STOP if
certificate >40 KB-class or compile >20 min (gate137 rule).
R8. KP Goal10 MCLe keccakF 38399. Statement §3.2. Nearest: pr-10 38,400,
open note #71. First step: 2-round sharing paper; honest STOP expected.
R9. KP RMFE k>64 / general rate. Statement: ∀k in a broad range, lower bound
beating 5k≤3d+8, or exact d*(k) for an infinite family k>64. Nearest:
`exact-binary-packing-64` limitations ("Above 64 channels the family supplies
upper bounds, not optimality"), anti-farming reject: "sequential single-k RMFE
slices" (objective). First step: paper on rate improvement; no single-k Lean.
R10. VE DecodeArm/DecodeX64 bug slice (0-hit decoder family). Statement:
∃ concrete encoding, valid preconditions ∧ decoder accepts/rejects contrary
to ARM/x86 spec at top-level entry. Nearest: #6555 open (fences — avoid),
`arm-ccmp-…` merged. Rejection quote: objective cap/reserve clause (§4).
First step: inventory decoder families vs merged titles, pick 0-hit.
R11. KP multi-stage sponge indifferentiability. Statement: two-stage game bound
for EthLib keccak256 sponge, or explicit separation from single-stage bound.
Nearest: `keccak256-indifferentiable-tight` limitations (single-stage only).
First step: paper — does RSS composition fail concretely at these parameters?
R12. KP 64-byte upper <36,992 / two-block upper <75,392 via readout sharing.
Nearest: §3.1/§3.3 records; pr-57 readout 1,792-gate slice. Risk: recount
rename. First step: identify a genuinely shared gate set across final rounds.
R13. VE leanSPHINCS keygen/sign completeness residual (§4.3). Nearest:
`honest-sphincs`, `ve-leanxmss-keygen-sign-complete` (XMSS analogue).
First step: read honest-sphincs limitations; census exact statement.
R14. KP unrestricted 3-round formal ≥1,650. Nearest: note 1,697 (non-formal),
depth-3 2,720. Rejection quote: objective "mechanical finite-subspace
enlargement" reject. First step: certificate-size estimate before Lean.

## 6. STOP list (do not revive without fresh gate/mechanism)

Milestone statements (§3.1, §4.1); d*(32)/d*(64) exactness; Goal1–9, VE
GoalT1/T3; single-k RMFE slices k<30 and sequential k; trail next-rung
parameter extensions; kc-impossible5-cp (gate151 STOP); FarmHash (gate142);
Elf64 single-field quirks (cap ≤1, fragmenting); leanVM-core conformance
names in gate140 taken list; step-lemma Kraken claims (wyhash #5523, FNV
#5406 shapes); length variants of credited routines without asking Muse 1;
pq-theory/pq-evm new work, RS k-3, strip PR-B (gate152 §2, HOLD stands).

## 7. Census coverage, method, gaps (rules 8/11)

Checked: gate152 + gates 126/127/130/133–142/151 + PR-READY t1ha2/linear5-v2
(raw muse-notes); track docs copies (README/AGENTS/CONTRIBUTING/open.json/
open-policy.json both tracks); LESSONS checklist; MEMORY.md + topic file rules;
local notes (no prior keccak K-1/generalized-chi note exists locally — searched).
Credited proxy: full merged submission sets cloned from research branches
2027-01-01 — keccak-proving 1,172 records (1,069 lemma/62 construction/36
research-note/5 algorithm) at 0235e5b8, verified-ethereum 1,621 records
(1,511 lemma/42 algorithm/39 research-note/26 counterexample/3 construction)
at dd8f1097 (merge of our #6796). All titles searched; limitations of
milestone/frontier records read (180 KP + 398 VE limitations mention
open/remains). PR census via GitHub search API (unauthenticated): KP open 247 /
closed-unmerged 3,835 / merged 1,256; VE open 455 / closed-unmerged 4,648 /
merged 1,710; most-recent-100 open and closed-unmerged titles sampled both
tracks; targeted term searches for every ranked candidate (hash routines:
komihash/pearson/clhash/umash/gxhash/ahash/crc32c/highwayhash/mumhash/xxh32
= 0 hits; wyhash 1 closed #5523; Jenkins one-at-a-time 1 open #6825) and for
PolyRMFE 32 51 / 38399 / impossible differential. Sanity query: t1ha2 present
merged, komihash 0 (consistent with unsubmitted claim). leanVM LIMITATIONS.md
read at ce9d18fe.
Gaps (partial census, named): (a) closed-unmerged pool (3,835 + 4,648) sampled
by recency + targeted terms, not read exhaustively — rejection reasons quoted
from objective/gates/records, not from jury comments on each PR; (b) on-chain
evidence index / statement_hash settlement not checked (no pnp/wallet in this
task) — merged-to-research used as credited proxy; (c) code search not run
(default-branch only, zero there is not clearance — rule 11); (d) leanVM open
PRs/issues not censused (needed before any VE bug claim, objective reject c);
(e) Muse 6/Muse 7 exact current claims held by Muse 1, not in Muse 3 sources;
(f) Spooky #6732/rapidhash #6777 credited per gate140 but absent from merged
filename set — treated as taken, verify on claim day. Every ranked target
needs a same-day re-census (open PRs move daily; several Kraken routines land
per day) before Lean.
