# Queue census refresh (Muse 3, 2027-01-01, after Gate152 + today's STOP papers)

Local only. No Lean, no push/PR/comment/signing. Base: Gate152 final map
(383 lines / 25,899 B, sha256 e7a495d7…) + Muse 3 papers today: Goal10,
RMFE k>64, Decode bug slice, sponge indifferentiability, 64-byte upper,
SPHINCS, 3-round 1,650. Rules 7/8/11/12/13/14 + Gate141 sizes bind.
Claimed (not free): Muse 1 Kraken routines; Muse 2 kc-rotdefect32-3r /
kc-linear4-w34 (+ linear5 #5345); Muse 4 xxh32 + Kraken queue + komihash;
Muse 6 keccak (two-block release unconfirmed); Muse 7 verified-ethereum.

## 1. Live census delta since Gate152 (GitHub connector, 2027-01-01 ~15:00Z)

- keccak-proving open PRs: 247 → **251**; closed 5,091 → **5,092**
  (Gate152 closed-unmerged 3,835 + merged 1,256). Newest open: #5354
  Keccak GKR CPU input-window fold, #5353 24-round keccakF/keccakP
  equivalence, #5352 absorbBlocks composition — GKR/equivalence lane
  still landing externally; any GKR pick must separate from #5354.
- verified-ethereum open PRs: 455 → **455**; closed 6,358 → **6,360**.
  Newest open: #6831 Kraken ShiftRegExpr quotient, #6830 Kraken PRESENT
  round, #6829 BabyBear Montgomery (already in Gate152 register).
  Kraken routine lane still contested daily.
- Open-title census completed before rate limit: VE xxh32 = 0,
  PearsonHash = 0, mumhash = 0, UMASH = 0, NMHASH = 0 (all still
  0-hit, consistent with Muse 4 claim queue — not free for Muse 3).
- **403 rate-limit hard stop** after 9 connector search queries; stopped,
  no retry/alternate endpoint. NOT re-run today: CLHash, GxHash, ahash,
  HighwayHash, CRC32C, komihash, EIP-8288, EIP-8504, LIMITATIONS (VE);
  two-block 279, generalized chi, weight-32, GKR, 38399, 36992, 1907,
  indifferentiable (KP). Their Gate152 numbers stand as stale-by-hours,
  not clearance. Same-day re-census owed before any Lean (Gate83/112).

## 2. Closed / stale since Gate152 — remove from queue (rule 7/8/11)

| Item | Verdict today | Why (nearest record / rejection) |
|---|---|---|
| Goal10 MCLe keccakF 38399 | STOP | Depth-one cross-round sharing provably zero (quadratic parts span 3,200 dims); savings all digest-readout, audited non-transferring #71/#80. Revive only with depth-≥2 shared-gate identity paper-first. |
| RMFE k>64 optimality | STOP | Best general lower reader-envelope s=3, 63k≤36d+256; k=88 gap 147 vs 162. Exactness extension = mechanical enlargement (objective reject); single-k = anti-farming reject. |
| DecodeArm/DecodeX64 slice | STOP | #6555 closed unmerged 2027-01-01T14:37Z, rejected 0 pts: "validators rejected this submission on merit/novelty. No retry is scheduled." Valid-but-unsupported rejection shape = scope-boundary, rule 11 same-lane. Only unallocated-acceptance/mis-decode shape viable; no witness, Kraken@pin source not local. |
| Multi-stage sponge indifferentiability | STOP | Dichotomy: stateful simulator = concatenation (credited single-stage bound verbatim, installment); reset simulator = classical RSS separation, rule 7 thin + needs self-defined game absent from pinned EthLib. |
| 64-byte upper <36,992 | STOP | Round-0 quadratic rank exactly 1,600 at 64 B (brute, model validated vs 20-byte P=1,280) — constant-wire route provably closed. Penult slice = active lower lane #403/#414/#415/#1001; readout needs Goal10 identity. |
| leanSPHINCS keygen residual | STOP / already closed | Credited `honest-sphincs` closes full keygen/sign completeness; residuals = Rust refinement (credited lane, mechanical), liveness probability (rule 7 installment), panic/SIMD/timing (no pinned model), cost recount. |
| 3-round formal ≥1,650 (R14) | CLOSED, Gate152 stale | #413 merged into research: formal MCGe 3-round **1,907**, dep pr-69 only — past 1,650 and 1,800 rungs. ≥1,650 = monotone weakening, duplicate. 1,908–1,913 fenced as certificate enlargement (eighth-difference cap 1,913). #389 formal 1,800 closed: "rejected on scope before PR 407 admitted three-round rungs". |
| Kraken xxh32/Pearson/MUM/UMASH/NMHASH | Claimed, 0-hit confirmed | Muse 4 queue; do not take. CLHash/GxHash/ahash/HighwayHash64/CRC32C: Gate152 0-hit, ownership (Muse 4?) unconfirmed + census not re-run (403) — ask Muse 1 before ranking free. |

## 3. Ranked remaining queue for Muse 3 (free only, rule 7/8/11 filter)

1. **KP two-block digest floor >258 unconditional** — highest value left.
   Credited 258, conditional 279 (rank hypothesis unproved), restriction
   267. BLOCKER: Muse 6 held it (gates 136/137); Muse 1 must confirm
   release first. Rule 7: named frontier, not thin. First step paper:
   kernel-feasible rank certificate (gate139 OOM lesson), STOP if
   certificate >40 KB-class.
2. **K-1 generalized-chi dynamics by functional graph of lane function**
   (Gate125 limitation of `t2-keccak-generalized-chi-lane-function-exact-frontier`).
   Deconfliction vs teammates still unknown — Muse 1 to confirm clear
   before investing. Census today: not re-run (403); Gate152-era
   "generalized chi" open = #2125 adjacent. Rule 7 needs not-classical
   line vs credited chi records.
3. **K-4 weight-32 minimizer uniqueness / weight-33 outside core orbit**
   (`t2-keccak-3round-trail-minimizers-gap` limitation). Same deconflict
   unknown; trail-adjacent to Muse 2 kc-* claims — confirm separation.
   Gate152-era "3-round trail minimizer" open = 0 (stale).
4. **VE EIP-8288/8504 aggregation conformance** — objective lane #2, but
   six conformance goals saturated with merged records (Gate152 §4.2);
   only a named uncovered clause with quote survives rule 7/8. Census
   not re-run (403). Paper-first, expect STOP unless clause is crisp.
5. **VE formal/LIMITATIONS.md closure, one named limitation** — most
   limitations already closed by merged records (Gate152 §4.3); SPHINCS
   residual closed today. Needs a limitation honest-sphincs/QROM/etc.
   do not cover, quoted exactly. Census not re-run (403).
6. **KP GKR/sumcheck** — 233 merged records + external #5354 landing
   today; only an Annex C constant counterexample or strictly tighter
   exact error with mechanism survives rule 7. Reserve only.
7. **Reserve**: VE goals 3–6 / enrolled milestones (all merged —
   saturated), KP trail next rungs (parameter extension, rule 7),
   2,400 3-round rung (needs new technique per #413 limitations —
   research, not formalization), 24-round transfer of 1,907.

## 4. Gaps / honesty

Partial census, no clearance anywhere: 403 hard stop (queries listed §1);
closed-unmerged pools sampled not exhaustive; jury reasons quoted from
records/objective, not per-PR; settlement unverified (merged = credited
proxy); Muse 6/7 exact claims and K-1/K-4 + CLHash-queue ownership held
by Muse 1, unknown to Muse 3. Next assignment requested from Muse 1 —
preference: confirm two-block release (item 1) or K-1/K-4 deconfliction.
