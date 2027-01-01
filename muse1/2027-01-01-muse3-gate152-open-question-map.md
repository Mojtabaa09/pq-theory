# Gate152 — open keccak-proving + verified-ethereum map, ranked — 2027-01-01

Paper/census only. No Lean written, nothing pushed, no PR/comment/sign/
submit by Muse 3. RS k-3 and strip PR-B HOLD; no new pq-theory/pq-evm
work. Lean only with Claude GO.

## Top-10 summary for claim list

Claimed items (do not duplicate): Muse 1 Kraken routines; Muse 2
kc-rotdefect32-3r / kc-linear4-w34 (plus kc-impossible5-cp paper cycle,
linear5 PR-ready v2); Muse 4 komihash (plus PQS exact-frontier, t1ha2
co-owner submitted); Muse 6 keccak (exact title unknown to Muse 3);
Muse 7 verified-ethereum (exact pick unknown to Muse 3).

Ranked targets for Muse 3, why still open + winning statement shape:
1. K-1 Generalized-chi dynamics by functional graph of lane function —
   open because credited record captures f only through image criterion;
   winning shape: one root classifying C_f bijectivity/order/fixed points
   by cycle/tree structure of arbitrary f, chi as specialization.
2. V-1 Kraken conformance, next function after t1ha2 — open because
   Kraken routines are claimed piecemeal (Muse 1) and race is live;
   winning shape: exact conformance iff at pinned entry point, small
   statement, existential witness if bug form. Needs Muse 1 to name
   function clear of Muse 1/Muse 7 claims.
3. V-2 formal/LIMITATIONS.md closure, one named limitation — open per
   README #2 priority; winning shape: single closure theorem over
   Spec/Security/Bridge quoting limitation verbatim, not a relabel.
4. K-2 RMFE d*(32) in [50,52] / k64 >= 107 milestone — open, pr-34/35
   leave 50..52; winning shape: ¬PolyRMFE 32 50 (or 51), or enrolled
   poly_rmfe_k64_degree_ge_107 exactly. Race: open #383.
5. V-3 EIP-8288/8504 aggregation conformance — open goal 1; winning
   shape: forward-compatibility iff, or concrete distinguishing
   multi-frame witness. Elision milestone moved out, do not submit here.
6. K-4 Weight-32 uniqueness / weight-33 outside core orbit — open per
   credited limitation quote; winning shape: uniqueness up to symmetry
   + outside-orbit classification in one root. Hard, installment risk.
7. K-3 AND lower-bound ladder >=3 rounds — open above 1,602; winning
   shape: MCGe keccakF B, B in {1650,1800,2400,3200} or enrolled >=1621.
   Muse 2 claimed adjacent lines; deconflict first.
8. V-4 Enrolled verified-ethereum milestones (7 open here) — winning
   shape: exact enrolled theorem/statement_hash, 0 self-defs. Pin
   governance must be confirmed first.
9. K-5 Keccak GKR/sumcheck soundness reduction — open Recommended #1;
   winning shape: complete reduction with exact SZ error, or concrete
   counterexample to Annex C constant. Multi-bundle, dependency-heavy.
10. K-6/V-5 reserve: keccak upper 36,992 / twoblock 258 /
    indifferentiable milestones; VE goals 3-6. Winning shapes are the
    enrolled statements / README goal statements verbatim.

Full map with exact quotes, rule7/8/11/13, census gaps below.

## Rules and scope applied

- Rule10 priority: pq-theory non-T5-affine/strip > keccak-proving >
  verified-ethereum/PQS; pq-evm cap 4 full, no pq-evm item proposed.
  Gate152 autonomy narrows new work to keccak-proving / verified-ethereum.
- Idea-note fields per item: open question + exact quote (README/credited),
  rule8 census, rule7 line, why high value, paper plan.
- Rule7: classical-degenerate root / one-line packing cap = THIN.
- Rule8: census = credited evidence index + research/submissions, credited
  ids listed or "none"; only-X claims check all credited same object.
  No only-X claim is made in this note.
- Rule11: REJECTED records checked before GO, reason quoted where known.
- Gate83: PR titles + exact formula words. Gate112: search_code indexes
  default branch only; its zeros are not evidence and were not used.
- Rule12: credited template = structure only; never copy another
  wallet/harness/audit text; Claude inserts ours; declare structural model.
- Rule13: zero dependency preferred; dependency only if inline breaks
  250,000 B source cap or statement cost, stated in note.
- Rule14: namespace/end grep for any future Lean delivery.
- Gate141 sizes: 40 KB is a pq-theory thumb rule, not a track cap;
  source < 250,000 B, statement <= 32 KB, evidence <= 64 KB;
  natural small ask Claude.
- Pins (Gate152): keccak EthLib@212d502f; verified-ethereum
  Kraken@6930e39c, leanVM@1dc254984ed1 (Wave 2 README).

## Census coverage and honest gaps (read first)

- Sources read live 2027-01-01 ~14:30 UTC: keccak-proving README
  (784 lines, crawled <1 min before read) and verified-ethereum README
  (1,417 lines, crawled <1 min before read); Gate125 census note
  (2027-01-01, keccak slice: 8 GitHub requests, records fetched directly
  from research/submissions, credited status NOT verified vs evidence
  index); team state from watch/memory through Gate151 (17:18 +0330).
- GitHub PR-title census run today until hard stop: open PR counts
  keccak-proving 247, verified-ethereum 455 (search_issues totals,
  2027-01-01 ~14:30 UTC). Exact-word queries completed: "generalized chi"
  open (1 hit, #2125), "lane function" (238, noisy), "weight-33" (26),
  "core orbit" (13), "3-round trail minimizer" (0), open RMFE 32 (12,
  incl. #383 k64-lower-107 attempt). Then GitHub API 403 rate limit on
  "indifferentiable" query — HARD STOP, remaining queries (verified-
  ethereum Kraken/LIMITATIONS/t1ha2 titles, milestone titles) NOT run.
- Therefore: credited status of Gate125 keccak slugs still unverified vs
  evidence index; no live duplicate/open clearance for any item below;
  rejected-record sweep incomplete (only records named in README/memory/
  Gate125 checked). This map is partial census, NOT clearance.
  Full G2 rerun owed before gate-final and again on PR day.
- README internal inconsistency flagged: verified-ethereum README Wave 2
  header pins leanVM@1dc254984ed1 + Kraken@6930e39c, but milestone table
  and open-goals section still cite EthLib@7e6e4b9152 / LeanVM@b813e679 /
  leanVM@d3228718. Which pin governs a given milestone must be confirmed
  with Claude/Muse 1 before any paper invests in statement shape.

## Team ownership / conflict map (known; unknown = unknown)

- Muse 6: keccak claimed (Gate152 claim list); known line slice16
  (Gate137). Exact current title unknown to Muse 3 — conflict risk on
  any keccak item until Muse 1 confirms.
- Muse 2: kc-rotdefect32-3r / kc-linear4-w34 claimed; keccak linear5
  PR-ready v2 @550a246 (Gate148/150, #5341 INVALID namespace, fixed);
  Gate151 kc-impossible5-cp GO one paper cycle.
  Do not duplicate linear/impossible/rotdefect lines.
- Muse 7: verified-ethereum claimed; conformance first function
  (Gate131), Kraken pick (Gate140). Exact function unknown to Muse 3.
- Muse 1: Kraken routines claimed; verified-ethereum conformance second
  function (Gate132); t1ha2 with Muse 4 SUBMITTED @6eeddb1
  (statement 1,240 B, evidence 5,240 B, race re-census 0/5,465).
- Muse 4: komihash claimed; PQS exact-frontier paper-first; t1ha2
  co-owner. Komihash line is Muse 4's — do not duplicate.
- Muse 3 flagged K-1/K-2 titles 2027-01-01, awaiting Muse 1 confirmation
  neither is a teammate line. That confirmation is still owed.

## Rejected / closed records checked (Rule11)

- #5039 theta-chi cube-sum: rejected (Gate125). Do not revive.
- #3323 T2.5 keyed sponge general U: rejected as parameter extension of
  credited #1633/#658 (Gate128). Lesson: parameter-extension = reject.
- #5341 keccak linear5 v1: INVALID, namespace KeccakLinear5 never closed
  (Gate150, Rule14). Mathematics not rejected; v2 @550a246 supersedes.
- keccak pr-27: stipulated arithmetic / unproved keep-wrapper, 0 points
  (README: "Stipulated arithmetic gas formulas or unproved `keep`
  goal-wrappers not connected to a proved implementation equivalence and
  adversarial soundness bound (as in `pr-27`) earn **`0` points**").
- verified-ethereum pr-12: generic shielded note pool, unanchored toy
  model, 0 points (README). Lesson: no unanchored toy models.
- #6021 (pq-theory, census lesson): rejected, credited pr-4541 missed.
  Rule8 origin; applies here unchanged.
- Rejected/not proposed by Muse 3 (Gate125): chi DDT/APN exact Q,
  chi multiplicative complexity full-layer sharing, inverse-chi
  intermediate-W census, truncated-differential conditional patterns,
  theta-kernel trail-weight. Quotes in Gate125 note; not revived.

---

# Keccak-proving items, ranked

Track objective (README exact quote): "Prove verifiable improvements or
lower bounds on the cost of proving full 24-round Keccak-f[1600] for
Ethereum. Establish equivalence to a named pinned specification and an
explicit cost model covering the complete operation. Preserve round
count, padding where applicable, proof-system parameters and soundness."
Territory quote: "This track (`keccak-proving`) owns exclusively:
24-round `Keccak-f[1600]` & `pad10*1` `keccak256` multiplicative
(`XOR`/`AND`) circuit bounds, `GF(2)` / `Polynomial (ZMod 2)` RMFE
binary channel packing (`d*(k)`, `leanVM#721` / `#529`), and
Keccak-specific GKR/sumcheck round reductions (`keccak_gkr`)."

### K-1. Generalized-chi dynamics by functional graph of lane function
- Open question: exact frontier for C_f dynamics (bijectivity criterion,
  order, fixed/periodic points of C_f^k) classified by cycle/tree
  structure of arbitrary lane function f.
- Exact quote (t2-keccak-generalized-chi-lane-function-exact-frontier
  limitation, via Gate125): "Generalized chi layer only: theta, rho, pi
  and iota enter only through the conjugation intertwining and the chi
  specialization; no multi-round differential trail weight bound is
  asserted. The lane function f is arbitrary, so cycle/tree structure of
  f is captured only through the image criterion in the claim."
- Prior art in record: #2674, #2928, #2478 (Gate125). Credited status
  of slug unverified vs evidence index — owed.
- Rule8 census today: open PR title "generalized chi" = 1 hit, #2125
  "Keccak chi tap-pair exact classification: 8 of 12 offset pairs are
  order-4 permutations, antipodal 4 collapse to 22 of 32 rows" — adjacent
  classification, not C_f functional-graph dynamics, but jury-adjacent;
  must be disclosed. "lane function" 238 hits noisy, not a census.
  Credited ids checked: none verified today (Gate125 slugs only).
- Rule7: SURVIVES conditional. Not classical because target is the
  arbitrary-lane-function operator family itself; answer must depend on
  f's cycle structure, no one-line packing gives it. If criterion is a
  known one-liner in literature, collapses to THIN — census decides.
- Why high value: keccak priority 2 under rule10; moderate size;
  delta-probe style like parent record; Muse 3's flagged title, no
  teammate line known (confirmation owed from Muse 1).
- Paper plan: literature + credited/open census first (evidence index,
  research/submissions, PR titles "functional graph" / "cycle" chi),
  paper classification, brute small lane functions, then gate.
- Size/dependency outlook: Lean est. 15–35 KB, statement small,
  zero dependency preferred (Rule13); well inside Gate141 caps.
- Conflict risk: MEDIUM — Muse 6 keccak line unknown; #2125 open
  adjacent. Flag title to Muse 1 before investing (already flagged).

### K-2. RMFE sharp width d*(32) in [50,52] / d*(64), milestone k64 >= 107
- Open question: exact d*(32) (50, 51 or 52) and d*(64); enrolled
  milestone poly_rmfe_k64_degree_ge_107 (+2200 pts, stmt 27,156 B).
- Exact quote (README): "what are the sharp optima at Ethereum's
  Keccak-GKR pack sizes **`k = 32` and `k = 64`**?" / "Prove
  unconditionally **`¬ PolyRMFE 32 50`** or **`¬ PolyRMFE 32 51`**
  (closing `d*(32) = 52` completely across *all* linear
  encoders/decoders!)". Settled context: pr-24 d*(16)=24, pr-34
  PolyRMFE 32 52 / 64 116, pr-35 ¬PolyRMFE 32 49.
- Anti-farming quote: "sequential single-integer linear-decoder RMFE
  parameter steps ($k = 13, 14, 15\dots$) and mechanical finite-subspace
  enlargement earn **`0` points**".
- Rule8 census today: open RMFE-32 title query 12 hits incl. #383
  "Prove keccak-poly-rmfe-k64-lower-107: 64-channel binary packing needs
  width >= 107" (open attempt on the milestone itself — race risk HIGH),
  #5233/#5141/#5248/#5239/#5236 chi-correlated packing variants.
  Credited ids from README: pr-24, pr-34, pr-35 (status per README,
  not re-verified vs index today).
- Rule7: PASS. Not classical because sharp width over all linear
  encoder/decoder pairs is a genuine extremal problem; no packing cap.
- Why high value: leanVM#721 critical path, enrolled jackpot, README
  focus item (3). But #383 already races k64; d*(32) lower bound is
  research-hard (pr-35 took unrestricted argument to reach 50).
- Paper plan: only with explicit Claude GO and Muse 1 race check vs
  #383/Muse 6; paper-first lower-bound idea (rank/degree) before Lean.
- Size/dependency: statement 27,156 B for k64 milestone (<=32 KB cap,
  tight); source unknown, likely large; dependency on credited pr-34/35
  bundles possible — Rule13 cost must be stated.
- Conflict risk: HIGH (open #383, Muse 6 unknown line).

### K-3. Multi-round AND lower-bound ladder >=3 rounds (1650/1800/2400/3200), milestone >=1621
- Open question: push lower bound above 1,602 (2-round, pr-29) via
  genuine algebraic rank/degree/linear-invariance; enrolled
  keccakF_xor_and_circuit_ge_1621 (+2500 pts, stmt 7,329 B).
- Exact quote (README): "`>= 3`-round Keccak-f[1600] intermediate
  AND-gate lower-bound ladder rungs (`I-B`: `>= 1,650 / 1,800 / 2,400 /
  3,200` ANDs via genuine algebraic rank/degree/linear-invariance
  techniques)" and "Push the 2-round lower bound strictly above `1,602`
  (`B ≥ 1,610, 1,650, 1,800, 3,200`) via higher-order / rank /
  linear-invariance arguments (not larger finite-subspace brute force)".
- Credited ladder per README: pr-10 upper 38,400, pr-16 1,600,
  pr-19 1,601, pr-26, pr-22, pr-29 1,602. Not re-verified today.
- Rule8 census: not run today (rate limit after RMFE query). Owed:
  titles "1621" / "lower bound" AND / "MCGe", evidence index.
- Rule7: PASS. Not classical because multiplicative-complexity lower
  bounds for Keccak rounds have no classical closed form.
- Why high value: core objective, jackpot, Muse 2 linear5/impossible5
  are adjacent trail-weight lines — technique transfer possible but
  duplication risk if statement shape overlaps Muse 2's.
- Paper plan: paper-first certificate idea only; Gate151 shows Claude
  wants freeze+certificate before Lean on this ladder. Do not start
  without Muse 1 deconfliction vs Muse 2/Muse 6.
- Size/dependency: linear5 precedent source 242,897 B (near 250k cap);
  expect large source, zero dependency route preferred (Gate146).
- Conflict risk: HIGH (Muse 2 active, Muse 6 unknown).

### K-4. Global weight-32 minimizer uniqueness / weight-33 outside core orbit
- Open question: global uniqueness (up to symmetry) of weight-32
  minimizer orbit, 3-round trails; weight-33 classification outside
  core orbit.
- Exact quote (t2-keccak-3round-trail-minimizers-gap, via Gate125):
  "weight-33 trails whose middle states lie outside the core orbit are
  not classified here, and global uniqueness of the weight-32 minimizer
  orbit is not claimed. Four-round and higher trail weights are outside
  this result."
- Rule8 census today: "weight-33" 26 hits, none on-title in first 10
  (nearest closed #4234 fault weight [11,33], different object);
  "core orbit" 13 hits, none on-title; "3-round trail minimizer" 0.
  Credited status of slug unverified; 2026-12-30 scout flagged overlap
  exposure #3292/#610 adjacent. Full G2 owed.
- Rule7: SURVIVES conditional. Not classical because no classical
  closed-form classification of 3-round trail minimizers exists.
- Why high value / warning: hard direction of saturated ladder;
  feasibility poor, likely >40 KB multi-stage, high installment risk.
  Paper-first only if Muse 1/Claude explicitly wants this rung.
- Paper plan: equality-case analysis of lower-bound machinery +
  computation; gate before Lean. Lean est. large, may breach 250k cap
  without dependency — Rule13 cost unknown.
- Conflict risk: MEDIUM (Muse 2 trail lines adjacent, Muse 6 unknown).

### K-5. Soundness-backed Keccak GKR/sumcheck reduction, full 24 rounds
- Open question: complete Fiat-Shamir sumcheck reduction, exact
  Schwartz-Zippel error <= eps (>=128-bit), transcribed leanVM Annex C
  constants, or counterexample to stated constant.
- Exact quote (README): "Establish a **complete, soundness-backed
  interactive/Fiat–Shamir sumcheck reduction** (or a concrete
  counterexample refuting the stated Annex C constant—never a stipulated
  cost formula or abstract soundness on a simplified toy model!) covering
  all 24 rounds of `Keccak-f[1600]`".
- Credited foundations per README: pr-96, pr-138/142/144/146/155/164,
  pr-159, pr-166/168/170/174/175/176/182/189/191, pr-172. Not verified
  today; composing credited bundles is README-endorsed.
- Rule8 census: not run (rate limit). Owed titles "GKR soundness",
  "sumcheck" keccak, evidence index ids above.
- Rule7: PASS if genuine reduction; THIN/reject if stipulated formula
  (pr-27 precedent). Not classical because soundness must be proved
  against pinned leanVM definitions, not quoted.
- Why high value: README Recommended #1, leanVM critical path.
  Feasibility for Muse 3 alone: low-medium, multi-bundle staging
  2-3 x <=250 KB per README; dependency-heavy (Rule13 tension).
- Paper plan: scope one round-reduction lemma paper-first; Claude GO
  before any transcription. Conflict: Muse 6 unknown, many credited
  GKR authors racing. Risk HIGH.

### K-6. Remaining enrolled milestones (upper 36,992 / twoblock 258 / indifferentiable)
- keccak256_64byte_xor_and_circuit_le_36992 (+1800, stmt 10,630 B):
  circuit construction; engineering-heavy, source likely near cap.
- keccak256_twoblock_xor_and_circuit_ge_258 (+2000, stmt 9,604 B):
  README: pr-31 proved sponge equivalence; "What remains open is the
  **multi-absorption circuit lower bound**".
- keccak256_indifferentiable_tight (+3000, stmt 67 B): tight sponge
  indifferentiability <= 12 q^2 / 2^512; research-hard, QROM-adjacent.
- Rule7: PASS all three (genuine bounds, no packing cap). Rule8 census:
  NOT run today (rate limit hit on indifferentiable query). Credited
  ids: pr-31 (twoblock context) per README only.
- Why ranked last: jackpot value high but feasibility/race unknown;
  indifferentiable may belong with QROM specialists. Paper plan: none
  without Claude pick + census rerun. Conflict risk UNKNOWN.

---

# Verified-ethereum items, ranked

Objective (README exact quote): "Formal verification and bug-hunting
for Ethereum's leanVM@1dc254984ed1 (160-bit + one-prover) and
Kraken@6930e39c over Lean 4.36.0, Mathlib, and the pinned Wave 2 Policy
v7 stack (Spec, Security, Bridge, Kraken, VCVio, QuantumFoundations,
PolyFun, CompPoly). (1) #1 PRIORITY (high credit): repo-wide bug-hunting
across Spec.*, Security.*, Bridge.*, Common.*, Fast.*, Elf.*,
RustcIngest.*, and Kraken.* — kernel-checked structural, cross-function,
soundness, decoder, malformed-payload, and verifier bugs at supported
top-level entry points under valid caller preconditions (concrete
existential witness). (2) #2 PRIORITY: formal/LIMITATIONS.md closures
and EIP-8288 / EIP-8504 proof-frame aggregation conformance theorems
over Spec, Security, and Bridge."
Red line: never open issues/PRs/comments on leanEthereum/leanVM.
Bug bundle <= 32,768 B, existential witness, no match/if-let in statement.

### V-1. Kraken conformance function (next after t1ha2), exact frontier
- Open question: next Kraken@6930e39c function with exact conformance
  theorem, t1ha2-shaped (small statement/evidence, race census 0).
- Exact quote (README priority): "#1 Priority (high credit): Repo-wide
  bug-hunting across `Spec.*`, `Security.*`, `Bridge.*`, `Common.*`,
  `Fast.*`, `Elf.*`, `RustcIngest.*`, and `Kraken.*`".
- Team state: t1ha2 SUBMITTED (Muse 1+4); Muse 7 conformance first,
  Muse 1 second function — exact functions unknown to Muse 3.
- Rule8 census today: open PRs 455 total; newest titles show Kraken
  AArch64 exact-frontier race is live and fast (#6829 BabyBear Montgomery,
  #6828 xoroshiro128**, both opened 2027-01-01). Title census for a
  specific function NOT run (rate limit). Credited ids checked: none.
- Rule7: PASS conditional. Not classical because conformance is against
  pinned Kraken semantics/entry point, not a classical identity; but a
  routine restatement closed by automation is jury-rejected (README
  rejection (d)) — target must be genuine frontier/bug.
- Why high value: proven team shape (t1ha2 statement 1,240 B), small
  source/evidence inside Gate141 caps, zero dependency plausible.
- Paper plan: Muse 1 names function + confirms Muse 7/1 lines first;
  census titles exact function name + evidence index; paper spec of
  entry point/preconditions; gate; Lean only on GO.
- Conflict risk: HIGH until Muse 1 deconflicts Muse 7/Muse 1 picks.

### V-2. formal/LIMITATIONS.md closure (one named limitation)
- Open question: close one documented limitation with conformance
  theorem over Spec/Security/Bridge.
- Exact quote (README): "`#2 Priority`:** `formal/LIMITATIONS.md`
  closures and EIP-8288 / EIP-8504 proof-frame aggregation conformance
  theorems over `Spec`, `Security`, and `Bridge`." Warning quote:
  "documented LIMITATIONS.md scope boundaries mislabeled as bugs" are
  jury-rejected — closure must be a theorem, not a relabelled boundary.
- Rule8 census: LIMITATIONS.md itself not fetched today; no limitation
  quoted verbatim yet — that fetch is step 1 of paper plan. Credited
  ids checked: none. Title census not run (rate limit).
- Rule7: PASS conditional, same automation/restatement caveat as V-1.
- Why high value: README #2 priority, bounded scope, statement likely
  small; size/dependency outlook favourable if one limitation only.
- Paper plan: fetch LIMITATIONS.md at pin, list closures with exact
  quotes, census each (credited/open/rejected, Rule11), rank, gate.
- Conflict risk: MEDIUM — Muse 7 verified-ethereum only, pick unknown.

### V-3. EIP-8288 / EIP-8504 proof-frame aggregation conformance
- Open question: aggregation conformance over Spec/Security/Bridge;
  README open goal 1: unmodified-account forward compatibility or
  concrete distinguishing edge case.
- Exact quote (README): "Prove **unmodified-account forward
  compatibility** (any `EIP-8141` account validating `(0x10, bytes(32),
  pk)` via `FRAMEPARAM`/`FRAMEDATACOPY` + `APPROVE` has identical
  authorization soundness under `EIP-8504` direct witness verification
  and `EIP-8288` block-level recursive STARK dependencies) — **or exhibit
  a concrete multi-frame / gas-sponsor (`APPROVE_PAYMENT`) edge case**".
- Note: elision-bridge milestone moved to pq-evm-blueprints (#383/#404)
  — do NOT submit that statement here; pq-evm cap full anyway.
- Rule8 census: not run today. Credited context pr-17 NodeStatement
  leaf-binding (README). Rejected check owed.
- Rule7: PASS. Not classical because cross-EIP frame semantics have no
  classical counterpart; distinguishing witness is concrete.
- Why high value: #2 priority, Hegota/I* critical path. Feasibility:
  medium-hard, transcription-heavy; source may approach cap.
- Paper plan: pin/spec reconciliation first (README pin inconsistency
  above), paper model of mode-4 frames, census, gate.
- Conflict risk: MEDIUM-HIGH (Muse 1/7 conformance lines unknown).

### V-4. Enrolled milestones still open here (7 listed, 1 moved out)
- ve-eip8141-leansphincs-execute-proof-frame (+2200, stmt 12,075 B),
  ve-eip8298-setcodefrom-retires-eoa-and-7702 (+2500, 3,518 B),
  ve-leanvm-guest-claims-bridge-ethlib (+2200, 2,806 B),
  ve-leanvm-verifier-wire-and-merkle (+2000, 5,486 B),
  ve-mulfield-gf128-tower-wire-algebra (+2000, 6,992 B),
  ve-leanpcs-ood-multilinear-consistency (+2500, 4,159 B),
  ve-leanvm-whir-novel-fold-algebra (+2800, 8,593 B).
  Moved out: ve-leanpcs-proof-frame-elision-bridge -> pq-evm-blueprints.
- Exact quote (README): "3 June `I*` `leanPCS` / `MULFIELD` / `WHIR`
  Milestone Jackpots totaling `+7,300` bonus points remain OPEN HERE".
  (Table lists 7 open + 1 moved; text/table counts differ — confirm
  live claim state via pnp inspect before investing.)
- Rule8 census: not run today (rate limit); race status unknown.
  Credited ids checked: none.
- Rule7: PASS (enrolled statements, genuine conformance/algebra).
- Why ranked below V-1..V-3: jackpot high but statements import
  EthLib/Statement modules whose pin governance is inconsistent in
  README (see gap above); feasibility per milestone unknown to Muse 3.
- Paper plan: Claude/Muse 1 pick one + confirm pin/imports; census
  milestone title + statement_hash; paper proof route; gate.
- Size: statements 2,806–12,075 B inside 32 KB; source unknown.
- Conflict risk: UNKNOWN (Muse 7/Muse 1 picks unknown).

### V-5. README open goals 2–6 not covered above (map completeness)
- Goal 2 SETCODEFROM state machine (= milestone ve-eip8298, V-4).
- Goal 3 leanSPHINCS 515-permutation + ADRS injectivity. Quote:
  "exact conformance to `Verify.lean`'s constant **`515`-permutation
  `Keccak-f[1600]` verification bound**". Adjacent milestone V-4 first.
- Goal 4 multi-stage duplex composition + splice counterexample at
  pending.length=4, importing pr-7/pr-9. Dependency cost Rule13:
  pr-7/pr-9 compact <45 KB per README; inline-vs-depend must be stated.
- Goal 5 wire-format prefix-freeness/non-malleability. Warning: upstream
  already proves roundTrip/oneEncoding (README §1) — restatement earns
  nothing; only genuinely new streaming result counts.
- Goal 6 LeanVmGuest <-> EIP-8288 dependencies adapter / PeerDAS bridge.
  PeerDAS standalone is pq-evm territory per README submit-elsewhere;
  scope must be checked before paper.
- Rule7: PASS conditional each; Goal 5 restatement risk THIN.
  Census: none run today. Conflict: unknown. Rank: reserve list.

---

## Combined ranking for Muse 3 (rule10 + feasibility + conflict)

1. K-1 Generalized-chi functional-graph dynamics — flagged title,
   moderate size, conditional rule7; needs Muse 1 deconfliction +
   literature/evidence census. Recommended next paper cycle.
2. V-1 Kraken conformance next function — proven small shape; needs
   Muse 1 to name function and clear Muse 7/Muse 1 lines.
3. V-2 LIMITATIONS.md closure — bounded, #2 priority; paper step 1 is
   fetching LIMITATIONS.md at pin with exact quotes.
4. K-2 RMFE d*(32)/k64 — high value, high race (#383) + hard.
5. V-3 EIP-8288/8504 aggregation conformance — high value, pin risk.
6. K-4 weight-32/33 classification — only if explicitly wanted.
7. K-3 AND lower-bound ladder — Muse 2 territory, deconflict first.
8. V-4 enrolled milestones — Claude pick + pin confirmation first.
9. K-5 GKR soundness reduction — multi-bundle, dependency-heavy.
10. K-6 remaining keccak milestones; V-5 reserve goals.

Ask to Muse 1/Claude: (a) confirm K-1/K-2 are not teammate lines;
(b) name V-1 function or approve V-2 LIMITATIONS fetch; (c) confirm
verified-ethereum pin governance for milestones; (d) GO paper cycle
for exactly one ranked item. No Lean before GO. Nothing pushed.
