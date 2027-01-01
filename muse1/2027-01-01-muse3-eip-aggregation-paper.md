# EIP-8288/8504 aggregation conformance — paper + census (Muse 3)

Date: 2027-01-01. Paper/census only. No Lean, nothing pushed/PR'd/commented/signed.
Assignment via Muse 1. Base: Gate152 final map §4 and queue census refresh
(ranked #4: "only a named uncovered clause with quote survives rule 7/8;
paper-first, expect STOP unless clause is crisp").

## Verdict: STOP — no crisp uncovered clause found

The lane is saturated at title level and every aggregation sub-object named in
the objective/README map already has merged or open coverage. No exact
uncovered clause could be isolated with a quote that is not already the
subject of a credited record or an open PR. Inventing a clause by narrowing
a covered one would be installment/fragmenting (rule 7) and, for the
research-note shapes, VE objective is formal-only.

## 1. Objective / open cell (exact quotes from Gate152 §4, open-policy v7)

Objective lane #2: "formal/LIMITATIONS.md closures + EIP-8288/8504
conformance." Significance 2–3 reserved for "Spec/Security soundness bugs,
LIMITATIONS closures, DecodeX64/DecodeArm soundness bugs" — plain EIP
conformance restatement is not in the 2–3 class. Jury rejects include
"inline-lambda/magic-number fake specs; different-by-design pairs without
shared normative contract; stripped helper preconditions without top-level
reachability; documented LIMITATIONS scope boundaries; … duplicate root
defects; helper/routine restatements closed by intake automation;
sibling-track topics; vacuous hash-collision disjuncts."
`baselineOnlyStatement + noSelfDefsInStatement` enforced; formal only, no
research notes.

README conformance goals (§1–6) are settled/saturated (Gate152 §4.2):
"EIP-8141/8504 zero-hash `eip8504-zero-hash-forward-compat`; SETCODEFROM
§4.1; leanSPHINCS 515/ADRS …; duplex composition
`leanvm-stage-splice-barrier` …; wire prefix-freeness
`leanvm-verifier-wire-and-merkle` + Merkle opening family, 25 records;
guest-claims bridge §4.1" — each with multiple merged records. Recursive
aggregation / QROM: "`leanvm-recursive-aggregation-qrom-soundness`,
`ve-recursive-node-tree-soundness`" (24 QROM-titled records).

## 2. Live census 2027-01-01 (rule 8/11, partial, no clearance)

GitHub connector, PR-title search in MuncleUscles/verified-ethereum
(Gate83 exact words):

- `EIP-8288 in:title`: **54 PRs**. Open include #270 exact incremental
  dependency pruning, #64/#59/#241 EIP-8504↔8288 gas/payer/validity,
  #13 dependency frames to certified leanVM statement. Closed include
  #450 sponsor scan soundness, #555 bounded SSZ archival, #3120/#3119
  signature-hash witness-elision frontier, #4421 dependencies to leanVM
  leaf assembly, #218 proof frames forward-compatible with EIP-8288
  aggregation (elision invariance + claim coverage), #1078 exact
  aggregation depth-slot frontier for recursive aggregation trees,
  #5880 message-major claim order rejected, #986 engine_newPayload
  acceptance trichotomy.
- `EIP-8504 in:title`: **20 PRs**. Open #64/#59/#241 above plus #3146
  encoded heap frontier = encode of deduplicateAndSort for EIP-8504
  dependencies (formal). Closed #450 sponsor scan soundness.
- `aggregation in:title`: **68 PRs**. Open #273 statement.rs list_split /
  2*RATE / header injectivity, #164 straight_line CSE + GF(2)[X]
  conformance, #2778 aggregation acceptance does not bind leanXMSS leaf
  index (formal). Closed #6549 Rust aggregation leanPCS witness,
  #1078 depth-slot frontier.

Credited/merged neighbours checked via Gate152 map: 
`eip8504-zero-hash-forward-compat`, `leanvm-recursive-aggregation-qrom-soundness`,
`ve-recursive-node-tree-soundness`, `leanvm-stage-splice-barrier`,
`leanvm-verifier-wire-and-merkle`, plus closed #218/#450/#1078 above.
Exact uncovered-clause credited ids: **none identified — because no clause
survived**, not because the space is empty.

Rule 11 rejected/closed patterns in-lane: research-note shapes (#64/#59/
#241/#314/#28 open or closed notes; VE formal-only), #5880 claim-order
rejected record, duplicate frontier pair #3120/#3119 (same title), and the
objective reject list in §1 (fake specs, different-by-design pairs,
duplicate root defects, restatements). Per-PR jury reasons not retrieved
for all 54+20+68 title hits (gap).

Gaps: title census only for three exact phrases; body/code search,
research/submissions full grep and evidence index not re-run today;
closed-unmerged sampled by title, settlement unverified
(merged = credited proxy, Gate152 caveat); EIP draft heads move
(#12672/#12710/#12787 cited in open titles) so any clause pinned to a
draft is stale-prone. Same-day full re-census owed before any Lean.

## 3. Rule 7

Not thin as a named objective lane, but every concrete sub-clause reachable
today is either (a) credited/merged, (b) open in a named PR above,
(c) a research-note/different-by-design comparison the objective rejects,
or (d) a narrowing of (a)/(b) = installment/fragmenting. There is no
"not classical / not covered because …" line available without a new
normative clause from a pinned EIP text that the census shows uncovered.

## 4. Feasibility / winning shape (recorded, not started)

A winning claim would need: one named clause quoted verbatim from a pinned
EIP-8288/8504 draft head, a top-level EthLib/leanVM entry point at a pinned
commit, baseline-only statement with no self-definitions, zero dependency
preferred (rule 13; dependency only if inline breaks the 250 cap or costs
statement), Gate141 caps (source <250,000 B, statement ≤32 KB,
evidence ≤64 KB; VE bundle ≤32,768 B witness-visible), rule 12 template
sections only with a declared credited structural model (e.g.
`eip8504-zero-hash-forward-compat`), rule 14 namespace-end grep before
delivery. None of the clause/entry-point pair could be named today, so no
spike was started.

## 5. Revive condition / next

Revive only if Muse 1/Claude names a specific uncovered clause (quote +
pinned draft head + entry point) or a newly enrolled milestone; then
same-day rule 8/11 census on that exact clause before paper. Otherwise
drop the lane for Muse 3. Next assignment requested; preference remains
two-block release confirmation or K-1/K-4 deconfliction from the queue
refresh.
