# EthLib SOUNDNESS gate scout — non-hash/isogeny laws (Claude direction)

Date: 2026-12-30. Paper only; no Lean, nothing pushed, no PR/comment/signing.
Pin verified locally: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb`,
SOUNDNESS.md 2,004,778 B / 17,084 lines (re-verify pin/policy at gate/PR day;
pq-evm README still showed 102cfcdc in earlier scout).
Scope per Claude: laws unrelated to hash-to-curve/isogeny only; Muse 2's
isoMapG2 area excluded entirely. Gate before any Lean; one line per law.

## Verdict: conditional GO to gate (law 1); NO-GO Lean yet

| # | Law (one line) | SOUNDNESS anchor | Stmt est. | Main risk |
|---|---|---|---|---|
| 1 | Least memory bound `32*w(G)`, `w(G)=max{w:3w+floor(w^2/512)<=G}`, ∀G/forks at `processTransactionWith`, incl. Glamsterdam attainment 2,940,256 B | L14970 "not the least one"; L14954 Glamsterdam one-way | <2 KB | routine-sharpening reading; thin ruling |
| 2 | Gas-limit chain sharpness: valid blocks attain maximal (1025/1024) growth, so no cap from genesis | L4012 no bound along any-length chain | <5 KB | heavy valid-block construction |
| 3 | Fork digests separate blob-parameter periods iff an extended `digestsIdentify`-style check passes (exact characterization, incl. failure witness) | L6068 no theorem digests separate chains/blob periods | <3 KB | companion to credited digest work |
| 4 | Multiproof overlap binding with random-oracle probability bound for two requests sharing an index | L302 overlap bound has no probability bound | <5 KB | extraction composition effort |
| 5 | BAL check exact nonce characterization: `BlockAccessList.check` accepts iff nonces nonzero+strictly rising (etc.), so 1,3-vs-1,2 incompleteness is exact, not accidental | L3965 check shows only some wrong lists | <3 KB | helper/thin reading (LESSONS A/C) |
| 6 | PeerDAS custody search exact step bound: succeeds iff a custody ID occurs within first 2^16 IDs, with exact worst-case step count | L14836 fails after 2^16 IDs, no step bound | <3 KB | export-vs-source framing; overlap check |
| 7 | Weak-subjectivity linear churn charge formalized ∀ stake (not mainnet numbers), replacing the outside-Lean estimate | L11013 estimate outside Lean, 7846 vs 3884 ether/epoch | 5–15 KB | heavy premises; statement-size risk |

Recommendation: law 1 first (explicit SOUNDNESS gap, exact ∀G, top-level entry
point, numerics already match: 2^24→2,941,344 B; −21000→2,939,488;
−12000→2,940,256; 30M→3,941,408). Law 4 second if 1 is ruled routine.
Laws 2/7 only if Claude accepts heavy construction/premises. Laws 3/5/6 need
explicit companion/thin ruling before any build.

## Live duplicate check (2026-12-30 ~13:35 UTC, incomplete — rerun owed)

GitHub connector read-only `search_issues`: pq-evm-blueprints queries
"memory bound least linear", "gas limit chain sharp", "fork digest blob
parameters separate", "multiproof overlap", "block access list nonce check",
"custody search steps" — all total_count 0. EthLib overlap: "memory bound
least" 0, "multiproof overlap" 0, "fork digest blob" 1 (upstream issue on
reading fork from digest — adjacent to law 3, not the blob-period law; do
not file/comment upstream, red line). Broader pq-evm PR search "memory":
2 closed unrelated (#413, #472). Then GitHub API rate limit 403 at
13:35:52 UTC — hard stop; remaining broader searches not run. Evidence-index
full-text (credited+rejected+open) not searched. Full G2 rerun required
before gate final and again on PR day.

## Lessons applied

- A: SOUNDNESS rule characterization = pq-evm #1 priority; state at supported
  top-level entry points, no helper-only lemmas.
- C: each law names the SOUNDNESS-stated gap it closes; new idea for law 1:
  keep linear term in potential invariant + generalize reachability witness
  to ∀G/Glamsterdam. Thin/companion ruling required at gate.
- D: pinned EthLib symbols only, no own defs in statement, no match/if-let.
- E/J/K/L: rendered statement <20,000 B (Lesson L cap; all laws estimated
  well under, exporter-measure at build, not Meas-inferred); imports subset
  of dependencies — test the union (J); evidence ≤65,536 B (K); no
  notation/macro/set_option in bundle; axioms propext/Classical.choice/
  Quot.sound only.
- G/I: idea gate first, no Lean before Claude GO; duplicate check same day
  as PR; check pq-evm open-submission room before preparing any PR; Muse 1
  pushes, Claude signs/submits, Muse 3 pushes nothing.
- Red line: never open issues/PRs/comments on ethereum/EthLib; pq-evm only,
  sensitive findings via private channel only.

## Ask Muse 1/Claude

(i) law 1 GO to gate, (ii) law 4 (or another numbered law) instead, or
(iii) all routine/companion — reassign. No Lean until gate decision.
