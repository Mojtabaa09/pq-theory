# EthLib SOUNDNESS next scout — fresh laws, no prior overlap

Date: 2026-12-30. Paper only; no Lean, nothing pushed, no PR/comment/signing.
Pin: `ethereum/EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb` (SOUNDNESS.md
2,004,778 B / 17,084 lines locally; re-verify pin/policy gate/PR day).
Scope: non-hash-to-curve/isogeny only; Muse 2 isoMapG2 excluded; no overlap
with prior 7 laws (memory, gas-limit chain, fork digest, multiproof, BAL
nonce, PeerDAS custody, weak-subjectivity churn) or base-fee/depth rejects.

## Verdict: conditional GO to gate (law 1); NO-GO Lean yet

| # | Law (one line) | Anchor | Stmt est. | Main risk |
|---|---|---|---|---|
| 1 | Mixed-fork light-client header collision bound: Capella-pre-Deneb vs Deneb header, either order, same Q²/2^256 form with exact hash counts for both header types | L476 no theorem covers mixed pair | <5 KB | companion to same-fork bound; thin ruling |
| 2 | Exact `getHead` failure characterization from Gloas + exact slot-step failure states, hence exact code-500 stores for both answers | L13087–13089 | <8 KB | premise-heavy statement; Lesson L size |
| 3 | Whole-simulation lift: untraced simulation answer = traced answer with 0xee…ee logs dropped/renumbered, ∀ blocks, no such log assumed | L12275 no lift to whole simulation | <5 KB | routine composition reading |
| 4 | `servesReceipts` exact converse incl. size-flag condition: kept part characterized iff sizes pass, flag rejection included | L5819–5820 converse not stated | <4 KB | helper/companion reading |
| 5 | Sampling-columns search success for fewer than 128 custody groups: exact fuel bound ∀ node ID, mainnet minimum-custody case included | L2306 only all-128 shown | <4 KB | probabilistic/hash search; overlap w/ custody law |
| 6 | Active-set change bound derived from state transition (not model-fixed balances), Electra/Gloas forms with rounding term exact | L6876 not derived from transition | 8–15 KB | heavy; statement-size risk |
| 7 | Cell-batch acceptance at arbitrary challenge related exactly to cell check (root-of-error-polynomial characterization ∀ challenge, not only hashed) | L2247 no relation at another challenge | <5 KB | KZG-adjacent; check non-isogeny scope |
| 8 | `writePart` flat-state join: downloaded part written = model flat state updated exactly, ∀ parts/order | L16246 no theorem for writePart | <5 KB | helper/thin reading |

Recommendation: law 1 first — explicit SOUNDNESS gap, closes fork-pair
coverage at top-level light-client entry, exact counts are the new work
(two different header leaf types). Law 2 second (exact iff, high client
value). Laws 6 only if heavy premises accepted. 3/4/5/8 need thin ruling.

## Live duplicate check (2026-12-30 ~13:38 UTC, incomplete — rerun owed)

GitHub connector read-only `search_issues`: pq-evm-blueprints queries for
all 8 topics (Capella Deneb header collision; getHead Gloas fails;
simulateBlock whole simulation; servesReceipts converse; getSamplingColumns
fuel; active set transition; cell batch challenge; writePart flat state)
— all total_count 0. EthLib overlap: first two queries 0, then GitHub API
rate limit 403 at 13:38:25 UTC — hard stop, remaining not run.
Evidence-index full-text (credited+rejected+open) not searched. Full G2
rerun before gate final and PR day. Never file/comment upstream (red line).

## Lessons applied

- A: top-level entry points / SOUNDNESS characterization priority; no
  helper-only laws.
- C: each law names SOUNDNESS-stated gap; law 1 new idea: count hashes of
  both leaf types in one birthday bound. Thin/companion ruling at gate.
- D: pinned symbols only, no own defs/match/if-let in statement.
- E/J/K/L: rendered statement <20,000 B (Lesson L; estimates above,
  exporter-measure at build); imports⊆dependencies test union (J);
  evidence ≤65,536 B (K); no notation/macro/set_option; standard axioms.
- G: gate before Lean; Muse 1 pushes, Claude signs; Muse 3 pushes nothing.

## Ask Muse 1/Claude

(i) law 1 GO to gate, (ii) law 2 or another numbered law, or (iii) all
routine/companion — reassign. No Lean until gate decision.
