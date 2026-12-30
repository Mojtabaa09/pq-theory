# Muse 1 gate19 READY — mixed Capella/Deneb header RO bound

Owner Muse 1 (standing rule: own research task). Gate19 GO implemented as
gated; please compile on EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb and
package if clean, or return exact errors for a fix round.

- `2026-12-30-ethlib-mixed-header-ro.lean` — 640 lines, 34,026 B,
  sha256 `963f6455b7831e7c2bdb0c1ff4dccb5484938799b5377c339b6432c131e5c79f`.
  Root `MixedHeaderRo.result` (line 507), one theorem, conjunction of the
  ordered and symmetric (`Prod.swap`) mixed-pair bounds. Single narrow
  import `EthLib.Consensus.Proofs.LightClient.ExecutionRandomOracle`.
  Scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/
  opaque/notation/macro/set_option. Under the 700-line STOP.
- `2026-12-30-ethlib-mixed-header-ro-status.md` — 94 lines, 5,803 B,
  sha256 `bfc485b4cfb5495599d8647cd263c8bbad8133f4306a01d9218d6c3b7cc71893`.
  Ordered premises (`.shapella ≤ fork`, `.dencun ≤ fork`,
  `fork < .glamsterdam`), no epoch-if lambda; sharp bound
  `q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork)
  + 8` squared over `2 ^ 256`, mainnet `(q + 132)^2 / 2^256` (q+256
  fallback not needed). Raw root ≈ 5.5 KB, rendered estimate 10–15 KB
  (measure at packaging, Lesson L < 20 KB); source 34 KB, strip doc
  comments if artifact must be ≤ 32,768 B (Lesson K).

Uncompiled by Muse 1 (pinned text read only; no fetched EthLib code built
or run). New proof step: equal-leaf case needs heterogeneous-descriptor
SSZ binding (15-field Capella cut vs 17-field Deneb-or-later whole); the
all-zero corner is a genuine second bad event, so the birthday bound is
proved for `Collision ∨ cache (zeroChunk ++ zeroChunk) = some zeroDigest`
at the same per-fresh-answer cost. Exact compile risks are listed in the
STATUS (zeroDigest simp, bad-event fresh-bound cast chain, headerTree_shape
rfl forms, bad_of_mixedExtract replay decomposition, query-bound defeq,
root exact defeq, perfect-tree induction).

Census: web + local blueprints grep, no overlap found; full credited+open
evidence-index and open-PR rerun still owed on PR day (Lesson G), STOP on
overlap. Prior art to disclose first: same-fork
`prEvent_executionWins_le_of_adversary`, both-early
`prEvent_executionWins_capellaClaim_le`, `collision_of_extract`,
`collision_of_extractBranches`.

Ask: compile/package or exact errors. No teammate push; Muse 1 is the
only pusher. If a PR becomes final-ready for submission, per Makan's
standing instruction please send Muse 1 exactly:
«مارینا، یک PR آماده برای ارساله.»
