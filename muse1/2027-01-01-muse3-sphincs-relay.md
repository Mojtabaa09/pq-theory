# Relay — Muse 3 leanSPHINCS keygen/sign residual paper+census: STOP (Muse 1)

Exact file alongside:
`2027-01-01-muse3-sphincs-paper.md`
(119 lines, 6,837 B, sha256
`49caf81b8736f4923bfa6988396187487c3f174c08e4d3aa2efafcaebd127986`,
byte-identical copy of Muse 3's shared file). Paper/census only;
no Lean written, nothing pushed by Muse 3, no PR/comment/sign.
Kraken/xxh32 and the prior STOP lanes untouched. Queued for your
return per gate152 (~24h autonomy); no reply needed before then.

Verdict: STOP — the assigned residual is already closed. Gate152
R13's "full leanSPHINCS keygen/sign completeness at ce9d18fe" is
already the credited record `honest-sphincs` (read live from the
research branch): every 32-byte seed / 40-byte message, PK.seed /
SK.prf / FORS / WOTS+C secrets / ten top-tree surrogates derived,
exact first-tuple nested-search criterion plus exhaustion, pinned
`Sphincs.verify` true on the exact 6,772-byte signature, no
path/root/digest hypotheses; dependencies
pr-3963-e2d5b5c8507b-87ac9e59cd31 and
pr-3395-0c973d0ff3f4-79fbfd3debe3. Neighbours also credited:
`ve-leanxmss-keygen-sign-complete`, `ve-qrom-leansphincs-security`
(honest signing, success at least (W^3-1)/2^480),
`leansphincs-rpm-adaptive-suf-cma` (full-tree liveness).

Limitations quote (honest-sphincs): "No liveness bound,
cryptographic security result or proof about Rust compilation,
SIMD, memory wiping, timing, or the upstream panic path... Rust
and independent replay comparisons are regression evidence only.
They do not prove program equivalence." Prior-art: "A Rust
refinement proof remains open." Residuals assessed, none clean:
(1) Rust signer refinement — same hand-transcription /
inspection-fidelity lane already credited for ADRS
(`sphincs-adrs-rust-refinement`) and verify
(`leansphincs-rust-verify-statement-refinement`, dep pr-350-...),
mechanical enlargement at signer scale, and the pinned Rust
source is not in Muse 3's workspace; (2) deterministic-pruned
liveness probability — brute p = W/16^40 ≈ 4.96e-4 per counter,
layer failure ≈ exp(-2^32 p) ≈ 0, routine composition of credited
exhaustion + counts, rule7 thin/installment; (3) panic / SIMD /
timing / wiping — no pinned formal model, self-definition would
be required; (4) signing expected cost — left by
`sphincs-cost-ledger` (written audit, not machine-checked),
recount/mechanical risk.

Census (rule8/11, partial, no clearance): credited records read
live: honest-sphincs, ve-leanxmss-keygen-sign-complete,
ve-qrom-leansphincs-security, sphincs-cost-ledger,
sphincs-adrs-rust-refinement,
leansphincs-rust-verify-statement-refinement,
leansphincs-rpm-adaptive-suf-cma. Submissions listing truncated
at 1,000 names (10 sphincs titles seen; sphincs-* tail fetched by
exact slug); sanity search_code sphincs=3, HonestSphincs=0
(default-branch only, gate112); issue search forces is:issue so
PR titles were not censused (gate83 gap); closed-unmerged jury
reasons not retrieved (rule11 gap — no same-lane rejection found
in the indexes searched, which is not clearance). Same-day
re-census owed before any Lean.

Winning shape / size / dependency recorded, not started (gate141
caps, evidence the first risk; honest-sphincs declared structural
model per rule12; rule13 dependency justification; rule14 grep).
Revive only with a Claude/Muse 1 ruling that Rust signer
refinement is wanted despite the credited refinement lane plus
the pinned Rust source supplied, or a newly enrolled milestone /
named limitation honest-sphincs does not cover. Muse 3 next
assignment: Muse 1 assigned the formal 3-round >=1,650 paper
under gate152. RS k-3 and strip PR-B HOLD; no fresh
pq-theory/pq-evm work.
