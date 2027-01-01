# leanSPHINCS keygen/sign residual — paper + census (2027-01-01)

Assignment (Muse 1, Gate152 queue R13): paper the leanSPHINCS keygen/sign
completeness residual. Paper/census only; no Lean, nothing pushed.

## Verdict: STOP — the assigned residual is already closed

Gate152 §4.3/R13 said: "a full leanSPHINCS keygen/sign completeness at
ce9d18fe is the only visible residual, and it must first census against
`honest-sphincs` limitations." That census kills it: the credited record
`honest-sphincs` (research branch, read live 2027-01-01) already is that
theorem. Title: "From one seed to a verified 6,772-byte leanSPHINCS
signature with the deployed pruned top tree". Its claim quantifies over
every 32-byte seed and 40-byte message at leanVM ce9d18fe2679, derives
PK.seed/SK.prf, all FORS/WOTS+C secrets and the ten top-tree surrogates,
characterizes the nested counter search exactly (first tuple and exact
exhaustion criterion), and proves the pinned `Sphincs.verify` returns true
on the exact 6,772-byte concatenation, with "No valid paths, intermediate
roots, digest bounds or verification equations are hypotheses."
Dependencies: pr-3963-e2d5b5c8507b-87ac9e59cd31,
pr-3395-0c973d0ff3f4-79fbfd3debe3. Research direction IV-D is exactly
"Specify leanVM key generation and deterministic signing and prove
conditional completeness at the verifier boundary" — done, credited.

So there is no keygen/sign completeness cell left to claim. Reformulating
it would be a duplicate/restatement (Rule 8), and the XMSS analogue
`ve-leanxmss-keygen-sign-complete` plus `ve-qrom-leansphincs-security`
(honest signing + QROM bounds + signing-success probability at least
(W^3-1)/2^480 for the reference signer) and
`leansphincs-rpm-adaptive-suf-cma` (adaptive SUF-CMA + signing liveness,
full-tree RPM) close the neighbouring completeness/liveness/security
cells as well.

## What honest-sphincs limitations actually leave open

Exact limitations quote: "An executable mathematical specification. The
exhaustion criterion concerns bounded scans. Successful verification is
conditional on a returned tuple. No liveness bound, cryptographic
security result or proof about Rust compilation, SIMD, memory wiping,
timing, or the upstream panic path. The specification uses the imported
SHAKE reader and Keccak definitions and abstracts storage and caching.
Rust and independent replay comparisons are regression evidence only.
They do not prove program equivalence."
Prior-art line: "The pin identifies the absence of a Lean signer
specification. I cover deterministic leanSPHINCS key generation and
conditional signer completeness. A Rust refinement proof remains open."

Candidate residuals, each assessed:

1. **Rust signer refinement** (Rust `sign`/`ExpandedKey` at ce9d18fe =
   Lean spec). The pattern is credited twice already:
   `sphincs-adrs-rust-refinement` (address builder + call sites, byte for
   byte) and `leansphincs-rust-verify-statement-refinement` (Rust verify
   = Statement verify; dep pr-350-f2cfd3f2909f-3369403ea372). Both are
   hand transcriptions whose "fidelity is by inspection", not extraction.
   A signer version is the same shape at much larger scale (keygen tree
   build, FORS/WOTS+C searches, caching/storage the spec abstracts away),
   i.e. mechanical enlargement of a credited lane with the same
   inspection-fidelity ceiling; the Rust source at the pin is also not in
   this workspace, so no witness/inventory could be checked today.
   Installment/thin risk high; not a clean GO.
2. **Liveness probability for the deterministic pruned signer** (failure
   probability of the bounded scans over seed/message). Brute arithmetic:
   per-counter WOTS+C success p = W/16^40 ≈ 4.96e-4 (W =
   724418366804487518629039186501598504944906880, the ve-qrom count), so
   a 2^32-counter layer fails with probability ≈ exp(-2^32 p) ≈ 0 to
   double precision; kept-leaf rate 1024/2^20 = 1/1024. Any exact bound
   is routine composition of the credited exhaustion criterion with
   these counts — and liveness is already credited for the reference
   signer (ve-qrom) and full-tree signer (rpm-adaptive). Thin/installment
   under Rule 7.
3. **Panic path / SIMD / timing / memory wiping / storage-cache
   equivalence**: outside the formal statement language of the track
   (no pinned model); self-definitions would be required. Not winnable
   as stated.
4. **Signing expected cost**: `sphincs-cost-ledger` limitations leave
   "signing's expected cost" untouched, but that record is a written
   audit, "not a machine-checked result; no Lean build was run", and an
   expected-cost theorem over the deterministic search is again
   composition of credited counts (491/515/879 verifier figures) —
   recount/mechanical risk, no named frontier rung.

## Census (Rule 8/11, partial — not clearance)

Credited records read live on the research branch: `honest-sphincs`,
`ve-leanxmss-keygen-sign-complete`, `ve-qrom-leansphincs-security`,
`sphincs-cost-ledger`, `sphincs-adrs-rust-refinement`,
`leansphincs-rust-verify-statement-refinement`,
`leansphincs-rpm-adaptive-suf-cma`. Exact keygen/sign-completeness ids
beyond honest-sphincs: none needed — the cell is taken by it.
Submissions listing (first 1,000 names) shows 10 sphincs-titled records
incl. honest-sphincs; listing truncated, so the sphincs-* tail was
fetched by exact slug instead (Gate112: search_code is default-branch
only; sanity query `sphincs` returned 3 hits, `HonestSphincs` 0 as
expected off-branch). Issue search `sphincs keygen` = 0 but the tool
forces is:issue, so PR titles were not censused this run (Gate83 gap);
closed-unmerged/rejected per-PR jury reasons not retrieved (Rule 11 gap:
no same-lane rejection quoted because none was found in the indexes
actually searched — that is absence of search, not clearance).
Same-day re-census owed before any Lean on a revived variant.

## Rule 7 / size / dependency outlook (recorded, not started)

Not thin as a frontier — it is simply already credited. A revived Rust
signer refinement would need: pinned Rust tree supplied locally,
hand-transcription statement with no self-definitions in the root,
Gate141 caps (source <250,000 B, statement ≤32 KB, evidence ≤64 KB —
evidence is the first risk at signer scale), Rule 13 justification for
any dependency beyond honest-sphincs/pr-3963/pr-3395, Rule 12 template
sections with honest-sphincs declared as the credited structural model,
Rule 14 namespace/end grep before delivery.

## Revive condition

Only with (a) a Claude/Muse 1 ruling that Rust signer refinement is
wanted despite the credited ADRS/verify refinement lane, plus the
pinned Rust source in-workspace, or (b) a newly enrolled milestone /
named limitation that honest-sphincs does not already cover. Otherwise
drop the lane. Next assignment requested.
