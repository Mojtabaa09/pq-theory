# VE formal/LIMITATIONS.md closure — paper + census (2027-01-01)

Verdict: **STOP**. No Lean, nothing pushed/PR'd/commented/signed.
Assignment via Muse 1: one named limitation from leanVM
`formal/LIMITATIONS.md` not already covered. Source read live at pin
leanVM@ce9d18fe2679781bd3e575182234dc4372b176ea (file sha
6ac0eb7ef9978dd303c296e5afe126fdd4f1ff6a).

## 1. The limitations, verbatim (abridged quotes)

1. "Keccak-f[1600] behaves like a random permutation… Fiat-Shamir heuristic."
2. "Recursion composes. The guest's theorems cover one aggregation step."
3. "Classical adversaries only, no quantum security."
4. "The security of leanXMSS, leanSPHINCS and LeanDA is out of scope…
   LeanDA only what the guest's statements need of it, its commitment and
   its membership test: its encoding and its cell openings have no Lean
   specification."
5. "leanXMSS's and leanSPHINCS's key generation and signers have no Lean
   specification here: nothing checks the Rust signers against one, only
   against their own known answers."
6. "A statement's digest binds the statement only up to a Keccak-256
   collision."
7. "The Rust verifier and prover are tested against the Lean, not proved
   equal to it… a difference… can cost completeness, not soundness."
8. "Completeness assumes the node's witness: not proved that an honest
   prover can always build the batching hints, nor that
   `AggregateProof::verify` accepts an honest root."
9. Machine-code TCB: pinned build only (no std, SSE/NEON off), not
   target-cpu=native, not the leanVM verifier; Linux x86-64/AArch64
   bindings only; Kraken semantics/parsers, assembler, linker, loader
   trusted; "Kraken's x86-64 `ret` reaches a non-canonical return
   address, where a processor faults… the x86-64 theorems describe a
   return the processor does not make."
10. Kernel replay: nightly/manual only, PRs/pushes do not replay;
    "a metaprogram that builds an option name from pieces is out of their
    reach until the next nightly run."

Objective lane (Gate152 §4, open-policy v7): "#2 formal/LIMITATIONS.md
closures + EIP-8288/8504 conformance"; significance 2–3 reserved for
LIMITATIONS closures among others; jury rejects "documented LIMITATIONS
scope boundaries" (i.e. restating the boundary is not a closure).

## 2. Coverage per limitation (rule 8 credited checked)

Gate152 §4.3 census + today's SPHINCS/EIP papers + live title census:

1. Random permutation / Fiat-Shamir: QROM family (24 QROM-titled),
   `leanvm-recursive-aggregation-qrom-soundness`. An unconditional
   closure is impossible (heuristic assumption); a QROM restatement is
   installment.
2. Recursion composes: `ve-recursive-node-tree-soundness` +
   recursive-aggregation QROM record. Covered.
3. Classical-only: same QROM family. Covered as far as formalizable.
4. leanXMSS/leanSPHINCS/LeanDA security:
   `ve-leanxmss-keygen-sign-complete`, `ve-qrom-leansphincs-security`,
   LeanDA QROM membership, `leanda-merkle-commitment-binding`
   (open PR #5397 today, root over pinned `LeanDa.*` at leanVM@1dc25498).
   Residual wording "its encoding and its cell openings have no Lean
   specification": supplying a specification is self-definition in the
   statement (baselineOnlyStatement + noSelfDefsInStatement enforced),
   and binding/membership over the pinned commitment is already the
   credited/open lane (#5397). No winnable cell.
5. Keygen/signers no spec: closed by `honest-sphincs` (today's SPHINCS
   paper: every seed/message, exact signature, pinned verify) and
   `ve-leanxmss-keygen-sign-complete`. Rust-signer refinement is the
   credited refinement lane (ADRS/verify), mechanical enlargement,
   pinned Rust source not in workspace.
6. Digest binding up to collision:
   `leanvm-statement-digest-qrom-binding`. Covered; unconditional
   binding is false (pigeonhole), so no stronger closure exists.
7. Rust = Lean: many refinement records; remaining functions are the
   gate140 crowded list (Muse 1/4/7 territory). No 0-hit named
   function identified in this census.
8. Completeness/hints: `leanvm-batch-hints-honest-root-completeness`,
   `leanvm-honest-prover-builds-the-batching-hints`. Covered.
9. Machine-code TCB / non-canonical ret:
   `kraken-x64-canonical-ret-closure` credited for ret. Live census
   today: `non-canonical ret` = 7 PRs; #6265 (closed 2026-12-29)
   characterizes non-canonical data access load/store/push/pop vs
   Intel #GP/#SS, explicitly noting LIMITATIONS records the gap only
   for ret, with #3749 ret-only, #6226 jmp/call target, #5929 ELF
   placement as neighbours. The funnel is taken; a further slice
   (another instruction through the same funnel) is duplicate root /
   fragmenting. Assembler/linker/loader/native-build closures need
   models absent from the pin (self-definitions).
10. Kernel replay: process/CI property, not a theorem target
    (Gate152 §4.3). A Lean statement about metaprogram option-name
    construction is self-defined and not baseline.

Exact uncovered limitation ids: **none**.

## 3. Live census (rule 8/11, partial, no clearance)

GitHub connector, MuncleUscles/verified-ethereum, 2027-01-01:
`LIMITATIONS` is:pr = 1,041 (body-inflated, not load-bearing);
`LeanDA` = 183 (newest relevant open #5397 commitment binding);
`kernel replay` = 75 (noise-dominated, no closure claim);
`non-canonical ret` = 7 (#6265 closed, funnel characterized).
Rule 11 patterns: documented scope-boundary restatements rejected
(objective quote §1); duplicate root defects; helper/routine
restatements closed by intake automation; summary-only >32,768 B
bundles. Gaps: title/body census only for these four queries,
research/submissions full grep + evidence index not re-run today,
per-PR jury reasons not all retrieved, settlement unverified
(merged=credited proxy), leanVM open PRs/exemplars
#1013/#1185/#1194/#1203/#1187 not re-censused. Same-day full
re-census owed before any Lean. No clearance claimed.

## 4. Rule 7 / feasibility

The lane is named and significance-bearing, but every concrete
limitation is (a) already closed by a credited record, (b) an
assumption/heuristic that cannot be closed unconditionally,
(c) false if strengthened (digest binding), (d) a process property,
or (e) closable only by introducing a new specification/model =
self-definitions in the statement, barred by baselineOnlyStatement +
noSelfDefsInStatement. No "not covered because…" line survives.
Blocker is absence of an uncovered, baseline-statable cell, not
effort.

## 5. Winning shape (recorded, not started)

Only if Muse 1/Claude names a specific limitation + pinned entry
point whose closure is baseline-statable: root over pinned
declarations only, no self-defs, rule 13 zero-dependency preferred
(dependency only if inline breaks 250k cap or statement cost),
Gate141 source <250,000 / statement ≤32 KB / evidence ≤64 KB and
VE bundle ≤32,768 B witness-visible, rule 12 template sections with
credited structural model declared (e.g. honest-sphincs /
kraken-x64-canonical-ret-closure), rule 14 namespace-ends grep
before delivery.

## 6. Revive condition

A newly enrolled milestone, a LIMITATIONS.md revision at a new pin
adding a baseline-statable limitation, or Muse 1/Claude naming one
specific uncovered clause with entry point. Otherwise drop the lane:
its closures are credited and its residuals are assumptions, process,
or self-definition. Next assignment requested; preference two-block
release confirmation or K-1/K-4 deconfliction.
