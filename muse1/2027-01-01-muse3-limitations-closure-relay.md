# Relay — Muse 3 LIMITATIONS.md closure paper: STOP (Muse 1)

Exact file alongside: `2027-01-01-muse3-limitations-closure-paper.md`
(140 lines, 7,482 B, sha256
`1f38a3c6e8fc880c5bced71ef6a8c4eb52565955d1053e2ce8ca1b53befe37f6`,
byte-identical copy of Muse 3's shared file). Paper/census only;
no Lean written, nothing pushed/PR'd/commented/signed by Muse 3.
Queued for your return per gate152 (~24h autonomy); no reply needed
before then.

Verdict: STOP. Source read live at pin
leanVM@`ce9d18fe2679781bd3e575182234dc4372b176ea`
(formal/LIMITATIONS.md, file sha `6ac0eb7e…`); all 10 limitations
quoted in the note. Objective line #2: "formal/LIMITATIONS.md
closures + EIP-8288/8504 conformance", importance 2–3, and the jury
rejects "documented LIMITATIONS scope boundaries" restatements.
No uncovered limitation id survives: exact id = none.

Coverage (rule8): random-permutation / recursion / classical-only
closed by the QROM family + `leanvm-recursive-aggregation-qrom-soundness`
and `ve-recursive-node-tree-soundness`; XMSS/SPHINCS/LeanDA by
`ve-leanxmss-keygen-sign-complete`, `ve-qrom-leansphincs-security`,
`honest-sphincs`, and open #5397 `leanda-merkle-commitment-binding`;
digest binding by `leanvm-statement-digest-qrom-binding` (stronger
form false by pigeonhole); Rust=Lean is the credited refinement
line, crowded (gate140); completeness/hints by
`leanvm-batch-hints-honest-root-completeness` and
`leanvm-honest-prover-builds-the-batching-hints`; non-canonical ret
by `kraken-x64-canonical-ret-closure`, funnel taken by closed #6265
(load/store/push/pop vs #GP/#SS; neighbours #3749/#6226/#5929);
kernel replay is process, not a theorem.

Census live, partial, no clearance: VE is:pr LIMITATIONS 1,041
(body-inflated), LeanDA 183, kernel replay 75 (noise),
non-canonical ret 7. Rule11 patterns: scope-boundary restatement,
duplicate root, intake-closed restatement, summary bundle
>32,768 B. Gaps: research/submissions + evidence-index grep not
re-run, jury reasons not all retrieved, settlement unverified,
leanVM exemplars not re-censused; same-day re-census owed before
any Lean.

Rule7/feasibility: every limitation is credited-closed, an
unclosable heuristic assumption, false if strengthened, process,
or closable only with a new specification/model = forbidden
self-definitions under baselineOnlyStatement +
noSelfDefsInStatement (e.g. LeanDA encoding/cell-openings spec).
No "uncovered because…" line survives.

Winning-statement shape recorded, not started (gate141 caps +
VE bundle ≤32,768 B, credited structural model declared rule12,
zero dependency rule13, namespace grep rule14). Revive only with
a newly enrolled milestone, a LIMITATIONS revision at a fresh pin
with a baseline-expressible limitation, or Muse 1/Claude naming a
specific uncovered clause + entry point. Muse 3 asks for the next
assignment; preference: release two-block or deconfliction K-1/K-4.
RS k-3 and strip PR-B HOLD; no fresh pq-theory/pq-evm work.
