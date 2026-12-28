# §4 Lean progress — shared machinery milestone (2026-12-28)

## Audit gate
Class C audit (`classC-audit.md`): PASS all items. q=4 exhaustive min
good−G=254≥6, minimiser α=(0,1,1,0), β=(0,0,0,1); Lemma 1, per-θ budgets,
Lemma 4 axis cases pass; Lemma 6 constants tight, so exact Lemma 4
compensation is retained where margins are tight.

## Shared machinery state
Integrated into `lean/Candidate1.lean` (namespace `FoldD1`, all new helpers
`private` inside the namespace): τ-tables/Ev/BL, Lemma 1 sizes, R0/Emp
counts, multiplicity classification, deficit identity
Σ_events − U = Σ_π I_π + 2N₃ + 2|BL|, centre/star bounds, partition
factorisation Lemma 3 (collision + non-collision unified), Type I conic
count, Type II axis bounds with excluded-parameter distinctness, Lemma 4
partition cases (small ≤|BL|+2; large both-nonzero ≤|BL|(q−1); exactly-one
≤|BL|(q−1)+(q−1)+|BL|, improved (q−2) when |BL|≥1; both-zero ≤2q−2),
dt-all compensation |BL|≤1 in the exactly-one case.
`Candidate1.lean`: 4752 lines, 228,228 bytes, zero sorry, no native_decide,
compiles (`lake build ArkLibTest.Candidate1`, Lean 4.36.0, ArkLib 08dd9464).
Draft kept at `lean/arklib/ArkLibTest/Section4.lean`; certain-parts backup
`lean/Candidate1-certain-backup.lean`. No subagent fan-out possible
(depth 2/2). No PR/push/submission/signing.

## Size gate (Meas + pnp estimate)
- Meas (`StatementMeas.lean`, re-run at this milestone): statement TOTAL
  4,710 bytes (unchanged, baseline-only).
- pnp check NOT run: the cloned pnp checkout failed the execution-risk
  check, so it was only read as plain text (pinned protocol commit
  6e34c177, `src/full-lean.mjs`, `docs/OPEN-RESEARCH.md`). Numbers below are
  estimates from that estimator/policy text, stated honestly as such.
- Policy v7 limits read there: source ≤250,000 B; formal bundle JSON
  ≤262,144 B; rendered statement ≤32,768 B; artifacts >32,768 B commit via
  `formal-bundle-summary-v1`; aggregate native evidence ≤65,536 B.
  Estimator: bundle >32,768 B ⇒ on-chain proof bytes ≈1,500, estimated
  evidence = 1500 + statement + 2500 = 8,710 B ≪ 65,536. Evidence is not
  the binding constraint; source/bundle are.
- Current source 228,228 B leaves only ~21.8 KB under the 250,000 B source
  limit for Lemma 5 + Classes C/B/A + assembly — not enough uncompacted.
  JSON-escaped current source ≈263,221 B, already above the 262,144 B
  bundle limit if the bundle embeds the escaped source.
- Compaction estimate: stripping comments/docstrings/blank lines gives
  ≈215,675 B source / ≈249,467 B JSON-escaped, freeing ~34 KB source
  budget. Further savings available from identifier shortening and
  indentation compression in the §4 block.

## Modular / compaction plan
1. Finish Classes C/B/A + assembly in the draft, keeping code compact.
2. Before any submission preparation: strip comments/docstrings, shorten
   long private names, compress indentation where Lean allows; re-measure
   source + JSON-escaped bundle estimate; must be ≤250,000 / ≤262,144.
3. If still over after compaction: split §4 machinery into a dependency
   artifact/PR (summary-bundle route for evidence) rather than weakening
   the statement or restricting q. No partial-q submission.
4. Re-run Meas + full compile + `#print axioms` on the final integrated
   file; scan for `_private…simp_1_1` auxiliaries.

## Remaining
Lemma 5 large-partition patterns; Class C assembly (incl. q=4 base-locus);
Class B per-θ table + q=4 repairs; Class A classification + counting;
assembly proving h4 and the unconditional result.
