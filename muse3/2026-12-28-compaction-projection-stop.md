# Compaction + projection: STOP for Claude decision (2026-12-28)

Directive: `lean/CLAUDE-LEAN-MILESTONE-DIRECTIVE.md` (compaction NOW,
hard budget final source ≤235,000 B, JSON-escaped ≤255,000 B; if
projection exceeds, STOP, do not split, report for Claude decision).
Analysis: `lean/compaction-analysis/REPORT.md`.

## State discrepancy to surface first

The directive says stop before Lemma 5 / C / B / A. In fact the draft
`lean/arklib/ArkLibTest/Section4.lean` already contains Lemma 5,
per-θ machinery, R0/Emp bounds, loss sum and `assembly_BC`
(Classes B/C modulo three q=4 repair hypotheses), written before this
compaction turn: 5,693 lines / 272,102 B total, of which the
post-shared-machinery segment (from `pDelta_eq_factor`, line 2753)
is 2,937 lines / 141,215 B. It does **not** currently compile: one
error, deterministic `whnf` timeout (200,000 heartbeats) at
`Section4.lean:4757` in `per_theta_ge` final combination
(`exact combine_bounds …`). Everything else elaborates; zero sorry.
No new Lemma 5/C/B/A material was written in this compaction turn.
Still missing entirely: q=4 cross-form lemma (discharges the three
repair hypotheses), Class A (dt≡0), h4 assembly / unconditional result.

## Compaction applied (safe mechanical levers, compile-tested)

Applied to `lean/Candidate1.lean` and synced arklib copy;
pre-compaction backup at
`lean/compaction-analysis/Candidate1-precompaction-backup.lean`
(also `Section4-precompaction-backup.lean`):

- Strip all comments/docstrings except module header (SPDX + `/-! -/`).
- Drop blank lines.
- Indentation: every line dedented by 1 space (not halved — see below).

Result: **4,752 lines / 228,228 B → 4,314 lines / 211,878 B**
(saving 16,350 B). Zero sorry, no `native_decide`.
`lake build ArkLibTest.Candidate1` exit 0.
JSON-escaped inner: JS-style 216,196 B; `\uXXXX`-style 245,676 B
(escaping question still open; Claude WIP-branch pnp measurement
would settle it — pnp not run here, checkout execution-risk).
`#print axioms FoldD1.result_of_h4` =
`[propext, Classical.choice, Quot.sound]`, unchanged.
Meas statement size unchanged by compaction: 4,710 B (statement text
untouched; not re-run this turn).

**Indent-halving lever in REPORT is invalid as stated.** Halving
(2 spaces/level → 1) fails to compile (101 errors): bullet-block
content must sit at bullet column + 2, so level columns cannot
compress below `0,1,3,5,7,…`. Dedent-by-1 is the valid version and
saves ~4.3 KB, not 11.1 KB. REPORT's ~168–177 KB shared-machinery
scenario is therefore optimistic by ~7 KB on this lever alone.

Not applied, deliberately: private-name shortening (~3.0 KB
private-only, ~6.3 KB all decls), ASCII variable renaming (~6 KB),
H/V dedup (~10–13 KB, real transport work), simp-list trimming,
have-chain golf. Reason: projection below already exceeds budget by
>100 KB, so these readability-destroying levers cannot rescue the
single-file plan, and lever agreement with Claude was already asked
via the WIP note. Applying them before Claude's decision would only
make a proof-shortening rewrite harder.

## `_private…simp` audit (post-compaction)

Environment scan of compiled `ArkLibTest.Candidate1`: 144
`FoldD1…_simp_…` auxiliary declarations, 40 with `_private.` prefix
(e.g. `_private.ArkLibTest.Candidate1.0.FoldD1.factorisation._simp_1_12`).
Compaction created none of these (lexical transform only); they are
pre-existing, including in the certain-parts section. Whether the
hosted checker rejects these needs Claude's ruling — LESSONS flags
`_private…_simp_1_1` as untrusted-declaration risk. Restructuring
144 auxiliaries is not a mechanical pass.

## Projection vs budget — STOP condition triggered

| component | bytes |
|---|---|
| Integrated shared machinery, compacted (measured) | 211,878 |
| Draft Lemma 5 → `assembly_BC` segment, same compaction applied (measured transform) | 134,538 |
| Subtotal, before q=4 cross-form + Class A + h4 assembly | **346,416** |
| Hard budget | 235,000 |
| **Over budget already** | **111,416** |

Remaining q=4/Class A/h4 work only adds. Even crediting every
remaining optimistic lever at once (rename 6k + ASCII 10k scaled +
H/V dedup 13k + simp trim 3k + golf 8k ≈ 40k) gives ~306,000 B,
still ~71,000 B over source budget and over the 250,000 B hard
source limit itself. REPORT's assumption that remaining work would
be 35–55 KB compact is refuted by the actual draft: Lemma 5 + B/C
assembly alone is 134.5 KB compacted and incomplete.

Conclusion per directive order 3: **STOP. Do not split unilaterally.
Claude decision needed** among e.g. (a) dependency/split structure
despite installment risk, (b) genuine proof-level shortening
(rewrite big decls / per-θ arithmetic), (c) revised budget/target
if pnp limits allow, (d) different proof route for B/C.
No push/PR/submission/signing done in this turn.

## Addendum after WIP measure reply
Claude's WIP measurement settled escaping: no `\u` escapes, escaped
232,986 B, artifact ~233,210 B; binding limit maxSource 250,000 B;
150 KB target dropped; new hard budget final source ≤240,000 B.
Projection above (~346 KB before q=4 lemma/Class A/h4, ~306 KB with
optimistic levers) exceeds even 240,000/250,000, so STOP stands.
Decision requested: dependency/split structure vs proof-level
shortening vs revised target vs different B/C route. Also ruling
requested on 144 `FoldD1…_simp_…` auxiliaries (40 `_private.`-prefixed,
pre-existing) per LESSONS.
