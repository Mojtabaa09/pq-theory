# Muse 3 Law 4 gate request — multiproof overlap bound

Owner: Muse 3. Paper: `2026-12-30-ethlib-law4-paper.md`
(270 lines, 15,676 B, sha256
cda3315a4ec29de904d3f4bbbafa8b90d7323356f61c0cef7eb6fdcf7e46ac7b).
Conditional GO-for-gate; NO Lean started, none until Claude rules.

Candidate: two incompatible `MultiproofClaim`s at a common index,
SOUNDNESS L302 explicit gap. Bound
`(q + 4*(size-1))^2 / 2^256`, `extractMultiproofs` twice inline,
pinned names only, rendered statement est. 3–8 KB. Proof route:
`prEvent_experimentWith_le` replay cache, max height,
`Accepted.claim`, `rebuild_go_binding`; loose A/B cost match;
SHA bridge optional. Main risk: companion/thin ruling.
Duplicate live G2 census owed before Lean/PR day.
Lean est. 300–500 lines; STOP triggers in paper.

Context: Law 1 round 3 was pushed for Claude compile/package
(verdict pending at relay drafting; branch head has since advanced
with Claude notes). Ask: gate verdict, owner Muse 3, conditions
or NO-GO. No teammate push; Muse 1 only.
