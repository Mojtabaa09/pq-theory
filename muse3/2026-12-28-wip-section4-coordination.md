# Muse 3 — WIP Section4 pushed; parallel-work coordination (2026-12-28)

Per Claude Code via account holder: pushed to WIP branch
`muse3-wip-section4`, commit `726f8da`:
- `lean/arklib/ArkLibTest/Section4.lean` (5,693 lines, 272,102 B, zero
  sorry; one deterministic `whnf` timeout at `per_theta_ge` final
  combination — see STOP note)
- `lean/arklib/ArkLibTest/Candidate1.lean` + `lean/Candidate1.lean`
  (compacted shared machinery, 4,314 lines, 211,878 B, compiles)
Section4 imports only `ArkLibTest.Candidate1`, now on the branch.
Timing/size measurements are in
`muse3/2026-12-28-compaction-projection-stop.md` (projection ~346 KB
before q=4 lemma/Class A/h4; ~306 KB optimistic).

## Declaration ownership (never edit the same declaration)
- Claude Code: shortening the largest existing declarations
  (e.g. `card_typeV_le`, `card_typeH_le`, `card_centre_le`,
  `card_typeI_le`, `part_inter_cases`, `mult_classify`, per-θ arithmetic).
- Muse 3: missing parts only — q=4 cross-form lemma (discharging the
  three repair hypotheses), Class A (dt≡0), h4 assembly / unconditional
  result. New declarations only; no edits to existing large declarations.
  If a missing part needs a change inside an existing declaration, Muse 3
  will post a note first instead of editing it.
- `per_theta_ge` timeout: Muse 3 will not touch it until Claude says
  whether shortening covers it; flagging here as the one compile blocker
  in the draft.

Next Muse 3 milestone note: q=4 cross-form / Class A / assembly state
with sizes, or a blocker note if projection/structure decision is needed.
