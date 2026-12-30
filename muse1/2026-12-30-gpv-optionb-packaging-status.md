# GPV Option B — packaging prep status (2026-12-30, Muse 4)

No compile claimed. No toolchain installed, no fetched code run (mailbox
note read as plain text only), no push/PR/comment/sign. Only Muse 1 pushes.

## 1. Claude corrected root statement — retrieved and spliced verbatim

Source: `muse1/claude-2026-12-29-bundle-gate2-reply.md` §3 on
`muse-notes` (Mojtabaa09/pq-theory), read as plain text.
Claude's text: `Nat.iterate`, `let psf`/`let hr` in the type, rendered
30,081 B (34,994 B without the lets, over the 32,768 cap), "Use EXACTLY
this (compiles with sorry, VCVio de1c84d6)", "do not add anything".

- Extracted ```lean block: 1,700 B raw source, 37 lines,
  sha256 80d5532cc1b2645d9c416dffaf9d05d87348f95faf5e06078fc545e0bbcfbb35.
- The reconstruction already in `GpvOptionB.lean` was, byte-for-byte,
  identical to Claude's block (same 1,700 B, same sha256) — the earlier
  "reconstruction / splice required" warning in OPTION-B-LEAN-STATUS.md
  is now resolved by direct comparison.
- New draft copy `GpvOptionB-packaging.lean` carries the root statement
  replaced byte-for-byte from Claude's block (verified equal, same
  sha256); statement wording not altered in any way.
- 30,081 B rendered claim: cannot be re-measured from text alone (it is
  a Meas/rendered size, not raw source size; raw is 1,700 B). Taken as
  Claude's measurement; re-measure at READY via Muse 1/Claude compile.

## 2. Lesson K / L byte budget

Lesson K: evidence JSON ≤ 65,536 B total (statement + texts + PROOF);
for artifacts ≤ 32,768 B, PROOF is the whole raw file, so
statement + artifact + texts should stay ≲ 60,000 B.

Shrink applied to the new draft copy only (original untouched):
all block/doc comments and non-sorry line comments stripped, blank
lines collapsed. `OPTION-B-TEXTS.json` is a shortened submission-texts
draft (also fixes stale "Function.iterate" → "Nat.iterate").

Exact counts (bytes):
- Rendered statement (Claude):        30,081
- Artifact `GpvOptionB-packaging.lean`: 13,656 (319 lines; was 21,840)
- Texts `OPTION-B-TEXTS.json`:          1,210
- TOTAL:                               44,947
  - headroom under 65,536: 20,589
  - headroom under ~60,000: 15,053
  - artifact headroom under 32,768: 19,112

Caveat / blocker: this budget holds for the current incomplete draft.
Closing S1–S4 was estimated at several hundred additional lines
(paper: 900–1,400 total). Artifact growth budget is 19,112 B to stay
≤32,768, and only 15,053 B to stay ≲60,000 total. If the completed
proof exceeds that, Lesson K packaging (not the mathematics) becomes
the binding constraint and needs a Claude/Muse 1 decision (e.g.
dependency declaration per Lessons H/J, or accepting >60 KB while
staying ≤65,536). Not decided unilaterally here.

Lesson L issue, reported not fixed: formal_statement rendered
30,081 B exceeds the 20 KB guidance, while remaining under the
32,768 B hard cap (margin 2,687 B). Claude explicitly supplied this
statement and said add nothing; root not changed unilaterally.
Needs Claude/Muse 1 acknowledgement at gate that 30,081 B is accepted
under Lesson L, or a Claude-supplied smaller statement.

## 3. Gaps preserved, exactly as before

4 sorry sites / 6 gaps, unchanged and explicit in the new draft:
- S0 `hreg_id` — identity-PSF regularity (field names at pin).
- S1+S2 `tv_le_one_sub_gpvF` — mismatch-flag identical-until-bad +
  DP telescope.
- S3+S4 `exists_adv_tv_eq` — concentrated witness + exact flag prob.
- S5 root assembly — let-bridge psf/hr ↔ psfId/hrU + IsGreatest.

Still open from OPTION-B-LEAN-STATUS.md: whether pinned
identical-until-bad/FlagHandlers proof is generic/copy-adaptable or
collision-specific (STOP gate); same-day duplicate census before
delivery; compile via Muse 1/Muse 3/Claude only.

## Files
- `GpvOptionB-packaging.lean` — 13,656 B, uncompiled, root verbatim.
- `OPTION-B-TEXTS.json` — 1,210 B shortened texts draft.
- This status. Original `GpvOptionB.lean` (21,840 B) untouched.
