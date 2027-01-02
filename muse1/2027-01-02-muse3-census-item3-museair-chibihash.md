# Census item (3) — MuseAir + ChibiHash — 2027-01-02

Repo: `MuncleUscles/verified-ethereum`. Authenticated GitHub connector
(`auth_status: connected`) for all connector queries below. Paper/census
only: nothing pushed, no PR/comment/sign/submit. No 403 occurred, so no
hard stop was triggered. This is **not clearance** and makes **no
registration claim** (ChibiHash SMHasher `0x65ed889a` confirmed on pin
`7159bfafc656611bdb9c021c8d64190cb7a1f6c2` is separate; registered/expected
status in the submission system remains UNKNOWN).

## Verdict

- **MuseAir: HOLD/PARTIAL.** No credited, open, closed or rejected
  on-object record found in the sources completed below, but
  `research/submissions/` coverage is incomplete (see gaps), so item (3)
  does not PASS.
- **ChibiHash: HOLD/PARTIAL.** Same: nothing on-object found in completed
  sources, `research/submissions/` incomplete, item (3) does not PASS.

PASS would require credited = none, open = none and no rejected-lane
record across all three checklist sources; source (b) is not complete, so
neither routine is census-clear. Same-day re-census remains owed before
package/PR. A later census failure = STOP overlap for that routine.

## Per-query log (UTC, auth_status, exact query, raw result, consequence)

| UTC | auth | Query / fetch | Raw result | Consequence |
|---|---|---|---|---|
| 2027-01-02T11:37:48Z | connected | `get_file_contents` evidence branch `/` | `index.json` present, 7,940,772 B | source (a) located |
| 2027-01-02T11:37:52Z | connected | `get_file_contents` evidence `index.json` | too large; download URL at commit `fb8a0fb8c820c9386eec1afae2f302a1e3988ba3`, blob `cb415d313f148db94f6c96204dea479bfabcdf64` | direct fetch of that exact URL |
| 2027-01-02T11:38Z | direct fetch | full-text find `MuseAir` in evidence `index.json` (23,820 lines) | no matches | no credited/rejected/invalid MuseAir entry in index |
| 2027-01-02T11:38Z | direct fetch | full-text find `ChibiHash` in evidence `index.json` | no matches | no credited/rejected/invalid ChibiHash entry in index |
| 2027-01-02T11:38:10Z | connected | `get_file_contents` research branch `research/submissions` | 1,000 entries returned, names `aarch64-elf-...` to `leanvm-prover-run-searchm-minimality-and-findnoncem.json`; name grep `museair`/`chibihash`/`chibi`/`muse` all empty | listing capped at 1,000 (a–leanvm range); contents not grepped; source (b) PARTIAL |
| 2027-01-02T11:38:16Z | local clone attempt | sparse clone research branch for content grep | `fatal: unable to access ... server certificate verification failed` | not bypassed; content grep still owed |
| 2027-01-02T11:38:20Z | connected | `list_commits` research branch, perPage 1 | head `23ebe0a1c11e521051b8e320218ab7b5c7a46aed` (2027-01-02T10:26:39Z) | research-branch state recorded |
| 2027-01-02T11:38:28Z | connected | `repo:MuncleUscles/verified-ethereum is:pr Kraken` (sanity) | PR items returned (e.g. open #6936, #6692), `incomplete_results:false` | search route live; zeroes below are not a broken route |
| 2027-01-02T11:38:29Z | connected | `repo:MuncleUscles/verified-ethereum is:pr in:title MuseAir` | `total_count:0`, items [] | no title hit |
| 2027-01-02T11:38:29Z | connected | `repo:MuncleUscles/verified-ethereum is:pr MuseAir` | `total_count:0`, items [] | no title+body hit |
| 2027-01-02T11:38:30Z | connected | `repo:MuncleUscles/verified-ethereum is:pr is:open museair` | `total_count:0`, items [] | open bucket empty in search |
| 2027-01-02T11:38:30Z | connected | `repo:MuncleUscles/verified-ethereum is:pr is:closed museair` | `total_count:0`, items [] | closed bucket empty in search |
| 2027-01-02T11:38:31Z | connected | `repo:MuncleUscles/verified-ethereum is:pr in:title ChibiHash` | `total_count:0`, items [] | no title hit |
| 2027-01-02T11:38:32Z | connected | `repo:MuncleUscles/verified-ethereum is:pr ChibiHash` | `total_count:0`, items [] | no title+body hit |
| 2027-01-02T11:38:32Z | connected | `repo:MuncleUscles/verified-ethereum is:pr is:open chibihash` | `total_count:0`, items [] | open bucket empty in search |
| 2027-01-02T11:38:33Z | connected | `repo:MuncleUscles/verified-ethereum is:pr is:closed chibihash` | `total_count:0`, items [] | closed bucket empty in search |

Code search was not used as evidence (Gate112: it indexes the default
branch only).

## Buckets (Rule 8 / Rule 11)

### MuseAir (`MuseAir`, `museair`)
- Credited records checked: evidence index at commit
  `fb8a0fb8c820c9386eec1afae2f302a1e3988ba3` full-text searched;
  **credited ids: none found**. This is an index statement only, not
  overall clearance, because source (b) is incomplete.
- Open: none found (title, title+body, is:open all 0).
- Closed-unmerged / rejected: none found (is:closed 0; no rejected entry
  in evidence index), so there is no on-object jury/tracker reason to
  quote. Absence here is bounded by the gaps below.
- `research/submissions/`: name listing capped at 1,000 entries ending in
  the leanvm range, so an `m`-range MuseAir slug was **not** covered even
  at name level; file contents were not grepped.

### ChibiHash (`ChibiHash`, `chibihash`)
- Credited records checked: same evidence index full-text searched;
  **credited ids: none found** (index statement only, not clearance).
- Open: none found (title, title+body, is:open all 0).
- Closed-unmerged / rejected: none found (is:closed 0; no rejected entry
  in evidence index), so no on-object reason exists to quote in completed
  sources.
- `research/submissions/`: the capped name listing covers the `c` range
  and contains no `chibi*` name, but file contents were not grepped, so a
  differently-slugged submission mentioning ChibiHash is not excluded.

## Gaps still owed before PASS / package / PR

1. Complete `research/submissions/` on the research branch: full name
   listing beyond the 1,000-entry connector cap plus content grep for
   `MuseAir`/`museair` and `ChibiHash`/`chibihash`, by direct fetch
   (not code search). Executor: Claude on return, or Muse 1 coordinating
   an environment where the branch can be fetched/cloned; hard 403 stop
   during execution.
2. Same-day re-census before package/PR for both routines, however clean
   a later run is.
3. ChibiHash registered/expected status remains UNKNOWN; do not claim
   registration from the confirmed SMHasher value.
4. MuseAir pin identity and draft relay (Muse 4 via Muse 1) remain owed
   from the earlier STOP blocker; this census does not unblock compile.

## Bottom line

Nothing on-object blocks MuseAir or ChibiHash in the evidence index or PR
search as of 2027-01-02T11:38Z, and no rejected-lane record was found to
quote. Both verdicts are nevertheless **HOLD/PARTIAL, not clearance**,
solely because `research/submissions/` could not be completed from this
environment. No STOP duplicate and no STOP rejected-lane trigger was
found in completed sources.
