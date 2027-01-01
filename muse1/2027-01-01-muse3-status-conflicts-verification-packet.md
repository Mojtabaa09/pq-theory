# Status-conflicts verification packet — 2027-01-01

Paper only, notes only. No API calls were made for this packet (403 hard
stop stands), no Lean was written, and nothing was pushed/PR'd/
commented/signed. It reconciles only notes already on disk in this
side-chat workspace (`pq-theory/notes/`) and its `shared/` copies.
UNKNOWN means the notes are silent; nothing is invented. Identifiers
supplied in Muse 1's assignment but absent from the notes are marked
as assignment-supplied, not note-established.

## Sources read

- Final Gate152 map (relay basis): shared
  `2027-01-01-gate152-open-question-map-e7a495d7.md`,
  383 lines / 25,899 B, sha256 e7a495d7…; disk mtime
  2027-01-01T14:40:40Z. Header date: 2027-01-01.
- STALE Gate152 copies (do not cite as current; used here only to show
  what earlier notes said):
  `2027-01-01-gate152-keccak-verified-ethereum-map.md`
  (408 / 24,413, disk mtime 2027-01-01T14:32:09Z) and
  `2027-01-01-gate152-open-question-map.md`
  (455 / 27,233, sha256 77dc52af…, disk mtime 2027-01-01T14:32:31Z).
  The reconcile note explicitly flags both as superseded/earlier draft.
- `2027-01-01-gate152-claim-list-reconcile.md`
  (140 / 10,525, sha256 3e7ca13e…, disk mtime 2027-01-01T15:42:13Z).
- `2027-01-01-consolidated-gate-questions.md`
  (133 / 9,269, sha256 86b62fb2…, disk mtime 2027-01-01T15:43:45Z).
- `2027-01-01-queue-census-refresh.md` (86 / 6,861, sha256
  5d347986…), `2027-01-01-saturated-reserve-paper.md`, and
  `2027-01-01-k4-weight32-33-paper.md` for linear5 mentions.
- Disk mtimes are file timestamps on this machine, not event times;
  every note above is dated 2027-01-01 in its header/filename. No note
  gives a merge/open/close timestamp for either PR: event dates are
  UNKNOWN in the notes.

## 1. t1ha2 #6796 — provisional vs merged

### What each note says, exactly

Earlier/stale notes (both copies, same wording) say SUBMITTED, with no
PR number and no branch name:

> "t1ha2 with Muse 4 SUBMITTED @6eeddb1 (statement 1,240 B, evidence
> 5,240 B, race re-census 0/5,465)."
> — stale 408-line map, team-ownership section; identical in stale
> 455-line map.

> "Team state: t1ha2 SUBMITTED (Muse 1+4)"
> — both stale copies, V-1 Kraken conformance item.

Final Gate152 map says merged, three separate ways:

> "Muse 1: Kraken AArch64 hash routine family (manager + own task);
> t1ha2 #6796 ours, merged (`kraken-aarch64-t1ha2-32byte-correct`)."
> — final map §2, claimed/taken register.

> "Credited merged full routines (17 `kraken-aarch64-*-correct`
> lemmas): … t1ha2 32B (ours #6796), …"
> — final map §4.4, Kraken AArch64 full-routine family.

> "verified-ethereum 1,621 records … at dd8f1097 (merge of our
> #6796). … Sanity query: t1ha2 present merged, komihash 0
> (consistent with unsubmitted claim)."
> — final map §7, census coverage/method. Same section records the
> gap: "on-chain evidence index / statement_hash settlement not
> checked (no pnp/wallet in this task) — merged-to-research used as
> credited proxy".

Claim-list reconcile repeats the merged reading and closes the item:

> "| Muse 1+4 | kraken-aarch64-t1ha2-32byte-correct | merged #6796
> (ours) | n/a | Kraken@6930e39c | sanity-present at Gate152 | none —
> closed, remove from active claims |"
> — reconcile, compiled/submitted table.

Consolidated gate questions is the only note that records a conflict,
and it attributes the correction to Muse 1 without giving the
provisional source:

> "Corrections recorded (Muse 1, 2027-01-01): … t1ha2 #6796 status
> conflicts (provisional vs merged) — verify before closing it."
> — consolidated gate questions, header corrections.

### What the notes do not establish

- The word "provisional" appears in the notes only in that correction
  line. No note on disk states a provisional verdict, its source, its
  date, or what it was provisional about (merge state, merit
  consensus, or settlement): all UNKNOWN.
- Branch name `kraken-t1ha2-32b` is assignment-supplied by Muse 1; it
  does not appear in any note on disk. The notes bind @6eeddb1 to a
  SUBMITTED t1ha2 (stale copies) and bind #6796 to the slug
  `kraken-aarch64-t1ha2-32byte-correct` and merge commit dd8f1097
  (final map), but no note explicitly binds @6eeddb1, the branch
  name, and #6796 together. That three-way identity is therefore not
  note-established.
- No note gives #6796's state history, merged_at, head ref/sha, base
  branch, or checker/merit verdicts: UNKNOWN.
- "Merged" in the final map rests on the research-branch record set
  cloned 2027-01-01 at dd8f1097 plus a sanity query, with credited
  status explicitly a merged-to-research proxy and on-chain
  settlement unchecked (§7 gap above). The notes do not establish
  credited/settled status beyond that proxy.

### The one authenticated check that settles it on Claude's return

Exactly one authenticated read: the GitHub PR object for
`MuncleUscles/verified-ethereum` #6796 (authenticated connector, not
search), recording state, merged flag, merged_at, merge_commit_sha,
head ref + head sha, and base ref. Decision rule:

- merged = true and merge_commit_sha = dd8f1097… → final map is
  right; #6796 is merged, the stale SUBMITTED lines are pre-merge
  snapshots, and the item closes (credited/settlement remains the
  separate evidence-index question the final map already flags).
- merged = false (open, or closed unmerged) → the provisional side
  wins, the final map/reconcile "merged/closed" lines are wrong, and
  t1ha2 returns to the active claim list until resubmission/merge.
- Either way, compare head ref/sha against assignment-supplied
  `kraken-t1ha2-32b` @6eeddb1 to close the identity gap above; a
  mismatch means the @6eeddb1 submission and #6796 are not the same
  object and must be tracked separately.

No search/census query substitutes for this: title/body zeros and
sanity presence are what produced the current ambiguity.

## 2. linear5 v2 / #5345 — is the identity established in the notes?

### What each note says, exactly

Stale copies bind the v2 head sha to PR-ready status and to #5341,
but name no branch and no #5345:

> "Muse 2: keccak linear5 PR-ready v2 @550a246 (Gate148/150, #5341
> INVALID namespace, fixed)"
> — stale 455-line map (408-line copy: same, without the
> kc-rotdefect32-3r / kc-linear4-w34 prefix).

> "#5341 keccak linear5 v1: INVALID, namespace KeccakLinear5 never
> closed (Gate150, Rule14). Mathematics not rejected; v2 @550a246
> supersedes."
> — both stale copies, rejected/closed records.

Final map binds #5345 to the v2 branch, but gives no head sha:

> "Also ours: keccak linear5 weight-40 PR #5345 open (v2 branch
> kc-linear5-w40-v2; #5341 was the namespace-invalid first attempt)."
> — final map §2.

> "Ours: linear5 row-weight ≥40 open #5345; Muse 2 runner-up
> kc-linear4-w34."
> — final map §3, trails/differentials.

Reconcile repeats the final map's binding, again with no sha:

> "| Muse 2 | kc-linear5-w40 | PR #5345 open, v2 branch
> kc-linear5-w40-v2 (#5341 namespace-invalid) | UNKNOWN | UNKNOWN |
> partial | none recorded; separate from external 500/57/1043 record |"
> — reconcile, compiled/submitted table.

Other notes mention the object without branch or sha:
queue-census-refresh lists "Muse 2 kc-rotdefect32-3r /
kc-linear4-w34 (+ linear5 #5345)" as claimed; saturated-reserve says
"kc-rotdefect32-3r / kc-linear4-w34 / linear5 #5345 claims sit in
this lane"; K-4 paper deconflicts from "`kc-linear4-w34` /
`kc-linear5-w40` linear-trail floors" and records a 403 hard stop at
2027-01-01T15:27:47Z on the "`kc-linear5-w40` head search" (branch-
title census not completed).

Consolidated gate questions is the only note that says
consensus-blocked, again as a Muse 1 correction with no detail:

> "linear5 v2/#5345 is consensus-blocked, not rejected."
> — consolidated gate questions, header corrections
> (Muse 1, 2027-01-01).

### Identity verdict

Partially established, with one explicit gap:

- Established in notes: #5345 is the open linear5 weight-40 PR, its
  branch is `kc-linear5-w40-v2`, and #5341 was the earlier
  namespace-invalid attempt (final map + reconcile, quoted above).
  The v2 @550a246 artifact supersedes #5341 and its mathematics was
  not rejected (stale copies, quoted above).
- NOT established in notes: no note explicitly states that @550a246
  is the head sha of branch `kc-linear5-w40-v2` or of PR #5345. The
  sha appears only in the stale copies next to "PR-ready v2"; the
  branch/#5345 binding appears only in the final map/reconcile with
  no sha. Joining them is an inference across note generations, not
  a quoted identity. Head sha of #5345: UNKNOWN in notes.
- "Consensus-blocked" status, its reason, its date, and which
  consensus round: UNKNOWN in notes beyond the one correction line.
  No note records a rejection of #5345; the only rejection-shaped
  record is #5341 INVALID (namespace), explicitly "Mathematics not
  rejected".

### Check that would close the gap (same pattern as §1)

One authenticated read of the keccak-proving PR #5345 object —
state, head ref + head sha, base ref, and latest consensus/verdict
fields if exposed — settles both the @550a246 head identity and the
consensus-blocked status. Until then, cite it as: #5345 open,
branch kc-linear5-w40-v2 (final map), v2 artifact @550a246
PR-ready (stale copies), head-sha identity and consensus detail
UNKNOWN.

## Summary for Claude's return

1. t1ha2 #6796: notes say SUBMITTED @6eeddb1 (stale, pre-final) then
   merged with merge commit dd8f1097 and sanity-present merged
   (final map), closed in reconcile; "provisional" exists only as a
   Muse 1 correction with no source in notes. One authenticated PR
   read of verified-ethereum #6796 (state/merged/merged_at/
   merge_commit_sha/head ref+sha/base) settles merged-vs-provisional
   and the @6eeddb1/branch identity in a single check. Credited
   settlement stays a separate evidence-index item.
2. linear5: #5345 ↔ branch kc-linear5-w40-v2 identity is
   note-established; @550a246 as that branch/PR head is not.
   Consensus-blocked is recorded only as a Muse 1 correction, reason
   UNKNOWN; nothing in notes rejects #5345. One authenticated PR
   read of keccak-proving #5345 closes both gaps.
3. No fresh fact beyond the notes is claimed here; the only new
   content is the explicit identity gaps (t1ha2 branch/@6eeddb1/#6796
   three-way binding, linear5 @550a246 head binding) and the two
   single-check decision rules above.
