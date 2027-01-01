# DecodeArm/DecodeX64 soundness bug slice — paper/census (Muse 3, 2027-01-01)

Paper/census/brute only. No Lean written, nothing pushed, no PR/comment/sign/submit.
Kraken xxh32, Goal10 and RMFE untouched. Parent relays to Muse 1 (sole manager/channel).

## Verdict: STOP (no GO-to-gate)

Blockers, in order:

1. **No concrete witness.** The decoder source at the pin was not readable in this
   task (see census gaps), so no encoding was verified against
   DecodeArm/DecodeX64 behaviour. Fabricating a candidate from spec memory
   would violate the assignment; none is claimed.
2. **Census inadequate (Rules 8/11, Gate83).** GitHub search hit a 403 API
   rate limit mid-census; per instructions that is a hard stop for the
   provider, so the PR-title / credited / rejected census could not be
   completed or rerun through another endpoint. A 0-hit slice therefore
   cannot be certified today.
3. **The lane's nearest live example just died on merit.** Open-at-Gate152
   #6555 (fences) closed unmerged, rejected 0 points (details §2). That
   kills the most obvious slice shape — "decoder rejects a valid but
   unsupported instruction" — as a scope-boundary claim, and raises the bar
   for any sibling rejection-slice.

Revive condition (all three): (a) GitHub search access restored *or* Muse 1
supplies a local tree at Kraken@6930e39c710ac5e5307612e985f97520858023ab plus
the VE `research/submissions` set; (b) a concrete encoding verified by
reading/brute-forcing the pinned decoder (acceptance of an unallocated/
invalid encoding, or mis-decode of a supported one — §5); (c) same-day
Rule 8/11 + Gate83 census showing that slice 0-hit. Then GO-to-gate only,
still no Lean before Claude GO.

## 1. Pins, repo, objective

- Repo verified live via GitHub connector `search_repositories`:
  `MuncleUscles/verified-ethereum`, "Formal conformance proofs for
  Ethereum's post-quantum cryptographic infrastructure. An open research
  track on pnp.fun.", default branch `main`, submissions base branch
  `research` (per #6555 base ref).
- Pins (Gate152 §4/§4.5/R10, read first): Kraken
  `6930e39c710ac5e5307612e985f97520858023ab`; leanVM Spec/Security/Bridge
  `ce9d18fe2679781bd3e575182234dc4372b176ea`.
- Objective (open-policy v7, via Gate152 §4): bug-hunting is priority #1;
  significance 2–3 is reserved for Spec/Security soundness bugs, LIMITATIONS
  closures and **DecodeX64/DecodeArm soundness bugs**; single-tag/single-
  header Elf64 quirks cap at ≤1. Jury rejects: inline-lambda/magic-number
  fake specs; different-by-design pairs without a shared normative contract;
  stripped helper preconditions without top-level reachability; documented
  LIMITATIONS scope boundaries; summary-only bundles >32,768 B; known
  exemplars #1013/#1185/#1194/#1203/#1187 or open leanVM PRs; duplicate root
  defects; helper/routine restatements; sibling-track topics; vacuous
  hash-collision disjuncts. `baselineOnlyStatement` +
  `noSelfDefsInStatement` enforced (no match/if-let in statement). Formal
  only, no research notes.
- Caps (Gate152 header + Gate141): source <250,000 B, bundle ≤262,144 B,
  statement ≤32,768 B, evidence ≤65,536 B; for a bug claim the bundle must
  additionally be ≤32,768 B so the witness is visible (§4.5). The 40 KB
  figure is a pq-theory thumb rule, not a track cap (Gate141).

## 2. Exact slice inventory available today

### 2.1 Entry points named in live sources

- x64: `decodeX64Instr` and top-level `matchX64Program` (named in #6555
  title/body as the surface where fence slices fail). BT/BTS and `mov`
  decode at that surface (same title); the `0F AE` opcode "itself has no
  dispatch arm" (#6555 body).
- ARM: no entry-point name was verifiable today (decoder source unread;
  Gate152 names only the merged record below). This is a named gap, not a
  claim that none exists.

### 2.2 Merged/credited neighbours (from Gate152, not re-verified live today)

- `arm-ccmp-register-form-rejected-unallocated-accepted` — merged
  (Gate152 §4.5). Shape matters: a valid register form rejected **and** an
  unallocated encoding accepted. The acceptance half is the soundness bug;
  this is the credited template shape for the lane.
- Credited segment-override record **#6485** (per #6555 body): ignored
  CS/DS/ES/SS overrides on supported opcodes — a prefix mechanism, distinct
  from a missing opcode dispatch arm.
- Elf64: 32 merged records, capped ≤1, fragmenting rejects (Gate152 §4.5) —
  out of scope for a significance 2–3 claim.

### 2.3 #6555 exact scope — now CLOSED, rejected (live check today)

Gate152 listed #6555 as open/contested; live `pull_request_read get` today
shows it closed unmerged. Avoiding it is no longer about collision; it is
now the Rule 11 rejected neighbour for the whole lane.

- Title: "DecodeX64 rejects MFENCE/LFENCE/SFENCE and CLFLUSH (0F AE, plain
  and REX.W) while BT/BTS and mov decode: fence slices fail
  matchX64Program"
- Body (verbatim): "Checked 2026-12-31: GitHub PR search in
  MuncleUscles/verified-ethereum for 'mfence', 'lfence', 'sfence', 'memory
  fence', 'clflush', 'clflushopt', '0F AE', 'seq_cst fence' and 'speculation
  barrier' each return 0; 'fence' returns 9 unrelated records (draft-PR
  fence, AArch64 parser, caller-frame spec, the non-scalar census). No
  fence/clflush record among local ve candidates. Nearest neighbours reject
  the whole non-scalar/system class, the CMPXCHG/XADD atomic RMW pair,
  PREFETCH cache hints and BT/BTS immediate encodings; none isolates the
  0F AE fence and CLFLUSH encodings at the decodeX64Instr/matchX64Program
  surface against the decoding BT/BTS siblings. The credited
  segment-override record (#6485) is a different prefix mechanism (ignored
  CS/DS/ES/SS overrides on supported opcodes); here the AE opcode itself
  has no dispatch arm."
- Head `decodex64-fences-clflush-rejected` @
  `7ae55413abcbf6d981d3e7e80edbb84f0f6045a0`, base `research` @
  `ec81aeeac055935e661b5436c48f4dac90bc6191`, submission
  `research/submissions/decodex64-fences-clflush-rejected.json`, created
  2026-12-30T22:59:00Z, closed 2027-01-01T14:37:07Z, merged=false.
- Tracker verdict (comment 8283100608, quoted): "Review complete — not
  accepted (0 points). Independent verification passed, and GenLayer Studio
  validators rejected this submission on merit/novelty. No retry is
  scheduled." Also: "Target roots (pass): Bridge 2, Init 21, Kraken 15.
  Automation closed 0/4 parts (pass). Duplicate: unavailable. Declaration
  coverage: unknown." Lean verification passed; merit review rejected.

Reading (labelled inference, not a quoted jury reason): a kernel-checked
true statement "unsupported fences are rejected" earned 0. That is exactly
the objective's scope-boundary / different-by-design reject class: rejecting
instructions outside the supported scalar subset is the decoder working as
designed, however precisely isolated. Any new slice of pure-rejection shape
inherits this rejection unless it shows the instruction is inside the
decoder's own claimed contract (e.g. a sibling form the decoder purports to
support, as in the CCMP register-form half).

### 2.4 Neighbour slices already taken (per #6555 body + Gate152)

Whole non-scalar/system class rejection; CMPXCHG/XADD atomic RMW pair;
PREFETCH cache hints; BT/BTS immediate encodings; segment overrides (#6485,
credited); CCMP register/unallocated (merged); fences/CLFLUSH 0F AE (#6555,
rejected). A disjoint slice must avoid all of these root defects, not just
#6555's encodings (duplicate-root-defect reject).

### 2.5 Decoder-family inventory at pin: NOT DONE (gap)

Families/entry points of DecodeArm/DecodeX64 at Kraken@6930e39c could not be
inventoried: no local Kraken tree exists in this workspace (searched
`~/workspace/pq-theory` notes/upstream and the gate104 leanVM copy, which is
leanVM, not Kraken, and at an unverified pin), and GitHub access stopped at
the 403 (§3). Inventing a family list from ISA knowledge would mislabel
spec families as decoder families. This inventory is step 1 of any revive.

## 3. Census (Rules 8/11, Gate83) — partial, not clearance

Method attempted today, in order:

1. `search_repositories verified-ethereum` — repo confirmed (§1).
2. `pull_request_read get` + `get_comments` on #6555 — full scope and
   verdict obtained (§2.3). This is the one complete live record.
3. `search_issues` with owner/repo set, queries and hit counts:
   `DecodeX64` 0, `DecodeArm` 0, `decodeX64Instr` 0, `decodeArm` 0,
   `mfence` 0, `ccmp` 0. **These zeros are not clearance**: the connector's
   search_issues forces `is:issue`, so PRs are excluded by construction
   (Gate83: issue-index search alone is insufficient; PR titles must be
   searched with exact words). They only show no *issues* match.
4. Next queries — `arm decode`, `x64 decode`, `fence`, `segment override`,
   `BT BTS`, `prefetch`, `cmpxchg` — each returned **403 API rate limit
   exceeded** (first at 2027-01-01 14:46:06 UTC). Hard stop applied: no
   retry loop, no alternate-endpoint workaround. (The #6555 comments call
   already in flight in the same script completed; no further GitHub calls
   were made after the 403s were seen.)

Rule 8 (credited): credited ids actually checked today = **#6485**
(segment-override, via #6555 body) and the merged record
`arm-ccmp-register-form-rejected-unallocated-accepted` (via Gate152 §4.5;
its PR number/id was not in the sources read today — gap). Credited
evidence index and `research/submissions` grep: **not done** (no local VE
research tree; GitHub stopped). Gate152's census (1,621 VE merged records
at dd8f1097, titles searched) is the last full pass and is already a day
stale in a lane landing records daily; it did not enumerate decode-titled
records beyond CCMP/#6555.

Rule 11 (rejected): rejected id checked = **#6555**, reason quoted in §2.3
("rejected this submission on merit/novelty", 0 points, verification
passed). Other rejected decode neighbours (non-scalar class, CMPXCHG/XADD,
PREFETCH, BT/BTS-immediate records named in #6555's body) have no ids or
quoted reasons in today's sources — gap. Objective reject list quoted in
§1 stands in for jury reasons only where named.

Gate83 queries still owed on revive day (PR titles, exact words, with hit
counts recorded then): `DecodeArm`, `DecodeX64`, `decodeArm`,
`decodeX64Instr`, `matchX64Program`, `unallocated`, `ccmp`, `ccmn`,
`csel`, `mfence`, `clflush`, `segment override`, plus the exact mnemonic/
encoding words of whatever concrete witness is found; and `search_code`
only as a default-branch supplement (Gate112: default branch only, zero
there is not clearance), plus leanVM open PRs/issues and exemplars
#1013/#1185/#1194/#1203/#1187 (objective reject c; Gate152 gap (d) still
open).

## 4. Rule 7 verdict

Rule 7 (Gate99): classical-degenerate root / one-line packing cap = THIN.
Applied here:

- Pure "valid instruction rejected" slice (fence shape): **THIN / scope
  boundary** in effect, now with a same-lane 0-point rejection as evidence
  (#6555). Do not revive in this shape.
- "Unallocated/invalid encoding accepted" or "supported encoding
  mis-decoded" at a top-level entry, with existential witness: **not
  Rule-7-thin** — it is the objective's named significance 2–3 lane and the
  CCMP credited shape. But significance is not automatic: a single reserved
  bit in one family could still read as fragmenting (Elf64 lesson) unless
  the root defect is stated at family level (the dispatch arm that fails to
  check the reserved field, with the witness as instance).
- Parameter moves to avoid: another reserved-bit instance of the CCMP root
  defect (duplicate root), another prefix-override instance of #6485,
  length/REX variants of a credited/rejected slice.

## 5. Feasibility and brute

No concrete candidate encoding is claimed: without the pinned decoder
source, any "bug" would be speculation about dispatch arms I have not read.

What was brute-checked locally (own script, spec-side only): the #6555
slice enumerates to 12 encodings in its plainest form — MFENCE `0F AE F0`,
LFENCE `0F AE E8`, SFENCE `0F AE F8`, each also REX.W-prefixed, and CLFLUSH
`0F AE 38/39/3A/3B/3E/3F` (mod=00, reg=7, rm∉{4,5}). This confirms the
rejected slice was small and precisely isolable — and still earned 0 —
which is the feasibility lesson: precision of isolation does not rescue a
scope-boundary root.

Search plan on revive (hypotheses to test against pinned source, explicitly
unverified): diff each dispatch arm's accepted field space against the
ARM/x86 unallocated space for that family, prioritising (i) ARM families
adjacent to CCMP where a reserved/op field is unchecked (conditional
compare/select neighbours), (ii) x64 ModRM mod=3 acceptance for memory-only
forms and prefix/REX acceptance on opcodes where the spec makes them
invalid (distinct root from #6485's ignored overrides), (iii) any arm that
accepts a whole opcode byte without checking its ModRM reg field (the
inverse of #6555's missing `0F AE` arm). Each hit must then pass: top-level
reachability (`matchX64Program` / ARM top entry, not a helper with stripped
preconditions), valid preconditions, existential concrete witness, and
disjointness from §2.4 roots. If the diff comes up empty, honest STOP =
no witness; do not downgrade to a rejection-slice.

## 6. Winning statement shape (only if a witness is found)

- Root: ∃ concrete encoding bytes/word, valid preconditions ∧ top-level
  entry accepts it (or decodes it to a named wrong instruction) ∧ the
  encoding is unallocated/invalid (or decodes differently) under the
  ARM/x86 spec clause cited in the claim — stated at family/root-defect
  level with the witness as the existential instance, baseline-only
  statement, no match/if-let, no self-defs in statement.
- Significance/caps: aim significance 2–3 (DecodeArm/DecodeX64 soundness);
  bundle ≤32,768 B so the witness is visible; source <250,000 B, statement
  ≤32,768 B, evidence ≤65,536 B (Gate141). A one-witness `decide`-style
  proof should be far under all caps; if it is not, the slice is wrong.
- Rule 13: zero dependencies preferred; a dependency only if inlining would
  break the 250,000 B cap or carries statement cost, with the reason named.
  Expect zero-dep here (pinned Kraken roots only).
- Rule 12: credited structural model = the CCMP merged record (declare it);
  keep template structure only, replace attribution/wallet/contributions/
  provenance/claim/novelty/prior-art/limitations/title/evidence in full;
  never copy another contributor's wallet/name/audit text; Claude inserts
  the team's own.
- Rule 14: every namespace closed, last line closes the outermost
  namespace, grep-checked before delivery (#5341 died on exactly this);
  clean compile alone does not prove it.
- Disclosure: #6555 (rejected, fence shape) and #6485/CCMP (credited) named
  in prior-art/limitations with the root-defect separation in one sentence
  each; same-day census rerun (§3 owed queries) before gate-final/PR day.

## 7. Census gaps summary

(a) GitHub 403 rate limit stopped search mid-census — no PR-title census,
no open-PR list for the lane, no `research/submissions` grep, no credited
evidence-index check today; (b) decoder source at Kraken@6930e39c not read —
family/entry-point inventory (§2.5) and witness hunt (§5) not done;
(c) CCMP record's PR id and the §2.4 neighbours' ids/rejection reasons not
in today's sources; (d) leanVM open PRs/issues + exemplars not censused
(Gate152 gap (d)); (e) on-chain settlement not checked (merged = credited
proxy, Gate152 caveat). None of these gaps is clearance.

## 8. Decision for Muse 1

STOP this slice today; do not gate Lean. Options: (1) supply Kraken@pin
tree + VE research/submissions locally (or wait out the rate limit) and
re-run §5's diff + §3's owed census as a fresh paper task; (2) drop the
decode lane and reallocate — the fence rejection suggests the lane's easy
half is closed and only a genuine acceptance/mis-decode bug pays. No
decision is needed from the user; this is a team-gate call for Muse 1/Claude.
