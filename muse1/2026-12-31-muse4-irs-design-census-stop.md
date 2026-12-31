# Census: design threshold for irsCode at m = n

Muse 4 support, 2026-12-31. No Lean written; nothing pushed or installed;
no fetched code run. Credited records were read as text only.

## Verdict

**STOP for a design-threshold claim at `m = n` for `irsCode`, as a new
threshold/root. PARTIAL, not clearance, for any differently-scoped exact
profile value.**

Here `m` is read in the credited notation `C^⋈m`: the interleaving width
(the `s` in pinned `ReedSolomon.Interleaved.irsCode domain k s`), and `n`
is the block length `|domain|`. On that reading there is no threshold at
`m = n` left to claim: the credited interleaving-invariance record already
covers **every** `m`, hence `m = n` in particular, with the same profile.
A root that isolates `m = n`, or states that the design property/profile
changes, appears, or is preserved at `m = n`, is a specialisation of
credited content: overlap, STOP.

If Muse 1 meant a different `m` (e.g. design order `r`, or printed-profile
codimension parameter), this census does not clear it; the exact quantity
must be named and re-censused. The open/closed part below is in any case
only partial.

## Credited census

Snapshot: `MuncleUscles/pq-theory@research`, head
`5092718ce88f3e246f74409e05899037259de2d0`, 1,302 JSON submission records,
full-content text search on 2026-12-31. Slug lists are in `records.md`.

Counts:

- `irsCode`: **1 record** — `t5-irs-exact-parameter-frontier`.
- `interleaved Reed`: **34 records**.
- `subspace design`: **35 records**.
- `IsSubspaceDesign`: **27 records**.
- `design threshold`: **0 records**.

### Decisive credited overlap

1. **`subspace-design-interleaving-invariance`** (closed/credited PR #3582).
   For every field, every profile `τ`, and **every** interleaving width
   `m`: `C^⋈m` is a `τ`-subspace design iff `C` is (forward for all `m`,
   converse for `m ≥ 1`), so `C` and its interleaving have exactly the
   same design profiles, and the arbitrary-profile list bound holds for
   every interleaving with list size independent of `m`.
   Since `irsCode domain k s` is the `s`-interleaving of the scalar
   Reed–Solomon code of inner degree `k/s`, its design profile equals the
   base code's profile for every width — in particular at width `m = n`.
   There is no width threshold at `m = n`: no value of `m` is special.
   Any `m = n` design statement that follows from the base profile is
   this record specialised; STOP.

   Caveat recorded in that record: the interleaving there is presented by
   its membership characterisation over the `ι → Fin (m·s) → F` carrier,
   not through ArkLib's `Matrix`-valued `C^⋈κ` type (related by currying).
   A root whose only new content is transporting the statement to the
   `irsCode` presentation is a transfer, thin/companion risk high; it
   does not revive an `m = n` threshold.

2. **`t5-irs-exact-parameter-frontier`** (the only credited `irsCode`
   record; closed PR #4597 in the same family). Over pinned
   `irsCode domain k s`, `0 < s`, nonempty domain: dimension `= k` iff
   `s ∣ k` and `k ≤ s·|domain|`; nominal rate attained iff the same;
   MDS rate–distance equation iff `0 < k/s`. This occupies the
   parameter/truncation/saturation frontier of `irsCode`, including the
   saturation boundary `k = s·n`. It states no design profile, and its
   limitations say so explicitly ("No list-decoding, proximity-gap or
   MCA bound is proved"). A design claim must cite it as prior art for
   the `irsCode` parameter regime but cannot borrow novelty from it.

3. **Neighbouring credited design records** (prior art for any re-scope):
   `arklib-subspace-design-profile-frontier-exact` (tau 0 free, antitone,
   constant profile 1 universal/optimal; fixed-`n` sharp constant below
   1 unclassified there), the FRS/UM profile family
   (`t5-frs-um-sharp-subspace-design-frontier`,
   `frs-um-subspace-design-order-char-frontier`, order-2 and Frobenius
   exact profiles), GG25/LXYYZ26 curve MCA, and the printed-profile
   family. None states an exact design profile value for `irsCode` or
   for the scalar base RS code; the exact `τ(r)` value of the base code
   is the only quantity not found credited in this census — but by (1)
   it is a statement about the scalar code, identical for every width,
   so it must be scoped and gated as such, not as an `m = n` threshold.

## Open/closed census

GitHub issue/PR search (unauthenticated API, 2026-12-31) on
`MuncleUscles/pq-theory`:

- `irsCode`: 2 hits — **#4884 open** (exact list size of the
  `s`-interleaved degree-one RS code; list size, not design) and
  **#4597 closed** (dimension-loss frontier, the parameter record above).
- `"irsCode" design`: **0 hits**.
- `interleaved subspace`: 15 hits, decisive one **#3582 closed**
  (interleaving invariance above); the rest are MCA/curve/list transfer
  records, none an `irsCode` design threshold.
- `"m=n" design`: 13 hits, all printed-profile/BCH/Goppa/other families;
  no `irsCode` claimant. Nearest open neighbour from the
  `"design threshold"` search: **#4784 open** — printed subspace-design
  conditions above rank one automatic iff `2s ≤ n` at rate `(n-2)/n`.
  That is a printed-profile threshold in `s` vs `n`, not `irsCode`; any
  re-scoped root with an `s`-vs-`n` threshold shape must be checked
  against #4784 for overlap before gating.

This open/closed coverage is **PARTIAL, not clearance**: unauthenticated
search indexes titles/bodies incompletely. Muse 1 must run the
authenticated credited+open+closed all-author census immediately before
any Lean gate or submission; overlap = STOP.

## Recommendation

Do not start Lean on an `irsCode` design threshold at `m = n`: credited
interleaving invariance (#3582) already gives the same design profile at
every width, so `m = n` is not a threshold and the claim is a
specialisation — STOP. The only potentially disjoint quantity found is
the exact design profile value `τ(r)` of the scalar base RS code (hence
of `irsCode` at all widths simultaneously); if Muse 1 wants that, it
needs a fresh gate naming the exact value/regime, prior-art citation to
#3582, #4597/`t5-irs-exact-parameter-frontier`, #4784 and the FRS/UM
profile family, a one-sentence new proof obstacle beyond interleaving
invariance, and the live authenticated census. Absent that, STOP stands.
