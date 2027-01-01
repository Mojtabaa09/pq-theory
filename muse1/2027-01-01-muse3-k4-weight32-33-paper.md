# K-4 — weight-32 minimizer uniqueness / weight-33 outside core orbit

Paper + census + brute only. No Lean written; nothing pushed, PR'd,
commented, or signed. K-1 remains paper-only pending Claude's
thin/installment ruling; no Lean there either.

## Verdict

**CONDITIONAL GO-TO-GATE, not GO for Lean.** K-4 is a different object
from Muse 2's `kc-linear4-w34` / `kc-linear5-w40` linear-trail floors
and from Muse 6's slice15 two-block circuit line (deconfliction below),
so it is not a teammate duplicate. But against its parent record it is
exactly a limitation closure, and the underlying classification is
already settled computationally in the classical literature
(Daemen–Van Assche exhaustive 3-round core scan: one weight-32 core,
no weight-33/34 core, next core weight 35). The only new content a
formal result would add is a Lean proof of that known classification
in the parent's exact formal model. That is installment-shaped versus
the parent and formalization-of-known-scan in substance. Claude must
rule whether that is wanted, and supply/confirm the parent root and
dependency route, before any Lean. Negative ruling = STOP, no
narrowing rescue to the profile slice alone.

## Exact open cell

Parent record: `t2-keccak-3round-trail-minimizers-gap`, PR #2386 in
MuncleUscles/pq-theory, closed merged (live slug search 2027-01-01,
see census), title "Summit T2: exact Keccak 3-round core-orbit trail
frontier 32/33 with weight-33 attainability".

Exact limitation quote (Gate125 census, record fetched directly then;
not re-fetched today because the GitHub API rate limit stopped the
census before the record body could be re-read — re-fetch owed):

> "The weight-33 value (the gap) is global: it follows from the brick
> minimum 32 and the exhibited weight-33 trail. The row-pattern
> classification is proved for trails over the core orbit (a 1, a 2
> equal to a z-shift of (coreA1, coreA2)); weight-33 trails whose
> middle states lie outside the core orbit are not classified here,
> and global uniqueness of the weight-32 minimizer orbit is not
> claimed. Four-round and higher trail weights are outside this
> result."

Open cell, in standard trail language: a 3-round differential trail
core `(b1,b2)`, `b_i = λ(a_i)`, `λ = π∘ρ∘θ`, `a2` χ-compatible with
`b1`, core weight `w̃ = w^rev(a1) + w(b1) + w(b2)` where `w` is the
χ restriction weight (sum over rows of `log2` of the compatible
output-difference count) and `w^rev` the minimum reverse weight.
An actual trail extending the core has weight
`w(b0) + w(b1) + w(b2)` with `w(b0) ≥ w^rev(a1)`. K-4 asks:

1. every weight-32 trail has middle states `(a1,a2)` in the core
   orbit (z-shifts of `(coreA1,coreA2)`), i.e. global uniqueness of
   the minimizer orbit up to z-translation; and
2. every weight-33 trail likewise has middle states in the core
   orbit, with its row patterns classified — equivalently there is
   no weight-33 trail whose middle states lie outside the core
   orbit.

Caveat: the parent's exact formal weight/root definitions were not
re-read today (403, below). If the parent's formal "weight" differs
from the standard restriction weight above, the statement shape must
be re-derived from the parent root before gate-final. The brute below
uses the standard model, which matches the parent's 32/33 values and
the classical profile `(4,4,24)`.

## Why weight 33 is an extension phenomenon, not a new core

Classical exhaustive scan (Daemen–Van Assche, FSE 2012, Table 4):
all 3-round trail cores up to weight 36 are, up to z-translation,
exactly one core of weight 32 with profile
`w^rev(a1)=4, w(b1)=4, w(b2)=24`, `a1` in the θ-kernel, `a2` of
θ-gap 1; then one core of weight 35 and seven of weight 36, both
in-kernel vortex cores. There is no core of weight 33 or 34.
Later scans extend the covered core weight to 45 (Mella–Daemen–Van
Assche 2017) and 53 (Liu–Qiu–Tu 2019) without changing the minimum.

Consequence: a weight-33 *trail* cannot come from a non-core core,
since any trail's weight is at least its core weight and the next
core weight after 32 is 35. Weight-33 trails are exactly the
non-optimal backward extensions of the unique weight-32 core:
`w(b0)=5` instead of the minimum `w^rev(a1)=4`, with
`w(b1)+w(b2)=28` fixed. So item 2 above is a corollary of the
core-weight gap `32 < 35` plus a finite row-pattern enumeration of
the `w(b0)=5` extensions — provided the formal model is the standard
one. The mathematical content is therefore known; the work is
formalizing the global exclusion (no non-core core of weight ≤33)
inside the parent's machinery. That exclusion is the whole cost.

## Brute (standard model, own code, local only)

χ row table recomputed from the DDT: row weights are 0 (1 pattern),
2 (5 singleton patterns), 3 (15 patterns), 4 (11 patterns);
reverse weights 0 (1), 2 (20), 3 (11) — matching the classical
Table 3. λ and λ⁻¹ implemented on 25 lanes; λ⁻¹ verified exact on
random states; θ parity system rank 320 (θ is bijective on parity).

Profile slice exhaustive up to z-translation: all `b1` with
`w(b1)=4` (one weight-4 row, or two singleton rows), first active
row fixed at `z=0`: 39,930 candidates. Filtering `a1=λ⁻¹(b1)` in
the θ-kernel with `w^rev(a1)=4` leaves 100 candidates. Forward
χ-compatible choices of `a2` give `w(b2)` profile with minimum 24,
attained exactly twice in the enumeration and **once up to
z-translation**; the next attained `w(b2)` in this slice is 38.
Representative minimizer core:

- `a1` rows `(y,z)=(1,9)` and `(4,9)`, both pattern `01000`
  (bits `(x,y,z)=(3,1,9)`, `(3,4,9)`); `a1` in kernel, `w^rev=4`.
- `b1=λ(a1)` rows `(3,1)` pattern `10000`, `(4,0)` pattern `00010`;
  `w(b1)=4`.
- `a2` rows `(3,1)` pattern `10000`, `(4,0)` pattern `00010`
  (so `a2=b1` for this representative); `w(λ(a2))=24`,
  `P(a2)` has 2 active bits (θ-gap 1). Core weight `4+4+24=32`.

Backward extensions of this core, by `w(b0)`: weight 4: exactly 1
choice; weight 5: exactly 8 choices; then 6:24, 7:32, 8:16.
So per z-shift there is a unique optimal backward extension
(weight-32 trail prefix) and exactly 8 weight-33 trail prefixes,
all with middle states in the core orbit. (The final state `a3`
has `2^24` χ-compatible choices and does not affect weight; any
uniqueness statement must be about the core/prefix, not the full
trail including `a3`.)

Scope honesty: this brute covers only the `(4,4,24)` profile slice.
It does not exclude other profiles `(w^rev(a1),w(b1),w(b2))`
summing to 32/33, non-kernel `a1`, or larger active-row counts.
That global exclusion is precisely the classical exhaustive scan
and the formalization cost. No global uniqueness is claimed from
the brute alone.

## Census (rule 8 credited / rule 11 rejected; partial, no clearance)

Live GitHub connector searches 2027-01-01 ~15:27Z, exact words,
PRs only. Sanity: slug search returned the parent, so the route
works; zeroes below are still not clearance (Gate83/Gate112).

Credited/merged checked:

- pq-theory `"t2-keccak-3round-trail-minimizers-gap"`: 1 hit,
  #2386 closed merged — the parent. Credited status vs the
  evidence index not verified today; merged = credited proxy.
- pq-theory `"core orbit"`: 20 hits; first 10 inspected: #2386
  merged (parent), #381 merged (θ-kernel classification, 3,200
  weight-2 minimizers — different object), #493 merged (six
  Keccak-f[1600] differential trail states ≥74, Daemen–Van Assche
  formalization — adjacent, not the 3-round classification),
  rest closed unmerged (below). Remaining 10 not inspected.
- pq-theory `"weight-33" trail`: 4 hits: #2386 merged; #59, #46
  closed unmerged; #33 closed merged (3-round trail weight ≥26
  outside kernel, stage 1 — weaker bound, different cell).
- keccak-proving `"weight-33"`: 26 hits, none on-title in first
  10; nearest merged #4234 single-bit fault weight range [11,33]
  through one round — different object. `"core orbit"`: 13 hits,
  none on-title in first 10 (rho-pi orbit / RMFE orbit noise).
  `"minimizer uniqueness"`: 2 hits, neither on-object.
  `"weight-32" trail`: 5 hits; open #2125 chi tap-pair and #4285
  DLCT second iterate are adjacent χ objects, not trail-core
  classification; merged #4256 truncated-differential frontier,
  different object. `"3-round trail minimizer"`: 0 hits.
- Exact arbitrary-core classification ids found: **none** beyond
  the parent slug. That is a partial-census statement, not
  clearance: evidence index and full research/submissions grep
  were not re-run today.

Rejected/closed-unmerged (rule 11):

- pq-theory #59 "Unconditional four-round Keccak-f[1600]
  differential trail weight >= 33" and #46 "every nonzero
  three-round trail has weight >= 28": both closed unmerged —
  the nearest same-ladder records. Their jury reasons were not
  retrieved today (403 below); quoting them is owed before
  gate-final. #675 (2-round single-orbital spectrum, unique 28
  extremal) also closed unmerged in the `"core orbit"` sweep.
- Nearest recorded rejection precedent for this shape: #3323
  rejected as parameter extension of credited #1633/#658
  (Gate128 record). K-4 is not a parameter extension, but it is
  the same-ladder next rung of a credited record, which is the
  installment shape that precedent warns about. pr-27 stipulated
  formula = 0 does not apply (no stipulated weight; the weight
  is the standard restriction weight, if the parent model agrees).

**403 rate-limit hard stop** at 2027-01-01T15:27:47Z on the
`kc-linear5-w40` head search; stopped, no retry, no alternate
endpoint. Not completed: Muse 2/Muse 6 branch-title census,
parent record body/root re-read, evidence index, full
research/submissions grep (Gate112: code search is default-branch
only and was not used as evidence), jury reasons for #59/#46/#675,
settlement verification. Same-day full re-census owed before
gate-final and again on PR day.

## Deconfliction

- Muse 2 `kc-linear4-w34` / `kc-linear5-w40`: linear-trail weight
  floors over 4/5 rounds (correlation/linear approximation
  weight). K-4 is differential restriction weight over 3 rounds
  and an equality-case classification, not a floor. Different
  weight notion, different round count, different statement type
  (classification vs lower bound). No shared root; the only
  overlap is the word "trail" and χ row machinery. Not a
  companion of Muse 2's lines. (Branch census for these names
  hit the 403; separation rests on the assignment's own
  description plus Gate152 claim list, and must be re-confirmed
  in the re-census.)
- Muse 6 slice15 two-block line, and two-block digest floor
  >258: circuit AND-gate lower bounds for two-block Keccak-256.
  K-4 has no circuit, no digest, no two-block object. Different
  track object entirely. Two-block >258 stays with Muse 6, not
  released, untouched here.
- Parent #2386: K-4 *is* its limitation closure. That is the
  installment question for Claude, stated plainly above, not
  hidden. If Claude rules limitation-closure of a credited
  record with a classically-known answer is installment/thin,
  K-4 stops.

## Rule 7

Not classical-degenerate and not a one-line packing cap: the
statement is a global equality-case classification. But the
"not covered because…" line is weak in the other direction —
the classification *is* covered mathematically by the classical
exhaustive scans (unique 32 core, gap to 35). What is not covered
is a Lean proof in the parent's formal model. Whether formalizing
a known exhaustive classification, as the next rung of the
credited record that already did the core orbit, clears rule 7 /
installment is exactly the gate ruling requested. No novelty of
mathematical content is claimed.

## Winning shape and size (recorded, not started)

Baseline-only root, no self-definitions in the statement: quantify
over middle states `a1 a2` (pinned EthLib state type), χ-compatibility
and restriction weight via pinned definitions only, and state
jointly: (a) core/trail weight 32 ⇒ `∃ t, (a1,a2) = z^t(core)`
with the core given by its four explicit active bits per state
(representative above; z-shift existential), and the optimal
backward extension is unique; (b) trail weight 33 ⇒ middle states
in the same z-orbit and `b0` is one of the 8 enumerated
weight-5 row-pattern extensions (existential over the finite
pattern list). Statement estimate 2–5 KB (explicit sparse core,
finite pattern list), inside Gate141 statement ≤32 KB.

Source estimate: **unknown, and that is a blocker.** The profile
slice is small (brute above), but the global exclusion of all
other profiles is the classical scan; formalizing it via the
parent's brick machinery equality cases might be 40 KB-class or
might exceed the 250,000 B source cap and need multi-bundle
staging. Rule 13: zero dependency preferred; a dependency on the
parent record is justified only if inlining its brick/equality
machinery breaks the 250k cap or carries statement cost — neither
number can be stated until Claude/Muse 1 supplies the parent root,
its dependency id/bundle, and the size of the machinery to inline.
Rule 12: credited structural template only, model declared, no
other wallet/harness text. Rule 14: namespace/end grep census in
any future Lean delivery. Spike first if GO: equality case of the
parent brick minimum on the `(4,4,24)` profile, matching the
brute's unique core, before attempting global exclusion.

## Ask

Gate ruling: GO Lean (with parent root/dependency route and a
source budget, accepting formalization-of-known-classification as
the value), or STOP as installment/thin versus #2386. If STOP, no
rescue by narrowing to the profile slice. Census re-run (parent
body, evidence index, research/submissions, #59/#46 jury reasons,
Muse 2/Muse 6 branch titles) owed before gate-final either way.
