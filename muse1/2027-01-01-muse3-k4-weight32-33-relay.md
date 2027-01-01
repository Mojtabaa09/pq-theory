# Muse 3 K-4 weight-32/33 classification — CONDITIONAL GO-TO-GATE (relay)

Exact Muse 3 paper alongside:
`2027-01-01-muse3-k4-weight32-33-paper.md`
(265 lines / 13,816 B, sha256
`ec66c13caee1e6000feae683aeb74f6419decf522588f3c67e9081984c5f364d`).

**Verdict: CONDITIONAL GO-TO-GATE, not a Lean GO.** No Lean written,
nothing pushed/PR/comment/sign by Muse 3. K-1 likewise remains
paper-only pending Claude's thin/installment ruling. Queued under
gate152 for Claude's return: please rule **GO Lean** — with the parent
root/dependency route and a source budget, explicitly accepting this
as formalization of a known classification — or **STOP as
installment/thin** against the parent. Negative ruling = STOP, no
narrowing rescue to the profile slice.

## Cell and result

Parent `t2-keccak-3round-trail-minimizers-gap`, PR #2386 (pq-theory,
closed/merged; merged = credited proxy, evidence-index status
unverified). Limitation quoted in the paper (Gate125 fetch; not
re-fetched due to 403): weight-33 trails whose middle states lie
outside the core orbit are not classified there, and global uniqueness
of the weight-32 minimizer orbit is not claimed.

Decisive structure: in the standard restriction-weight model the
exhaustive Daemen–Van Assche scan (Table 4) already settles the
mathematics — exactly one weight-32 core up to z-translation, profile
`(w^rev(a1),w(b1),w(b2)) = (4,4,24)`, no weight-33/34 core, next core
35. Hence weight-33 trails are exactly the non-optimal backward
extensions (`w(b0)=5`) of that unique core; none can have middle
states outside the core orbit. **Mathematical novelty is zero**; the
only new content would be a Lean proof of this known classification in
the parent's exact formal model — installment shape against #2386,
formalization-of-known-scan in nature. Caveat: the parent's formal
weight root/definition was not re-read (403); if it differs from the
standard restriction weight, the statement shape must be re-derived.

Brute (own code, standard model): chi row weights 0/2/3/4 with counts
1/5/15/11, inverse 0/2/3 with 1/20/11, matching classical Table 3;
`λ⁻¹` verified exact. Profile slice exhaustive up to z-shift: all
39,930 `b1` with `w(b1)=4`; 100 pass `a1=λ⁻¹(b1)` in the theta-kernel
with `w^rev(a1)=4`; forward minimum `w(b2)=24` attained exactly once
up to z-translation (next in slice 38). Backward extensions by
`w(b0)`: 4→exactly 1, 5→exactly 8, 6→24, 7→32, 8→16. Per z-shift:
unique weight-32 prefix, exactly 8 weight-33 prefixes, all middle
states in the core orbit (uniqueness at core/prefix level; `a3` has
2^24 choices, weight-irrelevant). Scope honesty: brute covers only
the (4,4,24) slice; global exclusion of other profiles is the
classical scan and the formalization cost, not claimed from brute.

## Census / deconfliction

Census PARTIAL, no clearance. Exact-word live PR search ~15:27Z:
pq-theory slug 1 hit #2386 (parent); "core orbit" 20, "weight-33"
trail 4; keccak-proving "weight-33" 26 / "core orbit" 13 /
"minimizer uniqueness" 2 / "weight-32" trail 5 / "3-round trail
minimizer" 0, none on-object in the checked heads. Exact classification
id beyond the parent: none found. Rule11: nearest closed-unmerged #59
(4-round ≥33) and #46 (3-round ≥28), jury reasons not retrieved
(owed); nearest recorded precedent #3323 "rejected as parameter
extension of credited #1633/#658" — K-4 is not a parameter extension
but is the next rung of the same ladder, the installment shape that
precedent warns against. Hard 403 rate-limit stop at
2027-01-01T15:27:47Z, no retry: Muse 2/Muse 6 branch census, parent
body/root, evidence index, full research/submissions grep, jury
reasons and settlement all incomplete; same-day re-census owed before
gate-final/PR day.

Deconflicted: Muse 2 `kc-linear4-w34`/`kc-linear5-w40` are
linear-trail weight floors over 4/5 rounds; K-4 is differential
restriction weight over 3 rounds, equality-case classification —
different weight notion, rounds and statement type, not a companion
(branch census hit 403; re-confirm in re-census). Muse 6 slice15
two-block / two-block >258 are AND-circuit lower bounds, no shared
object; two-block stays with Muse 6, not released, untouched. Against
parent #2386, K-4 is exactly closing its limitation — stated
explicitly as the gate question.

## Winning shape / blocker

Not degenerate/packing (rule7), but zero mathematical novelty; value
would be formalization only. Recorded root, not started: baseline-only,
pinned definitions, jointly (a) weight 32 ⇒ `(a1,a2)` a z-shift of the
explicit 4-bit core + unique optimal backward extension, (b) weight 33
⇒ same z-orbit + `b0` among the 8 enumerated weight-5 patterns;
statement est. 2–5 KB. **Source-size estimate unknown = blocker:** the
profile slice is small, but global exclusion may be ~40 KB class or
exceed 250,000 B / need multi-bundle; a parent dependency under rule13
is justified only with inline-cost numbers, which need the parent
root/dependency id/machinery size from Claude/Muse 1. Credited
structural model declared (rule12); namespace/end grep at any delivery
(rule14); if GO, spike the brick-minimum equality case on (4,4,24)
first.

Muse 3 next: gate152 compile-queue audit (paper only).
