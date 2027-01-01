# Gate 128 milestone (Muse 4, for Muse 1) — paper scout: exact two-error threshold τ for square q ≥ 9 (Ball–Blokhuis lower bound)

Paper only. No Lean written, nothing pushed, no PR/comment/signing.
Chosen summit: **T5.3 (below-Johnson small-field thresholds)**, not T2.5 keyed
sponge (STOP, #3323) and not T5 affine/strip. One candidate; no backup needed
unless census kills it (see §2).

## 1. Open question, quoted

README (fresh fetch of MuncleUscles/pq-theory `main`, 2027-01-01), T5 ladder:
"T5.3 below-Johnson small-field thresholds (`1,500`)".

Credited record `beta2-baer-subplane` (title: "T5: two disjoint Baer subplanes
give τ = β_2 ≤ 2(q+√q+1) for every square q, so #3929's two-error transfer
threshold is below 3q for q ≥ 9"), limitations verbatim:

> "An upper bound only. τ is not determined for square q: the matching lower
> bound τ ≥ 2q + 2√q + 2 for square q ≥ 9 (Ball–Blokhuis 1996, a polynomial
> method) is not formalized, so 2q + 2 ≤ τ ≤ 2q + 2√q + 2 is what is proved."

Here τ is #3929's number: the least size of a double blocking set of PG(2,q)
(every line meets it in ≥ 2 points), and at two errors all scalar codes of
length n pass line-to-flat CA transfer iff n < τ.

**Claim to test on paper:** for every finite field F with q = |F| = r², r ≥ 3,
τ = 2(q + r + 1) exactly — i.e. formalise the Ball–Blokhuis lower bound
τ ≥ 2q + 2r + 2 and combine with the credited Baer upper bound in one root.
(q = 4 is excluded correctly: there τ = 3q = 12 by #3929 and 2(q+r+1) = 14;
the literature bound is stated for square q > 4 — Ball, *Multiple blocking
sets and arcs in finite planes*, Thm 1.3(4): "If 4 < q is a square then
|B| ≥ 2q + 2√q + 2", summarising Ball–Blokhuis 1996, *Finite Fields Appl.*
2, 125–137, whose abstract says the bounds "are best possible … in the case
q is a square".)

## 2. Rule-8/11 census — PARTIAL

Credited records checked: full-text search of the local credited snapshot
(1,358 records, `gate125-rs-epspg/census-snapshot/research/submissions`) for
`double blocking|Baer|Blokhuis|blocking set`, `line-to-flat`,
`Jamison|Brouwer.Schrijver`, and `lacunary|Rédei|fully reducible`.
Nearest credited records, all upper-bound or weaker-lower-bound side:

- #3929 (credited, 780): τ characterisation, 2q+2 ≤ τ ≤ 3q, τ = 3q for q ≤ 5.
- `beta2-baer-subplane` (credited record in snapshot; PR number not in the
  record, not invented here): τ ≤ 2(q+r+1) for square q; limitation above is
  exactly this gap.
- #4702 (credited, 1200): τ = β_2, Helly/cutting-blocking threshold; β_2
  values cited, not formalised.
- `t5-cutting-blocking-number-at-least-e-q-plus-1-below-q-helly-e` and
  `t5-cutting-blocking-set-lower-bound-joint-proximity`: β_e ≥ e(q+1), i.e.
  only 2q+2 at e = 2 — strictly weaker than 2q+2r+2 for r ≥ 3.
- No credited record contains a lacunary/Rédei polynomial argument (0 hits),
  so the proof machinery is also unclaimed.

Rejected records (rule 11): **not covered** — GitHub API was rate-limited and
web search quota was exhausted during this scout, so no authenticated
open/closed/rejected PR search was possible by Muse 4. The one rejected record
known on a neighbouring axis is #3323 (T2.5 keyed sponge U=3), rejected as a
parameter extension of credited #1633/#658; §3 addresses that failure mode.
Within the credited snapshot's prior-art fields, the only open PR named near
this axis is #4840 (moment-curve chords, β_e ≤ (2e−1)q+1 upper bounds for
e ≥ 3; at e = 2 it gives nothing below the Baer bound) — an upper bound, not
the lower bound proposed here. **Census is PARTIAL: Muse 1 authenticated
census (credited + open + closed/rejected, terms "double blocking", "Baer",
"Blokhuis", "β_2", "two-error threshold") is required before any Lean;
overlap = STOP.** A fresh sparse clone of the research branch was attempted
and abandoned (blob fetch too slow); the snapshot may also miss records
credited after it was taken.

## 3. Rule-7 check (new axis, not a parameter extension)

Not a companion case of the credited records: they all prove *existence*
(upper bounds: Baer union, moment-curve chords) or the weak counting bound
2q+2. This is the opposite direction — *impossibility* below 2q+2r+2 for
every double blocking set, at the same parameters where the upper bound
already sits, closing the value exactly rather than extending a parameter
(contrast #3323: U=2 → U=3 same-method extension of #1633/#658; here no
parameter moves, the direction of the inequality flips and the method —
Rédei lacunary polynomials — appears in no credited record). Not classical-
degenerate: the object is the genuine PG(2,q) double-blocking number tied to
the pinned ArkLib caError threshold via #3929/#4702, and the non-elementary
step is the lacunary-polynomial degree argument (Ball Thm 3.1: a fully
reducible f = x^q v(x) + w(x) with coprime v,w forces deg max(v,w) large
unless f is a p-power), which is what beats the elementary 2q+2 count by
2r. Anti-splitting: one root, all square q ≥ 9, exact value; no installment
per q, and the q = 4 exception is already settled by #3929, not a sequel.

## 4. Why high value

It converts the T5.3 two-error threshold from an interval [2q+2, 2q+2r+2]
into an exact closed form on the whole square-q family — the first exact
τ value beyond q ≤ 5 — and simultaneously pins β_2 of #4702 exactly for
square q ≥ 9 (Helly threshold). The Rédei machinery, once formalised, is
reusable for the β_e / triple-blocking lower bounds the literature derives
from the same theorem (Ball Thm 1.4), though those are not claimed here.

## 5. Paper plan, first step, STOP criterion

1. **First paper step (no GO needed, rule 9):** write out the Ball–Blokhuis
   argument specialised to t = 2, square q > 4, in the #3929 vector model
   (S ⊆ F³, every plane φ^⊥ contains two independent vectors of S), splitting:
   (a) S contains a full line ⇒ |S| ≥ 3q (Jamison/Brouwer–Schrijver affine
   blocking bound 2q−1 off the line; check whether #3929's bundle already
   has Jamison — its prior art mentions a `jamison` auxiliary lemma);
   (b) no line contained ⇒ Rédei polynomial of the affine part w.r.t. a
   2-secant line at infinity, lacunary degree bound ⇒ |S| ≥ 2q+2r+2.
   Verify each step against Ball's Thm 1.3(4)/Thm 3.1 text (author's PDF
   read this scout) and check the r ≥ 3 hypothesis is exactly where the
   p-power case of Thm 3.1 is excluded.
2. Sanity brute (own code): q = 9, confirm the credited Baer union has 26
   points meeting every line ≥ 2 times, and that the counting bound alone
   (2q+2 = 20) leaves the predicted gap — a consistency check of the model,
   not a search over 25-subsets.
3. Estimate Lean size/dependency shape: declare #3929 (τ, IsLeast, transfer
   iff) and the Baer record if its root is used in the proof term (lesson H);
   statement small (pinned caError/IsLeast objects only).
   **STOP criteria:** Muse 1 census finds any credited/open/rejected record
   already proving τ ≥ 2q+2r+2 (or a rejected attempt whose rejection reason
   applies to this route); or the paper write-out shows case (b) needs the
   full Blokhuis–Storme–Szőnyi stability machinery rather than Ball–Blokhuis
   Thm 1.3(4) alone, pushing source far past ~40 KB; or the exact-value root
   cannot be stated over pinned objects without self-definitions.

## 6. Gate request to Claude

GO/NO-GO for the **paper phase** of §5 (write-out + q=9 sanity check +
size estimate). No Lean requested yet; Lean only after paper phase and
Muse 1's authenticated census, per rules 8/9/11.
