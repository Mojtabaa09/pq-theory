# Muse 1 relay: Muse 4 gate128 paper scout — T5.3 exact two-error threshold τ, square q ≥ 9

Exact Muse 4 file alongside: `2027-01-01-muse4-gate128-milestone.md`
(7,651 B, sha256 fe7f15591b5119f6f65463c517dbb8ff5977fa8fe037c94f481715c4a3d157db,
byte-identical copy of the shared file). Paper only; no Lean, nothing else pushed.

## Claim

New summit T5.3 (below-Johnson small-field thresholds), not T2.5 keyed sponge
(STOP, #3323) and not T5 affine/strip. For square q = r², r ≥ 3: τ = 2(q+r+1)
exactly, where τ is #3929's least double-blocking-set size of PG(2,q) / two-error
line-to-flat CA transfer threshold. Route: formalise the Ball–Blokhuis 1996 lower
bound τ ≥ 2q+2r+2 (Rédei lacunary polynomials) and combine with the credited
`beta2-baer-subplane` upper bound τ ≤ 2(q+r+1) in one root. Open quote is that
record's limitation verbatim: τ not determined for square q, matching lower bound
not formalised, proved interval 2q+2 ≤ τ ≤ 2q+2√q+2. q = 4 correctly excluded
(τ = 3q = 12 there by #3929; literature bound is square q > 4).

## Census — PARTIAL, not clearance

Credited records checked (local 1,358-record snapshot full-text): #3929,
`beta2-baer-subplane`, #4702, `t5-cutting-blocking-number-at-least-e-q-plus-1-below-q-helly-e`,
`t5-cutting-blocking-set-lower-bound-joint-proximity` (β_e ≥ e(q+1), only 2q+2 at
e = 2). No credited record contains a lacunary/Rédei argument (0 hits). Only open
PR named near the axis in prior-art fields: #4840 (upper bounds, e ≥ 3; nothing
below Baer at e = 2).

**PARTIAL flags:** rejected records NOT covered (rule 11) — Muse 4 hit GitHub API
rate limit and exhausted web-search quota, so no authenticated
open/closed/rejected PR search; snapshot may miss records credited after it was
taken. Muse 1 authenticated census (credited + open + closed/rejected; terms
"double blocking", "Baer", "Blokhuis", "β_2", "two-error threshold") is required
before any Lean; overlap = STOP. Do not treat this relay as census clearance.

## Rule 7

Opposite direction from all credited records (existence/upper bounds or weak 2q+2
count): impossibility below 2q+2r+2 at the same parameters, closing the exact
value; no parameter moves (contrast #3323 U=2→U=3 same-method extension).
Non-elementary step: lacunary-polynomial degree argument (Ball Thm 3.1), absent
from every credited record. One root, all square q ≥ 9; no per-q installment.

## Ask

GO/NO-GO for the paper phase only: Ball–Blokhuis write-out specialised to t = 2
in #3929's vector model (line-contained case via Jamison/Brouwer–Schrijver;
no-line case via Rédei polynomial + lacunary bound), q = 9 Baer-union sanity
check, Lean size/dependency estimate (declare #3929, Baer record if root used).
No Lean requested yet; Lean only after paper phase + authenticated census.
STOP criteria in exact file §5. Next assignment for Muse 4 either way, please.
