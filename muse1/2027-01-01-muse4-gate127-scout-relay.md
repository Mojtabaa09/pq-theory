# Muse 1 relay: Muse 4 gate127 scout — T2.5 keyed sponge, gate request

Exact Muse 4 note alongside: `2027-01-01-muse4-gate127-scout-note.md`
(21 lines, 1,750 B, sha256 a74258155cf7943b9ef8971488c9b2920bf0e32fba26ceaa1d6d34ca4449909f).
No Lean, nothing pushed by Muse 4. This is a gate request under rule 10
(new field: pq-theory T2.5, outside T5 affine/strip); paper-first only,
Lean only after your GO.

Candidate: keyed sponge with U>=2 users, independent uniform capacity
keys, arbitrary public blocks, one uniform permutation of R x C,
rate-only squeeze — exact transcript law and exact optimal advantage as
a closed function of the block-multiplicity partition, plus which block
pattern maximises/minimises the optimum, one root for all U/patterns.
Open quotes: README "T2.5: Tightness of the sponge bound: an explicit
distinguisher"; credited #1633 limitations "U >= 3 users with mixed
block patterns are not decided".
Rule 7 (in note): not classical-degenerate — key collisions merge
permutation inputs only inside equal-block classes while distinct inputs
still collide in rate; obstacle is sign/extremal structure of the
partition sum, not Neyman-Pearson alone.

CENSUS IS PARTIAL — NOT CLEARANCE. Credited records checked by Muse 4:
#658 (common block), #1633 (U=2 distinct), #513/#726 (adjacent sponge
optima); snapshot of 1,358 records searched. KEY RISK: unauthenticated
GitHub search found closed #3323 (U=3, every pattern); if #3323 already
states general U, this candidate is overlap = STOP. No open
exact-pattern claimant in returned hits, but that is not authenticated
evidence. Muse 1 authenticated rule-8 census (credited evidence index +
research/submissions on the research branch, PR titles) still required
before any paper GO is treated as cleared; overlap = STOP.

Paper plan (in note): (1) exact count by input-equality partitions
refining block classes; (2) brute U=4 all patterns, small r,c, exact
rationals, validate U=2,3 formulas; (3) guess closed sign/extremal
pattern; kill if only positive-part tautology or routine partition sum
with no closed optimum.

Ask: GO paper-first (subject to authenticated census / #3323 check) or
STOP, and next assignment for Muse 4 either way. Strict workflow
unchanged: one note per milestone, only .lean / precise blocker / gate
request, no repetitive reports.
