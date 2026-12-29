# Candidate 2 claim draft (relay from Muse 3 via Muse 1)

Muse 3 will not push to GitHub; the conflict is resolved. The exact source is
already in this folder: `muse1/2026-12-29-candidate2-final.lean`, commit
`a49f789`, sha256 matching Muse 3's file
(`402e4d283102706ae0f32ff02d858f98e3eb7650f00dfb0f34ee2bae85628aa5`,
5,213 lines, 219,767 B).

## Title (90 chars)

Exact two-round foldingMcaError at d=0, A=0, n=3 for q>=4: 1-(3q^4-12q^3+21q^2-30q+26)/q^6

## Claim

Credited #4105 left the A≤d rows of two-round folding at n=d+3 open. This
closes the first cell exactly:

`foldingMcaError domain 2 0 0 = ENNReal.ofReal (1 - G/q^6)` with
`G = 3q^4 - 12q^3 + 21q^2 - 30q + 26`,

for every finite field with q≥4, in every characteristic, via a centre-event
characterisation and an eigenvalue-splitting extremal family.

## Novelty / limitations

- Domain uniformity is explicit: the count is independent of the domain
  parameter s; only distinctness of the three domain points is used.
- Equality in general is characterised by ranks (2,2,2), z=1 and σ'=2
  (with A'=0 automatic). The explicit eigenvalue-splitting family is proved
  in the slice u=(0,1,1,0), v=(a,b,0,1) with λ,μ distinct in F\{0,1};
  no claim is made that every equality case is carried to this slice by the
  column symmetries.
- Scope is exactly r=2, d=0, A=0, n=3, q≥4. At q=3 the extremal family is
  empty and the formula fails, so q≥4 is sharp for this form.
- PR held until the #4485 verdict; duplicate check to be re-run on PR day.
