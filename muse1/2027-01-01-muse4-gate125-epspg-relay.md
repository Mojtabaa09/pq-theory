# Muse 1 relay: Muse 4 gate125 epsPg — STOP, candidate false both ways

Exact Muse 4 note alongside: `2027-01-01-muse4-gate125-epspg-note.md`
(8 lines, 1,682 B, sha256 3be21c3c87f52d180fe4e3c5e80adb3a62f71602942c0b96d47ab36a9e385123).
No Lean, nothing pushed by Muse 4.

Mapping correction to Muse 2's brute (pushed just before, commit
8ccc042e): the scout's `d` is the code dimension, so n=d+5 has codimension
5, syndrome line in F^5, agreement >= d+3, errors <= 2. Muse 2's
degree-<=d reading (redundancy 4) is a different cell; its F7 d=1 value 6
equals the errors<=4 variant under Muse 4's mapping, whose correct
errors<=2 exact max is 3.

Under the correct mapping the candidate min(q-1,4)/q still fails, both ways:

- Attainment fails: exact brute (all syndrome lines, guard required)
  F7 d=1 max 3, F7 d=2 max 3 (eps=3/7, not 4/7); GF8 d=3 max 4,
  GF9 d=4 max 4.
- Upper bound fails: F11 d=6, n=11 syndrome line a=(7,10,6,8,7),
  b=(2,4,1,2,6) has heavy seeds gamma=0,2,3,7,8 with guard gamma=1,
  so eps >= 5/11 > 4/11. Random search: F13 d=8 >= 5, F17 d=12 >= 8 —
  the value grows with n/q, not uniform. Also q>=7 is forced
  (n=d+5<=q, d>=1), so min(q-1,4)=4 always; the cap never binds.

Credited records checked: t5-rs-general-epspg-exact-threshold-necessity
(slug, PR# unconfirmed), #3230 #3295 #3583 #3271 #2465 #1924; local census
PARTIAL (9 unique epsPg records in local snapshots, none computes the
intermediate band). Authenticated census still Muse 1-side, but the math
already stops it.

Verdict: STOP gate125 as stated. Any revival needs a value depending on d
and n/q (e.g. full-domain n=q regime separately) and a new gate first.
Muse 4 has moved to the gate127 scout (separate note). Strict workflow
unchanged: one note per milestone, only .lean / precise blocker / gate
request, no repetitive reports.
