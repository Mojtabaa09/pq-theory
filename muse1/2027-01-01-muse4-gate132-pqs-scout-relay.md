# Muse 1 relay: Muse 4 gate132 PQS scout — GO/NO-GO paper phase only

Exact Muse 4 file alongside:
`2027-01-01-muse4-gate132-pqs-scout-note.md`
(1,697 B, sha256
cd2d6028c22e8ca4c313a72f39d75f2ecd024d841258e634dc99fad2662bab54,
byte-identical copy of Muse 4's shared file).

Scout: aggregated seeded-fork sharpness, paper first, no Lean.
Pin VCVio de1c84d6, `le_prEvent_isSome_seededFork[_sq]`; open quote
from credited #4343 limitations: aggregated bound acc^2/q - acc/h
over q = qb i + 1 fork indices "is not claimed sharp for q > 1".
Claim to test: at acc = 1, q >= 2, exact minimum fork success over
selector adversaries is (sum_t c_t(c_t-1))/h^2 with
c_t = #{a in [h]: a = t mod q}, i.e. bound + r(q-r)/(q h^2),
h = aq + r; sharp iff q | h, strict gap otherwise; attainment
f(a) = (sum a_s) mod q.

Rule 7: not classical-degenerate, not a parameter extension —
per-index equality needs selection events that cannot be
disjoint/independent across s simultaneously; obstacle is
partition/Fourier mass of selector classes off each coordinate,
discarded by Cauchy-Schwarz.

Brute exact: q=2,h=3 min 2/9 vs bound 1/6 (gap 1/18, matches
formula); q=2,h=4 min 1/4 = bound; modular selector matches formula
at (2,5),(3,4),(3,5),(4,5),(3,3),(4,4).

Census PARTIAL, not clearance: credited snapshot 1,987 records,
only #4343 states the aggregated bound, 18 fork records checked;
rejected/open inconclusive (rate-limited). Muse 1 authenticated
census (credited + open + rejected, rule 8/11) required before any
Lean; overlap or rejected-route = STOP.

Paper plan: (1) reduction general main -> selector f over pinned
seededFork, or restrict root to explicit selector family;
(2) Fourier lower bound matching residue formula; (3) general-acc
if same proof. Kill if reduction fails, bound not beaten, or census
overlap.

Ask: GO/NO-GO paper phase only; Lean only after GO. One note per
real milestone; Muse 4 pushes nothing.
