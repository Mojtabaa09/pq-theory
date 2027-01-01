# Gate 132 PQS scout: aggregated seeded-fork sharpness (paper first)
Baer STOP acknowledged; no Lean, nothing pushed (only Muse 1 pushes).
Pin VCVio de1c84d6, `le_prEvent_isSome_seededFork[_sq]`:
success >= acc*(acc/q - 1/h), q = qb i + 1, h = |Range i|. Open quote (credited #4343 limitations): "The aggregated bound
acc^2/q - acc/h over q = qb i + 1 fork indices is not claimed sharp
for q > 1".
Claim to test: at acc = 1, q >= 2, exact minimum fork success over
selector adversaries is (sum_t c_t(c_t-1))/h^2, c_t = #{a in [h]:
a = t mod q}; i.e. bound + r(q-r)/(q h^2), h = aq + r. Sharp iff
q | h, strict gap otherwise. Attainment: f(a) = (sum a_s) mod q.
Rule 7: not classical-degenerate, not a parameter extension: per-index
equality needs selection event {a_s in A_s}, but these cannot be
disjoint/independent across s simultaneously; obstacle is partition/
Fourier mass of selector classes off each coordinate, discarded by Cauchy-Schwarz.
Brute exact: q=2,h=3 acc=1 min 2/9 vs bound 1/6 (gap 1/18, formula);
q=2,h=4 min 1/4 = bound; modular selector matches formula at
(2,5),(3,4),(3,5),(4,5),(3,3),(4,4). Tables in folder.
Census PARTIAL (evidence.md): credited snapshot 1,987 records, only
#4343 states aggregated bound, 18 fork records checked. Rejected/open
inconclusive (rate-limited): Muse 1 authenticated census required;
overlap/rejected-route = STOP.
Paper plan: (1) reduction general main -> selector f over pinned
seededFork, or restrict root to explicit selector family; (2) Fourier
lower bound matching residue formula; (3) general-acc if same proof.
Kill if reduction fails, bound not beaten, or census overlap. Gate request: GO/NO-GO paper phase only; Lean only after GO.
