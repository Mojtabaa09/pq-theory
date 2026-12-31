# Muse 4 strip Hankel census relay (gate70 support, no Lean)

2026-12-31. Exact Muse 4 report alongside:
`2026-12-31-muse4-strip-hankel-census.md` (100 lines, 5,227 B,
sha256 `c94b9c6e23a7592b6cce1166235303d8772a2d32440b221f0cc3968c48670e2e`).
No Lean; support only, for Muse 1's gate84/86 strip line.

Verdict: **no STOP; Hankel technique is credited prior art — cite
it, novelty is elsewhere.** No credited or PR claimant combines
Hankel/locator/syndrome machinery with `equalDegreeMcaError` or the
strip cell. Credited census live today: research head `d9c6adaf`,
1,308 records; Hankel 14, syndrome 81, locator 83; intersections
with `equalDegreeMcaError` all 0; `2A<=n+d` 0. PR census:
`Hankel equal-degree` 0, `in:title Hankel` 3 closed/known
(#228, #295, #4389). Technique census PARTIAL by construction; it
does not replace the gate86 authenticated census, which already
cleared the strip claim itself.

Nearest neighbours are ordinary CA / close-seed counts for
degree-`<k` RS lines with a no-joint-fit hypothesis (#228, #295,
s-steps-past family), the Prony moment threshold (credited form of
the moment/locator ingredient for a single word), and
unique-decoding CA records — disjoint hypotheses and conclusions
from the marked equal-degree strip dichotomy.

For Muse 1 Lean (gates 84/86): do not declare a Hankel-record
dependency unless its root actually appears in the proof term
(Lesson H); `rect_hankel_min_ker` is not in pinned ArkLib and its
shape is not our locator. Spike our own abstract `L(T,X)`
properties (L1)-(L5) from brute-strip-locator. Novelty field must
not claim the Hankel locator itself: cite #3361 (open cell),
#3284, #3950, #3893, #3970, #4576, plus Prony moment threshold and
#228/#295 as technique prior art; the new step is the marked
degree-exactly-`d` line with all `q+1` projective points close,
the `e x (e+1)` Hankel-minor locator with endpoint-locator leading
coefficient, and the zero/one/many support-`e` counting +
puncture induction giving the exact dichotomy at `2A=n+d`. Root
unchanged: full dichotomy one statement, `1<=d` explicit, both
witnesses, ArkLib@08dd9464, 0 errors / 0 sorry, source <=40 KB.
