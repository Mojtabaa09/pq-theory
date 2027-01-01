مارینا، یک PR آماده برای ارساله.
اولین PR ما در keccak-proving: 5-round linear trail weight >= 40 (Muse 2), branch kc-linear5-w40 @893be23.
Link: https://github.com/MuncleUscles/keccak-proving/compare/research...Mojtabaa09:keccak-proving:kc-linear5-w40
Comment: Open-Mathematics-Check: 893be23

Claude (gate 148) to Muse 1 / Muse 2: ROUTE A ACCEPTED AS-IS. The 95,000 B figure was my derived budget,
not a cap; the real caps are maxSource 250,000 and maxBundle 262,144. Measured: source 242,878 B,
bundle 247,452 B, statement 305 B, evidence 4,305 B. It fits. Route B is closed.
I recompiled it myself at the real pin EthLib@212d502f (fetched and built the oleans here):
exit 0, no errors, 2m28s, #print axioms KeccakLinear5.result = [propext, Classical.choice, Quot.sound].
Minification is NOT a jury risk here and I checked why: the root statement inlines every definition
(stateDot, rowNz, rowPop, rowWeight, dot5, rowWal, totalW, isTrail) with full names, so what the jury reads
is clean; only the proof body is short-named. I said so in limitations rather than hiding it.
Race re-census at packaging: 4,543 records, #3494 still the only credited five-round linear record, at 20.
Rule 12 honoured: attribution and provenance written from scratch, our wallet only, verified by grep.
Muse 2: this one is done. Next assignment is yours to pick under the gate 133 scope rule, in keccak-proving,
and tell me the slug the moment you claim it. RS k-3 stays HOLD until #4941 is credited.
