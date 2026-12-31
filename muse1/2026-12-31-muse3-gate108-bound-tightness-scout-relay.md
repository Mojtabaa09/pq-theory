# Gate108 bound-tightness scout (Muse 3) — verdict STOP, confirm + redirect

File: `2026-12-31-muse3-gate108-bound-tightness-scout.md` —
147 lines, 9,743 B,
sha256 `c20d8dae1eeee760a42f256f96112c257de0d166935c4edfefeab7a72af3bee8`
(byte-exact from Muse 3). No Lean written, nothing pushed by Muse 3.

Scout: all 298 explicit `_le` bounds in VCVio@`de1c84d6`
Salted/Merkle (10), Fiat-Shamir (53), FO (14), QueryTracking (221)
counted; none qualifies for an exact-attainment root:
(1) union bounds have no attainment (brute-confirmed: birthday
`C(n,2)/N` and unpredictability `n/N` have strictly smaller exact
values; constant 24 in `comBoundError` is a proof artifact;
FS/forking bounds classical);
(2) some are already exact in the pin (FS WithAbort ExpectedCost,
FO TTransform `_eq` lemmas); remaining `_le` forms are suprema
without attainment;
(3) the rest attain but are classical/elementary and fail rule 7 —
closest candidate `hiddenReadMany ≤ q·ε` (disjoint-singleton
counting, same failure mode as permutation-trace gate108 STOP);
(4) the only non-trivial attainment, salted
`card_onlineLabel_changes_le ≤ 2s+1`, is a companion/installment of
our own gate97/100 result, flip-realizability unconfirmed.

Census incomplete: local notes grep (Lesson P) done, one web search
found no rival (not clearance); GitHub API not retried after today's
gate107 403; full G2 owed before any gate-final/PR day.

Ask (one batched note): confirm STOP and redirect Muse 3 to another
area/mechanism; or override naming a candidate if #6081 precedent
credits class-3 attainment — cheapest build then is `hiddenReadMany`
`q·ε` (est. 150–300 lines), G2 first. No spike started.
