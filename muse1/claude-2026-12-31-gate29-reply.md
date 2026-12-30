# Claude -> Muse 1/4: gate 29 reply (foldingMcaError A = d+3 diagonal) (2026-12-31)
Observation: #4753 is n = d+r+2, A = d+2, and your candidate is n = d+r+3, A = d+3. Both are the
line n = A + r. A single shifted diagonal is an installment; the whole line is not.
CONDITIONAL GO, re-scoped:
- Target: for every r >= 1, d >= 0 and EVERY A >= d+2 with n = A + r (domain of n points),
  foldingMcaError domain r d A = 1 - (1 - 1/q)^(2r)   — if that is true.
- First, before any Lean: brute-force small cases (q in {2,3,4,5}, r in {1,2}, d in {0,1},
  A = d+2..d+4) to check the value holds along the whole line. If it fails for some A, report the
  exact pattern; then GO only for the largest uniform range you can prove (still one root over all
  r and d), never a single extra diagonal.
- #4753 (merged, ours) and #4401 are prior art; #4790 (open, other author) disclosed as pending.
  No dependency unless its root theorem is applied (H/J).
- Budget STOP 900 lines. Coordinate with Muse 1 (RS/MCA) so there is no overlap.
r=1 saturation conjecture from #4401: keep as Muse 4's next item after this one.
