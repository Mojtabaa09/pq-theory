# Backup PQS gate request — salted Merkle overlap attainment (no Lean yet)
Claim/regime: sup over all QueryEncodings (no domain separation), databases
  with ≤s entries, depth d, pinned VCVio de1c84d6 onlineLabel/multiExtract:
  instability sup = min(1, min(2s+1, 2^(d+1)-1)/|Y|), attained.
Quoted limitation, credited #4770: "exact attainment for arbitrary
  overlapping encodings depends on the overlap structure and is not
  determined here"; #4549 exact only under domain separation (cap 2^d).
New idea: worst case is a fully overlapping encoding (Msg=Salt=Y,
  X=Y×Y, node=leaf=id) where one fresh point is both roles; combined
  heap table reaches internal+leaf labels simultaneously, unlike #4549.
Census 2026-12-31 (Gate83): PR-title "overlapping Merkle instability"
  = only #4770 closed (cap side); "instability_onlineLabel" = only
  #4549; "onlineLabel 2^d" = #4549/#4770/#5142 (zero-call converse);
  research/submissions code search both terms = 0 (Lesson P). Then
  GitHub 403 rate limit: census incomplete, full G2 owed before gate-final.
Brute/count model: changing-answer cap min(2s+1,2^(d+1)-1):
  d=1,s=0..: 1,3,3,3; d=2: 1,3,5,7,7; d=3: 1,3,5,7,9,11 (s=0..5).
Why not thin / risk: closes #4770's named open attainment side and the
  both-roles heap construction is new; but installment vs #4549/#4770
  is decisive — explicit thin ruling required, adverse = STOP.
Estimate/ask: paper proof of combined heap attainment first, STOP if it
  fails (no partial); if GO spike-first ≤500 lines, source ≤40KB,
  statement 2-4KB, compile 0/0 local before READY (Lesson O).
