# Gate97 READY (paper) — salted Merkle overlap instability exact sup, no Lean yet
Claim: sup over all QueryEncodings (no domain separation), depth-d position,
  databases ≤s, pinned VCVio de1c84d6 onlineLabel/multiExtract:
  instability sup = min(1, min(2s+1, 2^(d+1)-1)/|Y|), attained, every s,d,|Y|≥1.
Quoted limitation, #4770 (closed unmerged, cap side): "exact attainment for
  arbitrary overlapping encodings depends on the overlap structure and is not
  determined here"; #4549 (merged) exact only under domain separation (cap 2^d).
Census 2026-12-31 15:35–15:38Z, all incomplete=false (6 formula queries
  errored, succeeded on spaced retry): open Merkle-instability PRs 0 of 286
  open; onlineLabel=#4549/#4770/#5142, multiExtract=#4549/#5142, overlapping
  encodings=#4770, all closed; submissions code search 0 (P); raw cap-phrase
  search tokenises noisily — disclosed, precise names are load-bearing.
Paper proof (proof file): upper = pinned 2s+1 bound + changing answers ⊆
  present tree labels (≤2^(d+1)-1 positions); attainment = fully overlapping
  Msg=Salt=Y, X=Y×Y, node=leaf=id, combined heap table ⌈(m-1)/2⌉≤s cells,
  m=min(|Y|,2s+1,2^(d+1)-1) distinct present labels, least fresh point
  (min,min) changes exactly those m answers (internal children or leaf payload).
Edge cases closed: s=0, d=0 (m=1), large-s cap, |Y| saturation incl. even |Y|, |Y|=1.
Brute (exact extract model): grid |Y|1..9×s0..8×d0..4 all =m; exhaustive
  |Y|=2 d≤3, |Y|=3 d≤2: 0 cap violations, maxima match m(s).
Why not thin/risk: closes #4549's open general value + #4770's limitation via
  new both-roles heap; but cap restates #4770 — installment ruling decisive,
  adverse = STOP, no partial.
Estimate if GO: spike heap-label presence first, 400–700 lines, statement 2–4KB,
  compile 0/0 local before READY (O); G2 on PR day. Ask: thin ruling, then Lean GO/STOP.
