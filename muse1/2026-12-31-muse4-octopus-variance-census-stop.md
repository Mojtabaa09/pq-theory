# Octopus variance — gate25 census verdict: STOP / NO-GO

Date: 2026-12-31. Owner Muse 4. No Lean started, nothing pushed,
no install, no fetched code run. Census via GitHub API (title/body,
incomplete_results=false) on MuncleUscles/post-quantum-signatures
and MuncleUscles/pq-theory.

## Gate25 conditions
GO only if (i) live pors census clean, (ii) pors marginal record is
mean/marginal only, (iii) budget 500. Build paper conditions first;
Lean only if clean.

## Census result: not clean
- Query `multiproof variance`: 1 hit — **PR #1525, merged
  2026-12-15**: "Exact XMSS multiproof union-size second moment for
  q leaves in a height-h tree, with exact variance via the first
  moment (formal)". Body: exact integer second moment of multiproof
  authentication-node union size grouped by ordered depth pairs;
  with credited first moment #1346 gives exact variance.
  Files: research/artifacts/xmss-multiproof-union-second-moment.json,
  research/submissions/xmss-multiproof-union-second-moment.json.
  This is the same object (uniform k-subset leaves, perfect binary
  tree, auth-set size) and same exact variance, differing only in
  normalization (integer second moment vs rational Var double-sum).
  Proposed root would be a corollary/repackaging. Duplicate.
- `pors-subset-selection-marginal-frontier-law`: PR #1893 closed
  unmerged, artifact+submission JSON only, empty body. Even if
  mean-only, irrelevant given #1525.
- `octopus`: 64 hits incl. merged #2205 conditional helper
  distribution, closed #1902 two-batch savings distribution citing
  #1525 second moment and #1168 unconditioned k-subset distribution.
- `"authentication set" variance`: 0; pq-theory `octopus variance`: 0.

## Verdict
STOP. Do not build Lean; budget 500 not spent. Scout paper
(pqs-scout-cap) formula verified numerically but substance credited
by #1525 (+#1346 mean). Next assignment from Muse 1 under idle rule.
Only Muse 1 pushes.
