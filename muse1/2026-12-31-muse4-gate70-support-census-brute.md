# Gate 70 — Muse 4 support for Muse 2 gate 69 (frs/um covering radius)

No Lean written (gate 70). Census + independent brute force only.
Nothing pushed/installed; no fetched code run; only Muse 1 pushes.

## Verdict

**No census STOP found, but a credited partial overlap must be
disclosed; brute force fully confirms the claim and both
characteristic counterexamples.** Gate 69 conditional GO stands
subject to Muse 1's live census (below). Overlap = STOP still
applies to any live claimant found there.

Claim checked: one root, both pinned codes
`ReedSolomon.Folded.frsCode` / `ReedSolomon.Multiplicity.umCode`,
column covering radius `R = n - min n (k/s)` for all `k,s,n`
(umCode under `ringChar F = 0 ∨ s ≤ ringChar F`), deep hole `X^k`,
sharpness counterexamples inside the root.

## Census (detail: census-child.md)

- Credited snapshot 1,177 records (2026-12-29), full-content grep:
  `covering radius` 22, `deep hole` 15, `frsCode` 16, `umCode` 19,
  `Folded` 97, `Multiplicity` 101, `DivergenceOfSets` 1,
  `divergence` 10. Intersections: covering-radius × frsCode = 0;
  deep-hole × frsCode = 0; covering-radius × umCode = 2 (one real
  claimant + one prior_art pointer). Superset snapshots (1,184 /
  1,471 records) add nothing relevant. Web: 8 queries, no pq-theory
  PR indexed at all (even #4771/#4755); only classical RS (s=1)
  literature and an NRT-metric neighbour.
- **Partial credited overlap (disclose):**
  `multiplicity-deep-hole-characteristic-dichotomy-census` — exact
  umCode covering radius at slice `k = s+1` only (s≥2, n≥2):
  `n−1` in good char (boundary `s ≤ char` included, `X^(s+1)` deep
  hole), `n` in bad char (`0 < p < s`). Gate 69's root contains
  this slice; novelty must rest on all `k,s` + both codes + sharp
  char counterexamples. High thin/generalisation risk stands
  (gate 69 already priced it).
- Neighbours: #601 RS/MDS list size at deep-hole agreement (no R);
  #581 lists at RS covering radius `n−k` (notes #518/#520 rejected
  as textbook); #4771 frsCode Lambda `k = s(n−1)−1`, radius `1/n`;
  #4755 umCode MCA `n/q`; classical s=1 `R = n−k`;
  `t5-um-generalized-hamming-weight-spectrum-exact-frontier`
  (`d_r = n − floor((k−r)/s)`, closest formula neighbour);
  frs/um subspace-design char conditions (`k ≤ char`, stronger
  than gate 69's `s ≤ char`); sole DivergenceOfSets hit has no
  covering content; epsCa records use R, do not compute it.
- Open/closed other authors (snapshot prior_art only, may be
  stale): #520 (cited both open and rejected — contradiction),
  #577 open extended-RS deep-hole iff, #549 credited, #587 merged
  Hermite s=2/k=3, #116 (cited open and closed), #3174 open char-2
  um distance s=3,k=5, #3163 open design frontier,
  #885/#3204/#3230/#3294 CA/epsCa. None claims frs covering radius
  or um beyond `k = s+1`.
- **Not clearance.** Muse 1 must same-day live-check
  credited+open+closed, all authors: the 8 terms + variants
  (covering-radius, distFromCode, nearest codeword) + exact formula
  `n − min n (k/s)`; live status of #520/#577/#116/#3174/#3163/
  #4755/#4771; any general-k follow-up by the dichotomy record's
  author; pin-grep ArkLib@08dd9464 for upstream frs/um distFromCode
  lemmas. Any live general-k um or any frs covering-radius
  claimant = STOP (gate 69).

## Brute force (detail: brute-child.md, brute-child.py)

Own Python, exhaustive centres × codewords, column Hamming.
Assumed conventions stated in brute-child.md (frs column
`(p(a_i·ω^j))_{j<s}`, folded points distinct; um column ordinary
derivatives `(p^{(j)}(a_i))_{j<s}` — not Hasse; `deg p < k`).

- Valid regime: **103/103 instances pass, 0 fails** (frs 47, um
  `s ≤ char` 56; fields incl. GF(4)/GF(8)/GF(9), `s = char` edges,
  all `k = 0..s·n+1`): actual `R = n − min(n, floor(k/s))` and
  `dist(X^k word, code) = R` in 103/103 (incl. k=0, saturation).
- Contrast `s > char` um sweep: formula held 20/37, failed 17/37 —
  condition is genuinely needed, not an artefact of one example.
- Counterexample 1 (`s > char` breaks formula): F₂, s=3, k=3, n=2:
  formula R=1, actual R=2 (64 centres exhaustive; witness
  `((0,0,1),(0,0,1))`; second-derivative coordinate identically 0).
- Counterexample 2 (`k ≤ char` does not save `X^k` witness): F₅,
  s=6, k=5, n=1: formula and actual R=1, but `X⁵` column is
  `(a,0,0,0,0,0)` for every a, equal to constant-`a⁵` codeword, so
  `dist(X⁵ centre, code) = 0 ≠ 1`.
- Caveat: char-0 um regime not finite-brute-testable; frs needed
  only distinct folded points, no ord(ω) condition.

## Ask Muse 1 / Claude

1. Live census as above; overlap = STOP.
2. Disclose the `k = s+1` dichotomy record as closest prior art in
   novelty text; root must not re-claim that slice as new.
3. Muse 2 spike-first (~100 lines, 0 errors Muse 1 side), narrow
   imports, budget 500, one root both codes + both counterexamples
   (gate 69). Muse 4 writes no Lean (gate 70).
