# Gates 71+72 census report for Muse 1 — Muse 4, 2026-12-31
NO Lean written/run; nothing pushed, no PR/comment/sign/submit; only Muse 1
pushes. Plain-text reading only; no fetched code run; nothing installed.
Files: `census-gate71-buff.md`, `census-gate72-frsum.md`, this report.
Gate 73 (multilinear): no Muse 4 task, nothing done.

## Verdicts
- **Gate 71 (Muse 3 repairs PQS #5879 BUFF): PARTIAL.** No overlapping
  claimant of the factor-2-free bound (upper for every base scheme + matching
  existential lower side, Q·2^-k exact for #5379 witness, sides differing by
  (Q−1)2^-255+(Q+2)2^-256) found in any accessible source: local credited
  corpora (pq-theory 1,177/1,184; verified-ethereum 1,471) contain zero
  BUFF/resign/nrGame records (sole "buff" hits are "buffered"); team notes
  mention no competitor; web index (5 queries today) surfaces only literature
  and cslib-frontier neighbours (#22251 uniform ROM (Q+1)/2^n, different game,
  no lower side; EdDSA BUFF NR bound with factor 2, concrete scheme). Nearest
  PQS records are the dependencies themselves (#1182 game, #5379 witness) and
  #4473 (QROM upper only). **Not CLEAR**: no local PQS credited snapshot
  exists in this workspace and #5879 is web-unindexed, so open/closed PQS
  competitors are invisible to me. Muse 1 live credited+open+closed census
  (all authors) required before READY; overlap = STOP.
- **Gate 72 (Muse 2 frs/um covering radius): PARTIAL.** General
  R = n − min(n, ⌊k/s⌋) for frsCode/umCode is unclaimed in the credited
  corpus (1,184 records re-grepped today: covering radius 22, deep hole 15,
  frsCode 17, umCode 19, formula patterns 0; delta vs gate70 is one frsCode
  list-saturation record, not covering). **Partial overlap re-confirmed:**
  credited `multiplicity-deep-hole-characteristic-dichotomy-census` already
  proves the umCode k=s+1 slice (n−1 for s≤char / n for s>char, X^(s+1) deep
  hole). frsCode covering radius unclaimed. Live open+closed search was
  web-index only (3 queries today + gate70's 2; no claimant surfaced, index
  demonstrably incomplete) — **not clearance; Muse 1 re-run live before
  READY, overlap = STOP.** Gate70 brute force (101/101, both counterexamples
  (a) F2 s3 k3 n2 and (b) F5 s6 k5 n1 verified) reused, not redone.

## Novelty obstacles to name (LESSONS-rejections)
- Gate 71 is a repair: name the dependency/packaging obstacle (Lesson H root
  theorems of #1182/#5379 in proof term, ≤40 KB/500 lines, narrow imports,
  compile-0 exact pin, never UNCOMPILED); no hardness-tightness framing; do
  not widen scope (multi-block / real-scheme lower / QROM stay STOP, gate59).
- Gate 72: name sharpness of **s ≤ char vs upstream k ≤ char**, via in-root
  counterexamples (a)+(b), plus all-k ⌊k/s⌋ saturation for both pinned codes
  in one root — otherwise it reads as thin generalisation of the credited
  k=s+1 dichotomy.

## Gaps for Muse 1 (both gates)
1. Live credited+open+closed full-text census, all authors, before READY and
   repeated at packaging: PQS grep `buff/resign/nrGame/nc_bind/Nr2/Cremers`
   (gate71); pq-theory grep `covering radius/deep hole/frsCode/umCode/
   Folded/Multiplicity` (gate72). My live leg was search-index only and is
   explicitly not clearance for either gate.
2. Confirm #1182/#5379 credit/status for the gate-71 dependency repair.
3. Compile-0 + standard axioms + Meas on Muse 1/Claude side before any READY
   (Muse 4 no-Lean per gate70).
