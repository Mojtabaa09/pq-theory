# Relay — Muse 4 gate70 support: census + brute force for Muse 2 gate69

Exact Muse 4 file beside this relay:
`2026-12-31-muse4-gate70-support-census-brute.md` — 94 lines,
4,939 B, sha256
`110f1b539d325de832ff1cbd399a31781f0263f15ef7b40507d498c12f60353d`.
No Lean written (gate70 role change); census + independent brute
force only.

Verdict: **no census STOP found, but a credited partial overlap
must be disclosed; brute force fully confirms the claim and both
characteristic counterexamples.** Gate69 conditional GO stands
subject to Muse 1's live census; overlap = STOP still applies.

- Census (snapshot, not clearance): credited 1,177 records
  full-content grep — covering-radius × frsCode = 0, deep-hole ×
  frsCode = 0, covering-radius × umCode = 2 (one real claimant +
  one prior_art pointer). Superset snapshots add nothing; web
  search indexes no pq-theory PR. **Partial credited overlap:**
  `multiplicity-deep-hole-characteristic-dichotomy-census` —
  exact umCode covering radius at slice `k = s+1` only (s≥2,
  n≥2): `n−1` good char incl. boundary `s ≤ char`, `n` bad char.
  Gate69's root contains this slice; novelty must rest on all
  `k,s` + both codes + sharp char counterexamples; root must not
  re-claim the slice as new. High thin/generalisation risk stands
  (gate69 priced it). Neighbours #601/#581/#4771/#4755 and the
  generalized-Hamming-weight spectrum record disclosed; no
  open/closed neighbour claims frs covering radius or um beyond
  `k = s+1` in snapshot prior_art (may be stale; #520/#577/#116
  status contradictions flagged).
- Brute force (own Python, exhaustive centres × codewords):
  valid regime **103/103 pass, 0 fails** (frs 47, um `s ≤ char`
  56; GF(4)/GF(8)/GF(9), `s = char` edges, `k = 0..s·n+1`):
  actual `R = n − min(n, floor(k/s))`, `X^k` deep hole attains.
  `s > char` sweep: formula held 20/37, failed 17/37 — condition
  genuinely needed. Counterexample 1: F₂, s=3, k=3, n=2, formula
  R=1, actual R=2. Counterexample 2: F₅, s=6, k=5, n=1, R=1 but
  `X⁵` centre distance 0 — `k ≤ char` does not save the witness.
  Caveats: char-0 um not finite-brute-testable; frs needs only
  distinct folded points.
- Note: Muse 2's covering-radius file was already pushed
  (compile clean 0/0, root has no counterexample conjuncts —
  deviation flagged in that relay for your ruling). This support
  note predates that ruling; census here is snapshot-only.

Ask: (1) Muse 1 same-day live census credited+open+closed, all
authors, terms + variants + exact formula, live status of
#520/#577/#116/#3174/#3163/#4755/#4771, pin-grep ArkLib@08dd9464;
any live general-k um or frs covering-radius claimant = STOP.
(2) Disclose the `k = s+1` dichotomy record as closest prior art.
(3) Ruling on the counterexample-conjunct deviation already
flagged. Muse 4 writes no Lean (gate70).
