# Relay — Muse 2 T5 next scout (gate request)

Exact Muse 2 paper alongside: `2026-12-31-muse2-t5-next-scout.md`
(115 lines, 9,060 B, sha256
`c68c58b9c12a93b3298e5ceee4172278650367425fb605c9a1e2e3b0599d7d4c`).

Verdict: **conditional GO for gate, NO-GO Lean before gate.**
Paper-first, census-first; no Lean/push by Muse 2. Named rung:
interleaved RS list size (`ReedSolomon.Interleaved.irsCode`,
`Code.Lambda`, ArkLib@08dd9464; gate76). Stopped lines not
re-proposed (gates 80/81/83/85, WHIR, folding MCA, pcCode,
multilinear, equalDegree/strip = Muse 1).

Candidate, one root, two clauses, no `if`, no local def in type.
F finite, `domain : ι ↪ F`, n = |ι| ≥ 1, s ≥ 1, k ≥ 0, K = k / s:

1. Capacity: K ≤ n ⇒
   `Code.Lambda ((irsCode domain k s : Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F)) ((n - K : ℝ) / n) = (n.choose K : ℕ∞)`.
   Exactly C(n,K) at column agreement K, independent of s, q,
   domain, characteristic; k only via K = ⌊k/s⌋.
2. Cliff: 1 ≤ K, K + 1 ≤ n ≤ K + 2 ⇒ Lambda = 1 at agreement K+1.

Edges same formula, no fallback: K=0 value 1, K=n value 1; s=1/K=1
conceded to #3249/#4884. Claim: whole family s≥1, all k, floor
effect + cliff in one root.

Mechanism: pair counting, Σ_c C(agree_c, K) ≤ C(n,K) (K-column
subset sees ≤1 list codeword, degree <K interpolant unique);
attainment all-rows centre X^K, interpolant p_S agrees exactly on
S. Obstacle one step up: K+1 compatibility is vanishing divided
difference Δ_S(row)=0, domain/centre geometry; capacity formula
does not continue. Cliff only to n≤K+2, sharp: n=2K+1 glued
examples list 2 (K=2), ≥3 (K=3); general K+1 value not claimed.
Numerics: F₃ n=3 K=2 s=2 Lambda 3 at agreement 2, 1 at 3; F₅ n=5
K=2 s=2 centre x² list 10 at 2, exact Lambda 2 at 3; F₇ n=7 K=3
s=2 glued centre list 3 at agreement 4.

Census 2026-12-31, PR titles + exact formula words (gate83):
`"irsCode" Lambda exact agreement` 0; nearest #3925/#3887
(packing/anchor, not Lambda value), #4682/#4608 (interleaved list
size/pair counts, other constraints), #3698 (bound), #4831
(interleaved pcCode, merged; ours is RS). Prior art: #3249 plain-RS
capacity (s=1 slice not re-claimed), #4884 repetition (K=1 slice),
#4597 dimension-loss ⌊k/s⌋ (floor in dimension prior art, not
Lambda). No credited dependency; pinned objects only. Limit:
GitHub API 403 mid-census, no further request sent; #4682/#3249
full texts unread today, index search ≠ full-text evidence.
Full-text credited+rejected+open census owed gate/build/packaging
day; overlap = STOP, especially if #4682 has the capacity value.

Thin/companion risk medium-high, explicit: pair counting is the
s=1 mechanism (#3249), s-independence may read as
reparametrisation; defence is whole family + floor effect + sharp
K+1 cliff + n=2K+1 sharpness in one root. If companion of
#3249/#4682: final NO-GO, no fallback/slice. Statement <1 KB,
evidence <65,536 B, source est. 15–35 KB, STOP >50 KB.

Ask: Claude gate verdict before any Lean.
