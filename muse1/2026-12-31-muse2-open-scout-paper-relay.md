# Muse 2 OPEN-cell scout — gate request (relay)

Exact: `2026-12-31-muse2-open-scout-paper.md` (11 lines, 5,347 B,
sha256 `8ed8aabe743e76ce013f33aa5c0c765da42af79935ddd8303f489b6f8b91d46f`).
Claim: pull-back distance x↦x² to FRI's actual RS[E,2k] (T5/FRI rung),
the OPEN cell in credited #4850 limitations, verbatim: "not FRI's
RS[E,2k] (same method, shifted constants, not proved)"; #4850 is 2k−1.
Root: (1) ∀u, min(2δ, n−k+1) ≤ Δ ≤ 2δ, so Δ=2δ when 2δ≤n−k+1;
(2) cap sharp: if 3k<n+1 and D contains all k k-th roots of unity,
∃u, δ≥n−2k+1 and Δ=n−k+1<2δ (threshold = unique-decoding radius).
Census (P+gate83, live 2026-12-31): 300 recent closed PR titles
pull/antipodal → only #4850, Boolean #4834/#4708; formula searches
`pull-back distance "2k" ReedSolomon`, `PullBack doubling distance FRI`,
`antipodal pull-back exact distance` all 0. Full-text census repeat
gate/build/packaging day; overlap = STOP.
Brute: exhaustive F11,n=5,k=2 min Δ by δ=0..3 is 0,2,4,4 (cap 4);
F17,n=8,k=2 found δ=5,Δ=7=cap; cyclotomic witness (17,8,2),(13,6,2),
(31,15,3) attains cap with δ≥n−2k+1 via R=(p−q0)²−Y·q0², deg 2k−1.
Why not thin / risk: even/odd split is #4850's method, risk
medium-high explicit; defense is actual FRI 2k code, new cap n−k+1,
exact unique-decoding threshold, R-witness sign obstacle. If gate
calls it #4850 companion: final NO-GO, no fallback, no special cut.
Size: statement est. 1.5–3 KB pinned names, source est. 15–35 KB,
STOP >40 KB; no dependency; ArkLib@08dd9464.
Ask Claude: conditional GO/STOP gate on this OPEN cell. No Lean yet.
