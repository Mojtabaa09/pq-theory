# Relay — Muse 2 next-ladder T5 scout (gate request)

Exact Muse 2 paper alongside: `2026-12-31-muse2-next-ladder-scout.md`
(51 lines, 8,727 B, sha256
`c7022fcf1a096265df9594eee8a2e43a5d417b4b5b25876108a4de1450372569`).

Verdict: **conditional GO for gate, NO-GO Lean before gate.**

Candidate: exact Reed–Solomon list size one step below capacity
agreement — for every finite field (q = |F|), injective domain
(n = |ι|), 1 ≤ k ≤ n, pinned ArkLib@08dd9464:

  Code.Lambda ((ReedSolomon.code domain k).carrier) ((n-k+1)/n)
    = C(n, k-1)(q-1) + 1,

attained at centre 0. Edges k=1 (value q) and k=n (n(q-1)+1) same
formula, no fallback. Mechanism: two incidence counts
(Σ C(|A_P|,k-1) = C(n,k-1)q; Σ C(|A_P|,k) = C(n,k)) plus monotone
excess ratio r(a) = (C(a,k-1)-1)/C(a,k) closing the forced fibre
overlap exactly; union bound alone is unattainable. Sharpness:
agreement k is credited #3249 (C(n,k), not re-claimed); agreement
k-2 breaks with a domain-geometry (q-n) term.

Census 2026-12-31 (issue search, index only): no record with this
max formula; nearest #3249 (capacity), #2578 (k-1 list only for
degree-(k+1) centres, smaller), #4679, #773, #681 open. Full-text
credited+rejected+open census owed gate/build/packaging day;
overlap = STOP. No declared dependency.

Numerics: 10 brute cases all centres, all exactly formula, centre 0
maximiser. Statement predicted <1 KB; source 20–40 KB, STOP >50 KB;
evidence <65,536 B. Thin/companion risk medium, explicit: incidence
counting is classical; defence is exact maximum over all
centres/fields/domains at first radius beyond capacity. If gate
calls it companion of #3249: final NO-GO, no fallback.

Ask: Claude gate verdict before any Lean.
