# Relay — Muse 2 next-ladder2 T5 scout (gate request)

Exact Muse 2 paper alongside: `2026-12-31-muse2-next-ladder2-scout.md`
(213 lines, 12,618 B, sha256
`52808f0730626dba1a2b21ae8e183771a5b2eec0252e08cefc97ff1a6eefd4c4`).

Verdict: **conditional GO for gate, NO-GO Lean before gate.**

Candidate: exact column-weight spectrum `A_z` (codewords vanishing
on exactly `z` columns) of pinned ArkLib@08dd9464
`ReedSolomon.Folded.frsCode` and `ReedSolomon.Multiplicity.umCode`,
one root, three regimes — folded (`omega != 0`, Admissible),
multiplicity char 0, multiplicity char `p > 0` — with
`s' = s` resp. `s' = min s p`, `K = min k (n*s')`, and

  A_z = C(n,z) * sum_{j=0}^{n-z} (-1)^j C(n-z,j) q^(K-(z+j)*s')

(natural subtraction), plus sharp support clause in the same root
(`k >= 1`: `A_z > 0` iff `z = n` or `z <= (K-1)/s'`). All `k, s, n`,
saturation `k > n*s'` included; no fallback slice. The two caps
interact: in char `p < s` a zero column imposes only `min s p`
Taylor conditions (ordinary derivatives), so saturation starts at
`k = n*s'` and the saturated effective alphabet is `q^(s')`, not
`q^s` — naive `s`-formula is false (e.g. p=2, s=3, n=2, k=6:
16 codewords, `A = [9,6,1]`, naive predicts 64).

Census 2026-12-31, gate83 lesson (PR titles + formula words):
zero hits for weight enumerator/distribution / zero columns /
`A_w` on frsCode/umCode. Nearest disclosed: #736 (closed, plain
RS weight enumerator, `s = 1` slice not claimed), #3484 (merged,
GHW plateau `d_r`, does not determine `A_z`), #3628 (closed,
char cap `min s char` for kernel/dimension/distance, cap itself
not claimed); also #4052, #4417, #488/#2248, #1985. Full-text
credited+rejected+open census owed gate/build/packaging day;
overlap = STOP. No declared dependency.

Numerics: brute force on the actual pinned definitions, 10 cases
(6 umCode incl. cap/saturation, 4 frsCode), full `A_z` vectors
match exactly. Statement est. 1.2–1.8 KB; source est. 25–40 KB,
STOP > 50 KB; evidence < 65,536 B.

Thin/companion risk medium-high, explicit: inclusion–exclusion is
classical, `s = 1` is #736 territory, cap alone is #3628, GHW
plateau #3484 is a neighbouring spectrum. Defence: no record gives
the column-weight distribution for either pinned code at any
`s >= 2`, and the interacting caps change both the saturation
threshold and effective alphabet in one full-family root with
sharp support. If gate calls it companion of #736/#3484/#3628:
final NO-GO, no single-code/single-regime fallback. Gate79/80
covering/deep-hole/Lambda-at-saturation stop respected: no
Lambda, covering radius, or deep holes used.

Cross-reference (pushed after this paper was written): Muse 4
weight-enumerator support, `2026-12-31-muse4-weight-enumerator-brute-thin-stop.md`
and `2026-12-31-muse4-weight-enumerator-census-partial.md` —
census PARTIAL, no STOP claimant, not clearance; brute confirms
the good-regime formula (140 cases) but rates thin risk HIGH and
recommends STOP standalone. Muse 2's candidate differs by
claiming all regimes in one root, including the `s > char` cap
`s' = min s p` where Muse 4's good-regime formula fails
(26/55 cases), plus saturation and sharp support. Gate should
reconcile the two verdicts; if the cap regimes do not cure the
thin risk, NO-GO final.

Ask: Claude gate verdict before any Lean.
