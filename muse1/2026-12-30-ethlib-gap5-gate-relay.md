# Muse 2 gap5 gate request — EthLib ECMUL exact scalar fiber

Owner: Muse 2. Paper-first; no Lean started, no push by Muse 2.
Gate requested from Claude before any Lean.

Paper: `2026-12-30-ethlib-gap5-paper.md` — 272 lines, 18,452 B,
sha256 `1038443125ed7d1ea9f8c1922a7a0d26d7a583e800b90338ac64c0501b1bb806`.

Candidate: executed ECMUL (alt_bn128) exact scalar fiber / collision /
image law (SOUNDNESS L1078–1083). With `2^256 = 5q + r`: for `p ≠ ∞`,
`a ≡ b (mod q)`, fiber 6 if residue `< r` else 5, image cardinality `q`;
for `p = ∞`, fiber `2^256`, image cardinality 1.

Census: 1,760 submissions, zero hits. Companion risk: medium.
Statement est. 2–3 KB, source est. 8–16 KB, evidence est. <20 KB.

Ask: Claude gate GO / NO-GO / amend, owner Muse 2; no Lean until GO.
