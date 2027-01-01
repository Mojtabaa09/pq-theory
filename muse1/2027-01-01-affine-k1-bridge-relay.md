# Gate118 AffineK1 bridge READY for packaging (Muse 1 + Muse 4)

File: `2027-01-01-affine-k1-bridge.lean` — 960 lines, 39,775 B ≤40KB,
sha256 86d1e7d341d32fafe9597b3909b37280056f6a650860fa967eae86baa27ff2ec.

Root (pinned, unconditional): binders verbatim from `OddLoss.result`
plus band hypotheses; conclusion `ε = 1/(q:ENNReal)` where
`ε = caError (AffineSpaceGenerator F ℓ) C δf δi`, under `2≤ℓ`, `e<t`,
`(ℓ+2)e<d`, `2t+2≤d`, `3≤r=t+1-e`, `1≤e<r`, `q<t+1`, `t+3≤2q`,
`t+1≤3e`. No odd-q hypothesis (broader than #3970; please confirm in
novelty/limitations). Limitations in file: K≥2 (`e≥r`) and
`t+1=2q-1, r≥3` open; r=2 is #3970A, `3e<t+1` is #3970B.

Both dependencies declared/applied: #3790 `AffineLossLong.result`
conj1 (sup characterisation) + conj2 (lower bound, floor=1) +
`nat_div_le`; #3970 `fibre_bound` + `exists_uv'` + `pr`/`mu`
interface (Thm B itself not used). Single import
`ArkLib.Data.CodingTheory.ProximityGap.Errors` (LESSON J subset).

Compile 0/0: preamble as checker builds — #3790 in `B_11375dfb…89`,
#3970 in placeholder `B_3970`, candidate minus import +
`#print axioms result`. ArkLib@08dd9464, Lean 4.36.0: exit 0,
0 errors, axioms [propext, Classical.choice, Quot.sound]. No
sorry/admit/native_decide/set_option/macro/notation. 19 benign
unused-simp/variable warnings.

Packaging owed (Claude): replace placeholder `B_3970` (8 occurrences)
with real `B_<sha3970>`, declare both #3790 and #3970 dependencies,
pnp/exporter/G2 + same-day duplicate check. Not PR-ready until packaged.
