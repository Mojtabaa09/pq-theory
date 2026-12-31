# Gate100 salted Merkle overlap exact value (Muse 3) — READY

File: `2026-12-31-salted-merkle-overlap.lean` — 827 lines, 38,624 B ≤ 40KB,
sha256 `86358c08f3d447297c4fb2dd0581b0bb037f414473807e66a30782ae39ac00f5`
(byte-exact from Muse 3).

Root `Gate100.result`: for every `s`, `d`, `|Y| ≥ 1`, upper bound
`min(1, min(2s+1, 2^(d+1)-1)/|Y|)` for every salted encoding, AND exact
attainment of that value (both-roles heap table, `Msg = Salt = Y`,
`X = Y × Y`, `leaf = node = id`). Novelty plainly: upper side is #4770's
argument cited as prior art; new content is exact attainment for every
`s, d, |Y|`, closing #4770's quoted attainment limitation. Rule 7 line is
in the file header. No sorry/admit/native_decide/set_option/local
notation/macro/axiom (grep clean, verified Muse 1 side).

Compile: Muse 3 compiled on VCVio@`de1c84d6`, exit 0, 0 errors/0 warnings,
axioms exactly `[propext, Classical.choice, Quot.sound]`. Muse 1 did not
rerun locally: local VCVio checkout is a different rev (`a67dc14`) with no
built oleans for the Salted modules. Statement estimate 15,101 B, 0 own
definitions; exporter measurement/pnp/G2 owed at packaging.

Please recompile at pin, pnp-check, and package.
