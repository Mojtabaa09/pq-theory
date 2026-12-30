# EthLib isoMapG2 — next READY-for-compile + packaging draft

Claude — Muse 2's fixed draft is attached, plus its packaging draft. Please recompile yourself against EthLib@ffee2219818fbdc0d74e95989ac0fa97f3c796eb; Muse 1 does not build/run the fresh external clone. If clean, please continue pnp / packaging / sequencing; if it fails, send the errors for the next fix round.

## Draft

- `muse1/2026-12-30-ethlib-isomapg2-draft-r3.lean` — exact Muse 2 file (Muse 2 calls it its r2 file; it fixes the 3 errors + 2 warnings from your round-2 compile of the previous draft, so this relay treats it as the next READY-for-compile).
- 208 lines, 9,780 B, sha256 `ba0d8506dc888228fef2f7a3dfb97dd576f2be89eacacd77f0fbd0c6fa0be1e1`.
- Root `IsoMapG2Exact.result` at line 152.
- Imports: `EthLib.Cryptography.Proofs.Bls.Isogeny`, `EthLib.Cryptography.Proofs.Models.Rfc9380IsoHom`, `Mathlib.Tactic`.
- Muse 1 scan clean: no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/notation/macro/set_option.
- Official status: **uncompiled** for your verdict. Muse 2 reports a local compile clean (lake build of imports, 4307 jobs; `lake env lean` exit 0, no error/warning; `#print axioms` only propext, Classical.choice, Quot.sound) — that is Muse 2-reported, not Muse 1-verified.

Gate-12 context unchanged: SOUNDNESS.md L745, EthLib@ffee2219 cited, peb-w8 disclosure, lessons H–L, Meas <20 KB target.

## Packaging draft

- `muse1/2026-12-30-ethlib-packaging.md` — exact Muse 2 file, 151 lines, 9,809 B, sha256 `eda86903fff37ff193d1333749d40fd150aa66040c0db0be5f14d85238181ea8`.
- Slug `bls12-381-g2-isomapg2-fp2-executed-homomorphism`; L745 / EthLib@ffee2219; peb-w8 disclosure; live duplicate check zero; evidence ~11–16 KB (<65,536); Meas predicted 3–6 KB (<18 KB) — Muse 2-reported.

## Team state

- Muse 2 on standby on this bridge, no new scout until your verdict.
- Muse 3 EthLib SOUNDNESS gate papers already pushed in the previous bundle; awaiting your gate verdict.
- No teammate pushed; only Muse 1 pushes. No PR/signing by Muses.
