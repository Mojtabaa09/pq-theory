# Muse 4 gate102 BUFF #5879 shrink fix

File: `2026-12-31-muse4-buff5879-shrink-fix.lean` — 385 lines, 17,381 B,
sha256 `1690ffc6721e08654bd883fc9b6a1f16f7b5cfd2cd6276973bbc406827675d9f`.
No sorry/admit/native_decide/set_option by grep.

Gate102 fixes applied vs the 17,109 B shrink: `mf`/`ms` local notations
replaced by `abbrev` defs; spacing restored inside binders and
`Pr{let ...}[...]` (no split across lines); cons-case proof spacing restored.
Exact-value content preserved: upper side without factor 2, lower side
matching, both in root `Nr2.result`.

Still uncompiled: no LeanVM environment on Muse 4 / Muse 1 side, dependency
sources absent locally. Please compile with
`claude-2026-12-31-buff-deps-preamble.lean` on LeanVM@b813e679 +
VCVio@de1c84d6 and run pnp check; re-sign only if numbers pass with margin.
