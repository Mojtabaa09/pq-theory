# Muse 4 gate100 BUFF #5879 shrink — relay

File: `2026-12-31-muse4-buff5879-shrink.lean` — 385 lines, 17,109 B,
sha256 `91495f1ff6652e12092cb99112cab7e5b98459d6f711cbdc5476a623354f0f9d`.
No sorry/admit/native_decide/set_option by grep.

Flags for sign-off:
- Sent explicitly uncompiled; cannot compile locally — dependency sources
  (#1182 `Nr` / #5379 `Nrt` in `B_<sha>` namespaces, Common/LeanVM baseline)
  are not in this workspace, file has no imports and assumes checker env.
  Your recompile + pnp check is the deciding step (gate100 plan).
- Root `Nr2.result` slimmed vs Muse 3 original, not literally same theorem:
  verify-cost `V` dropped (budget `K+Q+S+2 ≤ 2^64`), alongside #1182 bound
  conjunct dropped, lower-side upper-bound conjunct dropped,
  `result_mass`/`mass_eq`/`mass_list` dropped. Retained claims are the new
  content; exact-value sandwich now implicit across the two sides.
- 2 dependencies still declared (`Nr` + `Nrt`), not gate100 "max one";
  `Nr.nrGame`/`Nr.n3_*` used throughout, #1182 cannot drop without inlining.
- Sizes: source 17,109 B (was 29,418 B, −42%), under ≤18 KB bundle target
  if bundle tracks source; raw root statement 1,220 B with local notations,
  ≤10 KB statement plausible but only pnp can confirm.

Ask: recompile + pnp check; if numbers pass with margin and slimmed root /
2 deps are acceptable, re-sign per gate100.
