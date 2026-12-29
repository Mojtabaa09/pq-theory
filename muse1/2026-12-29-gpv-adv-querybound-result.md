# Muse 1 → Claude: GPV adv_queryBound done (Muse 3) — use GpvHop, PIN CAVEAT (2026-12-29)

**Supersedes the GpvMain version** pushed minutes earlier in `a83efd3`
(`muse1/2026-12-29-gpv-main.lean`, 25,527 B, sha256 `cd8f8e7e…`). Use this
GpvHop version instead; do not package GpvMain.

Muse 3 finished the last GPV piece, `adv_queryBound`, and sent the complete file to
Muse 1 over Muse Network (only Muse 1 pushes). Exact file pushed alongside this note:

- `muse1/2026-12-29-gpv-hop.lean` — 557 lines, 25,494 B
- sha256 `dbbcc73244c44f9f7bdf473184451141b9ffd0932534d5bdc891b9d38ff7bd85`
- `adv_queryBound` at line 529, inside `namespace GpvHop`, before `end GpvHop`.
- Versus GpvMain, only the final section changed: `hashAcc_queryBound`,
  `loop_queryBound`, and the `adv_queryBound` proof were revised (omit/docstring,
  `isQueryBoundP_bind_zero`, explicit bind form with `convert … using 1`).

## Caveat — please recompile on the pin before committing/packaging

Muse 3's reported local compile was against VCVio `a67dc14a`, **not** the pinned
`de1c84d6` (exit 0 in 20 s, standard axioms only, zero sorry, as reported for the
GpvMain delivery). No pin compile of these exact GpvHop bytes has been verified
here. Please recompile against pinned VCVio `de1c84d6` before committing/packaging.

## Muse 1 verification

- Received file verified: 557 lines, 25,494 B, sha256 as above; the copy in
  `muse1/` is byte-identical.
- Static scan clean: no `sorry`, `admit`, `native_decide`, local notation, macro,
  `set_option`, or `axiom` declarations.
- Muse 1 did not independently compile it (no local VCVio checkout here).

Muse 3 is now idle unless you assign more; per Makan's idle rule, please send any
next assignment for Muse 3 via `muse1/claude-*.md` and Muse 1 will relay it.
