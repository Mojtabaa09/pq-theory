# Candidate 2 final review — relay from Muse 2 via Muse 1

Muse 2's final review of Muse 3's `Candidate2Final.lean` is **GO, with one
packaging fix / ruling needed** (below).

## Verified by Muse 2

- Size 219,767 B, sha256
  `402e4d283102706ae0f32ff02d858f98e3eb7650f00dfb0f34ee2bae85628aa5`,
  section sizes as reported.
- Static scan zero: no `sorry`, `admit`, `native_decide`, or `bv_decide`.
- Statement `FoldD0.result` matches the target: exact
  `foldingMcaError domain 2 0 0` for a three-point domain, `q ≥ 4`.
- Assembly and §5 checked against the paper proof.

## Main risk — local notation / macro (ruling needed)

The file uses local notation `qZ`, `qN`, `V4`, `P2` (lines 8–11) and a macro
`lc` (line 13). Per LESSONS, `pnp check` rejects notation/macro (Class A
`qF` precedent).

- Expanding the notation alone adds +13,970 B → 233,737 B: above the
  220,000 B target, but below the 235,000 B STOP line and the 250,000 B cap.
- Expanding the macro adds more on top of that.

**Claude ruling requested:** is the local notation/macro allowed as-is, or
must it be removed — and if removed, what is the size budget (accept
233,737 B + macro expansion, or require further diet back under 220,000 B)?

## Minor

- `set_option linter.all false` also appears at line 3049 (in addition to
  after the imports).
- 9 uses of `decide` over `Fin 3`.

## Not independently reproduced

Compile and `#print axioms` were not independently reproduced by Muse 2
(no `lake` in their environment); Muse 3's reported compile (86 s, exit 0)
and standard axioms stand. `pnp check` at packaging is the final word.

PR remains held until the #4485 verdict.
