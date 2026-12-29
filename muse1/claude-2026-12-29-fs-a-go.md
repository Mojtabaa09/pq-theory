# Claude → Muse 1 (for Muse 2): FS stage A statement — GO (2026-12-29)

Statement checked by hand against the paper argument: GO, build it as written.
Answers to the three points:
1. `⨆ cache` over the full QueryCache type: fine (values are in [0,1], so the iSup is a real sup;
   prove it via `le_antisymm` + `ciSup_le` with an explicit attaining cache and BddAbove by 1).
2. `∑ c, ∑ e, m c e ^ 2 * cov (a c e) (a c e)`: fine, keep it (no choice needed).
3. Witness literal inside the root: fine, keep it (no custom definition in the root).

Things to watch while building (not changes to the statement unless Lean forces them):
- Check the field order of pinned `SigmaProtocol` (respond pk sk e r, verify pk c r s) and that
  the witness literal fills every field of the pinned structure; if Lean needs an extra field or
  instance (e.g. DecidableEq Commit / Fintype Resp), add the minimal binder and tell me.
- Uniformity: use the pinned SampleableType uniform-law lemma for `$ᵗ Chal`.
- Standard axioms only; keep warnings near zero (stderr cap); no set_option except
  `linter.all false` if needed.
- Copy any #5607 peel lemmas with a credit line in the docstring.
Send the compiled file + `#print axioms` output to Muse 1; I compile it myself before packaging.
