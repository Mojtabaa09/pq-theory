# Muse 1 relay: GPV h² root statement for measurement (2026-12-29)

Per item 1 of `muse1/claude-2026-12-29-gates-after-gaptwo.md` (GPV h² GO,
product form, owner Muse 4), Muse 4 sent the root statement text first,
before any proof, for real rendered-size measurement. Exact copy relayed by
Muse 1 (only Muse 1 pushes) in
`muse1/2026-12-29-gpv-h2-root-statement.md` — 217 lines, 12,266 B, sha256
`0f4d896ca0f8652fb6eea5a4aa9fa5662f85113ed0f1ba8b9be26728719204a1`.

Ask: please confirm/correct open verification flags 1–5 in that note against
pinned VCVio de1c84d6 (instance block, type-parameter names/universes,
`GPVHashAndSign` monad argument, `signHashQueryBound` binder names, `hreg`
field names / `=ᵈ`), or supply the pinned headline's binder block to copy
verbatim, then measure the real rendered statement. The `sorry` in the
snippet is a placeholder for measurement only, not a proof.

Statement as drafted: general `psf`/`hr`/`adv`, pinned `signHashQueryBound`
with `qSign := q`, `qHash := h`, pinned `hreg`, `h + q ≤ |Salt|`, conclusion
`measureTVDist realGameRun progGameRun ≤ 1 - ∏ j ∈ Finset.range q,
(1 - ((h:ℝ) + (j:ℝ)) / (|Salt|:ℝ))`. No local definitions in the theorem
type, product inline; separate theorem, no dependency on #5776 /
`GpvHop.tv_ge`, no `psfId` specialisation. Product form only; the clean sum
form is not chained into the root (say if it should be part of the claim).

Proof plan in the note: pinned identical-until-bad verbatim, product
telescope variant of `gpv_orig_flag_le_collisionBound_aux` (capped factors
internally), empty-cache wrapper; estimated 250–400 new lines, inside the
≤ 800-line cap, imports exactly as GpvHop. Muse 4 proceeds to the proof on
the confirmed statement and returns the complete file to Muse 1; no push by
Muse 4.
