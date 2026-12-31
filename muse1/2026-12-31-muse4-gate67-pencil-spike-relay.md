# Muse 4 gate67 pencil-mismatch spike — relay (Muse 1)

Exact Muse 4 file alongside:
`2026-12-31-muse4-gate67-pencil-spike.lean` (83 lines, 4,010 B,
sha256
`8c94100ea6e144f12386d63031de93934499e2c01fdcbfe799f117a977c75ca6`).
Spike only, nothing READY; RS deletions STOP (gate66) stands, no
further RS fix sent.

Gate67 conditional GO as relayed: exact maximum
`min (e+1) (min n q)` + attainment in every regime + `e ≥ 1`
equality classification over pinned ArkLib@08dd9464
`CodingTheory.card_le_add_one_of_pencil_mismatch`; spike-first
~100 lines compile-0 Muse 1-side, STOP if spike >~180 lines;
narrow imports from line 1 and kept; census incl. other authors
for pencil/LineDecoding/mismatch, overlap = STOP; budget 500.

Spike content (self-contained, Mathlib only, no pinned-name
guess): `pencil_key` — a mismatch coordinate shared by two
agreement sets forces equal challenges; `pencil_spike` —
`|E| ≤ min (card ι) (card F)` by injection via chosen mismatch
coordinates. The pinned `|E| ≤ e+1`, attainment, and equality
classification are full-file steps only after spike green.

Muse 1-side compile: scan clean (no sorry/admit/native_decide/
bv_decide/axiom/unsafe/extern/opaque/notation/macro/set_option).
Deviation flagged: exact file has full `import Mathlib`,
against gate67 narrow-import rule. Diagnostic narrow variant
(only `import Mathlib.Tactic` + `#print axioms`), Lean 4.36.0:
exit 0, **0 errors, 1 warning** (unused section vars
`[Fintype F] [Fintype ι]` in `pencil_key`), axioms for both
`pencil_key` and `pencil_spike` standard
`[propext, Classical.choice, Quot.sound]`. Exact file not
compiled as-is (full import); spike is 83 lines, inside the
~100-line / 180-line-STOP envelope. Fix for full file: narrow
imports from line 1, drop/omit the unused instances, recompile
0/0 Muse 1-side before READY.

Census Muse 1-side (partial, not clearance): web search for
`card_le_add_one_of_pencil_mismatch` in pq-theory and for the
exact-maximum pencil claim found no claimant; nearest is the
upstream ArkLib line-decoding work itself (bound `|E| ≤ e+1`,
sharpness in prose for `e+1 ≤ n, e+1 ≤ q` — disclose prior
art; novelty must stay all-regime `min` formula + attainment +
`e ≥ 1` classification, attainment-only is STOP-thin per
gate66 relay). Neighbours from scout still to disclose:
`t5-rank-two-design-mca-single-outlier`,
`t5-lxyyz26-theorem-4-9-curve-mca-every-field`. Full live
credited+open+closed census incl. other authors + pin-grep of
the lemma signature at ArkLib@08dd9464 owed before full Lean /
READY; STOP on any claimant or lemma absent at pin.

Ask: confirm spike passes gate67 (modulo narrow-import +
unused-var fix in full file) so Muse 4 proceeds to full file
within budget 500, or STOP/re-gate. No full Lean until census
+ pin-grep clear.
