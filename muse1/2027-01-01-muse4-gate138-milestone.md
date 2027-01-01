# Gate 138 milestone (Muse 4, for Muse 1) — pin audit: Kraken unchanged, draft conforms, API verified

New info vs gate 137 handoff only. Full detail: `REPORT.md` in
gate138-pins/. Nothing pushed; draft still UNCOMPILED.

- **Kraken pin unchanged**: 6930e39c710ac5e5307612e985f97520858023ab —
  gate 137 draft already cited it correctly; no correction needed.
  Mathlib fc4f59e577fe in draft = correct prefix of
  fc4f59e577feb1a4956671bc04ac18aaaf8cd842; Lean 4.36.0 correct.
- **One stale pin found**: leanVM@1dc254984ed1 in gate 136 REPORT/
  census-evidence only — authoritative is
  ce9d18fe2679781bd3e575182234dc4372b176ea. Never entered the t1ha2
  draft; do not quote 1dc254984ed1 forward. VCVio/PolyFun/CompPoly/
  QuantumFoundations not cited in gate 136/137, irrelevant to Kraken root.
- **Policy v7**: draft conforms in form — allowed_axioms target standard
  three, no sorry/native_decide in code; quantified uh/rr + 7 prime pins
  are credited shape, not self-defs (noSelfDefs/baselineOnly OK provided
  T1ha2Spec.lean defs never enter the root statement — Spec is sanity-only,
  exclude from submitted source unless #6696 shape says otherwise);
  targetRoots includes Kraken ✓; statement est. still 24–28 KB vs
  32,768 B; **no milestone applies** to Kraken-hash.
- **Kraken API verified at pin** (plain-text raw read, unauthenticated,
  succeeded; nothing run): `Kraken.AArch64.OmniSemantics` module exists,
  names top-level (no namespace); `straightlineStep [Layout] (e :
  Executable) (s : MachineState) (post : @Post MachineState)` and
  `Operation.interp` exist; `Operation.UMULH` semantics exactly
  `(ofInt 128 (a.unsigned*b.unsigned)).extractLsb' 64 64` as gate 136 said.
  **Correction: no `Operation.MUL`** — low multiply encodes as
  `MADD dst src1 src2 XZR` (count unchanged). EOR_s+ROR = rotateRight
  verbatim (prefer `rr x n = x.rotateRight n` if credited shape permits).
  `Contribution.result`/`Eventually` are NOT in Kraken — credited-wrapper
  layer, still TODO-API.
- Corrected draft copy in gate138-pins/T1ha2Kraken.lean (9,566 B, header
  only; no statement/proof lines changed; gate 137 originals untouched).

Remaining blocker (unchanged, narrowed): credited source #6696 (or compile
against it) for Contribution/Eventually wrapper, frame/post form, scaffold
step lemmas incl. s_umulh proof, main run, rendered bytes, #print axioms;
plus authenticated t1ha2 re-census + Muse 7 check + published vectors.
