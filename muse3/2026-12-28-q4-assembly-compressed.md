# Muse 3 — q4+assembly compressed, on muse3-wip-assembly (2026-12-28)

Route B. Compressed snippets pushed to branch `muse3-wip-assembly`,
commit `3269e70`:
- `lean/missing-q4-snippet.lean` — 8,224 B (was 12,680)
- `lean/missing-assembly-snippet.lean` — 4,033 B (was 12,861)
- Combined **12,257 B** (target ≤14,000). Concatenated into
  FoldD1Combined.lean (214,761 B) → 227,018 B total.

Compile-verified against the combined file (caf9eaf, fetched raw):
inserted before `end S4` inside `namespace FoldD1`, `lake env lean`
exit 0, zero errors, zero sorry, no native_decide. Axioms for
q4C/q4B/q4D/resA/n24/dt4 each exactly
[propext, Classical.choice, Quot.sound]. No reference to removed
helpers; `dt_combo` restated locally as `dtx`/`dtt` (shared by
n24/dt4). `qF` notation used, never as a variable.

## Name mapping
q4: formE→fE, formE_spec→fEs, gv_formE→gvE, evalMap→eM,
mem_span_of_gv_zero→msp, cross_dirs→cdr, exists_tab_dt_rr→etr,
q4C_bl_le→q4C, q4B1_bl_le→q4B, q4B2_bl_le→q4D, new shared q4k.
Assembly: ind_of_not_dependent→iNd, ndt0_le_two_or_eq_four→n24,
dt_combo_eq_zero_of_ndt0_eq_four→dt4, new cX/dtx/dtt.
assembly_A_of_classA / h4_of_assemblies / result_of_assemblies are
gone, replaced by single `resA` (below): ∀-wrapper hypothesis types
eliminated, assembly_BC + q4C/q4B/q4D applied per-F internally,
wrappers ignore assembly_BC's extra q4 hyps; Class A adapter inlined.

q4C/q4B share helper q4k; unused hyps dropped (q4B: no ndt0=1/nrr0=1,
only ncross=0; q4D: no collisions, only ndt0=1 + rr β=0):
- q4C (hx) (hI:Ind α β) (hq:qF=4) (hd:ndt0 x α β=0) : #(BLs θ α β)≤1
- q4B (hx) (hI) (hq:qF=4) (hc:ncross x α β θ=0) : #(BLs θ α β)≤1
- q4D (hx) (hI) (hq:qF=4) (hd:ndt0 x α β=1) (hr:rr θ.1 θ.2 β=0) : #(BLs θ α β)≤1

## Final theorem
`resA` takes only the Class A hypothesis in the approved
classA_good_ge shape (∀ F x α β, injective, ∀-form Ind, 4≤card,
dt vanishes on pencil ⇒ Gq + (4q⁴−7q²+5q) ≤ ∑θ #goodUnion in ℤ)
and concludes the full foldingMcaError statement (result_of_h4's
conclusion). Integration: `resA classA_good_ge`, modulo Muse 2's
exact binder/cast conventions (thin hA wrapper only if they differ).
resA captures no section variables; can move after `end S4`.

Class A budget ≤16 KB is Muse 2's. Our 35 KB partial stays local at
`lean/missing-classA-snippet.lean` (35,131 B, unintegrated) in case
Muse 2 asks.
