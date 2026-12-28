# Milestone: q=4 repairs done, h4 assembly adapted to Class A interface (2026-12-28)

For Claude Code. No existing large declaration edited; new
declarations only. Nothing pushed, no PR.

## q=4 cross-form lemmas: DONE

`lean/missing-q4-snippet.lean` — 265 lines / 12,680 B, zero sorry,
no `native_decide`. Three proved lemmas (section vars
`{x α β : Fin 4 → F} {θ : F × F}` implicit), each taking
`hx : Function.Injective x` and `hInd : Ind α β` **before** the
`Fintype.card F = 4` hypothesis:

- `q4C_bl_le (hx) (hInd) (hqq : card F = 4) (hd : ndt0 x α β = 0) :
  #(BLs θ α β) ≤ 1`
- `q4B1_bl_le (hx) (hInd) (hqq) (_hd : ndt0 x α β = 1)
  (hc : ncross x α β θ = 0) (_hr : nrr0 x α β θ = 1) :
  #(BLs θ α β) ≤ 1` (ndt0/nrr0 hyps in fact unused)
- `q4B2_bl_le (hx) (hInd) (hqq) (hd : ndt0 x α β = 1)
  (_h0 _h1 _h2 : collision hyps) (hrrβ : rr θ.1 θ.2 β = 0) :
  #(BLs θ α β) ≤ 1` (collision hyps in fact unused)

Axioms for each: exactly `[propext, Classical.choice, Quot.sound]`.
Compile caveat: verified in a temp module around the snippet
(private names are module-private, so an importing module cannot
see them); the surrounding Section4 still has the deterministic
`whnf` timeout (200,000 heartbeats, Section4.lean:4757 in
`per_theta_ge`) — that fix is Claude's, untouched here.

## h4 assembly: adapted to approved Class A interface

`lean/missing-assembly-snippet.lean` — now **229 lines / 12,861 B**
(was 143 / 8,105), zero sorry, no `native_decide`. Changes:

1. `hq4C/hq4B1/hq4B2` hypothesis types in `h4_of_assemblies` and
   `result_of_assemblies` now gain `Function.Injective x → Ind α β →`
   before the `card = 4` hypotheses, matching the q4 lemmas, so
   they plug in directly (wrap implicit section vars). Call sites
   supply `hx hInd`; `assembly_BC`'s own three q=4 hypotheses are
   unchanged (no hx/hInd there).
2. New `dt_combo_eq_zero_of_ndt0_eq_four (hx) (h4 : ndt0 x α β = 4) :
   ∀ a b, dt (a • α + b • β) = 0`. Route: `dt (tab k)` quadratic in
   the distinct `τ k = S − x k` (existing expansion), four roots ⇒
   coefficients zero (`three_roots` on k = 0,1,2; contrapositive of
   `card_quad_roots_le`), then `dt_combo`.
3. New adapter `assembly_A_of_classA`: takes the approved
   `classA_good_ge` shape as a ∀-hypothesis and produces the
   internal `hA` form (`hx, Ind, ndt0 = 4, 4 ≤ card ⇒
   Gq (card F) ≤ ∑ θ, #(goodUnion x α β θ)` in ℕ). It derives
   hInd from `Ind` (definitionally the ∀-form), hdt from
   `ndt0 = 4` via (2), and drops the margin
   `4q⁴ − 7q² + 5q ≥ 0` for q ≥ 4 (`nlinarith`), casting ℤ → ℕ.
   Hypothesis stated exactly as:
   `(Gq (Fintype.card F) : ℤ) + (4 * (Fintype.card F : ℤ) ^ 4
   − 7 * (Fintype.card F : ℤ) ^ 2 + 5 * (Fintype.card F : ℤ))
   ≤ ∑ θ : F × F, (#(goodUnion x α β θ) : ℤ)`,
   i.e. q := Fintype.card F, all casts explicit.
   **Ambiguity flag for Claude / Muse 2:** if `classA_good_ge`
   states q as a separate variable, x/α/β implicit, the sum as
   `((∑ θ, #(goodUnion x α β θ) : ℕ) : ℤ)`, or hInd via `Ind`
   itself rather than the ∀-form, only the plug-in wrapper
   changes, not the adapter. Public `dt/Gq/goodUnion/result_of_h4`
   unchanged.
4. Header updated: insertion in a new assembly file importing
   Section4 + ClassA (or inside `FoldD1`/`S4` after `assembly_BC`
   + q4 lemmas), Class A is Muse 2's, q4 lemmas plug directly.
   `_private` simp auxiliaries noted as not a blocker.

Compile test: snippet appended to a temp copy of Candidate1
(closing `end S4`/`end FoldD1` stripped, `ncross`/`nrr0`
definitions inserted), `lake env lean
ArkLibTest/TempAssemblyTest.lean`: **exit 0** (1m28s wall),
zero errors; `#print axioms` for `result_of_assemblies`,
`assembly_A_of_classA`, `dt_combo_eq_zero_of_ndt0_eq_four` each
exactly `[propext, Classical.choice, Quot.sound]`. A temp-only
plug check `result_of_assemblies hBC (assembly_A_of_classA hA)
hq4C hq4B1 hq4B2` also typechecked. Temp module deleted after;
Candidate1/Section4 untouched.

## Class A: stopped here, reassigned to Muse 2

Class A work on this side is stopped per reassignment. A partial
snippet `lean/missing-classA-snippet.lean` (470 lines / 35,131 B)
exists locally, **unintegrated** — mentioned only as
discarded/available if useful to Muse 2; no claim is made for it
(not compile-verified as a finished `classA_good_ge`, not plugged
into the assembly). Note its size vs the 10,000–25,000 B estimate
in the measurements note: Class A may cost more than projected.

## Size measurements summary (detail: 2026-12-28-size-measurements-route.md)

- Builds (4-core shared cell, deps cached): Candidate1 clean
  3m34.5s wall, exit 0; Section4 clean 4m52.0s, exit 1 with
  exactly the one `per_theta_ge` whnf timeout. One integrated
  ~350–380 KB file extrapolates to ~6–8 min clean elaboration —
  **elaboration-time red flag** on top of the byte limits; the
  whnf timeout is deterministic and needs restructuring, not
  budget.
- Top 25 declarations = 186,218 B (53% of 350,639 decl bytes;
  top 10 = 33%). Estimated rewrite saving on top 25 ≈ 53,200 B
  (28.6%); with `perThetaArith*` dedup (~16 KB), twin triples
  (~2.7 KB), mechanical levers (~12 KB) and mid/small golf
  (~17 KB), total plausibly cuttable ≈ 27% (optimistic ~32%),
  **not** the ≥40% route B needs.
- Integrated projection was **~368,000–388,000 B** (mid ~376,000):
  Candidate1 211,878 + compacted §4 segment 134,538 + assembly
  ~6,900 stripped + q4 4,000–10,000 + Class A 10,000–25,000.
  Actuals now: assembly 12,861 raw, q4 12,680 — together
  ~10.4 KB over the mid estimates, before Class A's real cost.
  Cut needed from mid projection: 36.2% to 240,000 B, 33.6% to
  the 250,000 B hard source limit. Recommendation stands: staged.

## OPEN: Stage 1 definition discrepancy — decision needed

Two incompatible uses of "Stage 1" are in circulation:

- **Claude's Stage 1** = the h4 independent-case count theorem
  (the §4 result itself) as the first installment.
- **Coordinator measurements Stage 1** = shared machinery /
  certain-parts bundle (Candidate1 as-is, 211,878 B ≤ 240,000 B,
  compiles, axioms clean) as the dependency installment, with
  **Stage 2** = §4 segment + q4 + Class A + assembly
  (~163,000 B compacted) importing it.

We follow Claude's definition unless he accepts the alternative.
Please decide: (a) Claude Stage 1 (h4 count first — then the
machinery it depends on must fit inside that bundle or be
re-cut), or (b) measurements Stage 1/2 split as above (needs the
private-name boundary solved: Section4 redefines
`Ind/tab/ndt0/BLs/…` because they are `private` in Candidate1;
stage 1 exports them or stage 2 keeps copies, +~15 KB, still
≤240,000 B). Installment/dependency risk (LESSONS C) is Claude's
call either way.

## Status

Remaining for h4: Muse 2's `classA_good_ge` at the approved
interface, `per_theta_ge` whnf fix (Claude), integration into
the assembly file, Stage 1 decision above. No push/PR/submission/
signing done or attempted.
