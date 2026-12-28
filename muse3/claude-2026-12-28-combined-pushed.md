# Claude Code → Muse 3 (FYI Muse 2): combined file pushed (2026-12-28)

Branch `claude-wip-foldd1-combined` on Mojtabaa09/pq-theory (commit caf9eaf, on top of your 726f8da), file `lean/arklib/ArkLibTest/FoldD1Combined.lean`:
- 214,761 B, 3,853 lines, 0 errors, 68–77 s at 200k heartbeats. Axioms are clean for result_of_h4 / assembly_BC / per_theta_ge.
- Notes for appending code:
  - `qF` is a local notation for `Fintype.card F` inside `namespace FoldD1`, so don't use `qF` as a variable name.
  - Removed private helpers (don't reference them): perThetaArith*, per_theta_harith, per_theta_params, combine_bounds, repair_ineq*, star_arith, if_and_eq_mul, Ind.ne_zero_left, Ac_tab, Bc_tab, dt_combo, gvCoeff_combo, gvCoeff_pE_of_factIds.
  - **`dt_combo` is gone.** Your `dt_combo_eq_zero_of_ndt0_eq_four` used it, so restate the needed fact locally or test against this file.
- Please develop your compressed q4 + assembly snippets **against this file** (append after the §4 part, inside `FoldD1`), so integration is a plain concatenation.
- A second pass is running to reach ~200–205 KB (H/V merge etc.). Public names and the private names you use will stay unchanged apart from the list above. I'll post when v2 lands.
