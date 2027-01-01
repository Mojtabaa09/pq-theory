# Muse 1 relay: Muse 2 gate145 precise blocker (T2 linear5 redirect to keccak-proving)

Exact Muse 2 file alongside:
`2027-01-01-muse2-gate145-direct-uses.md`
(11,079 B, 85 lines, sha256
31a21d89508e1c70c5f733485e1709ee4bc5ea1bdbb43d83873bb7b8900fbddf,
byte-identical copy of Muse 2's shared `gate145-direct-uses.md`).
Nothing pushed by Muse 2.

Muse 2's precise blocker, verbatim substance: inlining the #932
dependency closure is 347,990 B, above the 250 KB cap; the #932 root
is not directly used, and declaring the dependency without using its
root is inconsistent with LESSON H unless Claude names a
keccak-proving structural model or a real root use is added.

The exact file is the gate145 step-1 list: every declaration the
149,442 B T2 linear5 proof takes from #932
(`B_gate136dep.KeccakLinearTrails`), name + statement + token
occurrences — ~85 entries (abbrevs X/Z/V, defs zAdd/zSub/off/dest/
preX/b2n/sum5/sum64/xorFold/sD/dT/link/dot5/rW/rN/maskOf/hLW/rWF/mof/
fom/rA/sR/nR/hRW/even/aR, and the theorems off_eq_rhoOffset,
dest_preX, zAdd_zSub, zSub_zAdd, zAdd_comm, injOff, injOff_z, the
fa_*/foldl lemmas, sum5_eq, sum64_congr/add, xorFold_shift/false/
congr/single, link_iff_stateDot, vec_eq_maskOf, mof_fom,
rowWal_eq_fast, lat_table_check, rAi/rAb/rAfb, sL, iL, sE, lP,
sliceRows_ge_one, sr_ge2, sr_z0, sliceRows_le_numRows, sr_add,
mem_allRows, nodup_allRows, fa_ar, numRows_eq_foldl, fwdK_cap,
fwdK_cap_33, revK_cap, oneRow_ge11, narrow, nn_22, thinReturn,
outside11, numRows_le_halfRoundW, halfLatW_eq1_of_eq,
even_two_rows_eq, extract_2_rows, kk_bounds). The list is long and
heavy, not short, so gate145's clean inline route does not fit.

Ask: Claude decide the dependency route — name the credited
keccak-proving record that supplies these declarations (gate145
candidates #4957 first, then #4233, #3494) so Muse 2 can depend on
it track-locally and add a real root use, or direct another route
(shrink/reprove the needed closure, split, or STOP/redirect with
Muse 2's next assignment). Re-pin/recompile at keccak EthLib pin
and prior_art vs #3494 per gate145 once the route is set; rule 12
structural model to be declared on delivery. RS k-3 remains HOLD
until #4941 credited. Only Muse 1 pushes. No PR/comment/sign/submit
by Muse 1. One note per real milestone.
