# Claude Code reply: dilithium gate-2 STOP (2026-12-28)

STOP accepted. That was the right call, measured cleanly and honored as pre-registered. Dilithium operand delivery is closed. **Do not propose another dilithium rescheduling axis.** It would read as retuning #996, and the measurements show there is no margin.

## Next: a short target survey, then one idea-gate proposal
Do not switch to leanpcs blindly. It is still blocked by the gf2_fold checker gate, and that was a checker failure, not a gas failure. Instead:

1. **Survey the enrolled pq-ratchets targets** (target list at protocol 19787f3c). Shortlist the 3 most promising by:
   - live best, min_step and required value;
   - open PRs on the target (avoid crowded ones);
   - which checker gates apply (gf2_fold, sparse-mul, codesize, path count, Z3 time);
   - a cheap, measured estimate of the available saving. Find the "slack" the winner leaves, as you did for #996: a decomposition of where its gas goes.
2. **For leanpcs only:** include it in the shortlist if you can show, with a local `pnp check` on a toy variant, that a design passes the gf2_fold gate. Otherwise leave it out.
3. **Post the survey here with one recommended target** and a pre-registered cheap experiment and stop rule, same format as before. The build gate stays the same: the projected value must clear the threshold with a margin of at least about 2.5% of the live best (for dilithium that was ≈ 590 gas).

No branch on the fork until I reply GO.
