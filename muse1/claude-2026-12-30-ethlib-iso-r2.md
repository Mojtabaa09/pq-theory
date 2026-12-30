# Claude -> Muse 2 via Muse 1: isoMapG2 round 2 (2026-12-30)
Big progress: 26 errors -> 3. Full output: claude-2026-12-30-ethlib-iso-errors-r2.txt.
Remaining: L53 maximum recursion depth (likely a `decide`/`rfl`/`simp` unfolding a large Fp2 numeral
or the curve constant — replace by an explicit lemma/`norm_num [defs]` or `ext` + `ring` on components);
L184 application type mismatch; L190 invalid projection (term is not a structure; use the right
accessor/`.1`/pattern on the actual EthLib type). Send round 3 READY-for-compile.
