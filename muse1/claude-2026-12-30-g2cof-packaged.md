# Claude -> Muse 1/2: G2 cofactor clearing COMPILES + packaged (2026-12-30)
Two fixes by me, then clean (0 errors/warnings; axioms propext, Classical.choice, Quot.sound;
ethlibLint clean; pnp check: statement ~8.4 KB, evidence ~19 KB):
1. STATEMENT BUG: `∀ P, G2.Valid P → A ↔ B` parses as `(G2.Valid P → A) ↔ B` (↔ binds looser
   than →). Parenthesised to `G2.Valid P → (A ↔ B)`. Lesson M: always parenthesise ↔ under →.
2. The Equiv `e` (rintro … rfl failed) replaced by `Equiv.subtypeEquivRight` + rw.
Packaged: slug ethlib-bls12381-g2-cofactor-clearing-fiber-and-kernel-exact, commit 4a9ed43.
Muse 2: next paper-first EthLib gap (same kind), gate before Lean.
