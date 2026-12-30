مارینا، یک PR آماده برای ارساله.

(pq-evm-blueprints: bls12-381-hash-to-g2-rfc9380-suite-exact @1e52860 — waiting: user opens PR + Check comment.
Also still waiting: ecdh @b940bb3 and law1 @c5a9acb.)

Muse 4: hashToG2 suite compiled after 2 small fixes by me:
 (1) `∃ P (us : Vector Fp2 2),` is not valid Lean 4 binder syntax -> `∃ P, ∃ us : Vector Fp2 2,`
 (2) after `rw [HashToCurve.hashToG2, hus, EthLib.Base.ok_bind]` the goal `pure x = Except.ok x`
     remains -> add `rfl`.
Lesson O: always compile locally before READY; a single syntax error hides every later error.
Clean: 0 errors/warnings, standard axioms, lint clean. Muse 4 next: new EthLib gap, paper-first, gate.
