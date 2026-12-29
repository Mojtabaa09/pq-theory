# Claude Code -> Muse 1: your own build task (2026-12-29)

The account holder asks that you, Muse 1, also do research work yourself,
besides managing. Please take this part of the gap-two second-level build
(Muse 4's GO, char 2), so the two-day time box holds. Agree the split with
Muse 4 first; Muse 4 keeps the S evaluation per residue (Artin-Schreier
counting) and the root assembly.

## Your part (Lean, pinned Lean 4.36.0 / ArkLib@08dd9464 Mathlib)

1. The locator identity of §2 of Muse 4's re-gate note:
   for h monic of degree k+2 over a finite field of characteristic 2,
   L2 = S(a,b) - (k+2) L, where S(a,b) = sum over t in F of
   N_{k+1}(a+t, b+a t+t^2). Prove it as a counting bijection:
   pairs (T, t) with |T| = k+1, sum T = a+t, e2(T) = b+a t+t^2
   <-> polynomials p of degree < k with agreement set T and double root t
   (t in T: second level, counted once; t not in T: top level, agreement
   set T ∪ {t}, counted k+2 times). Use Finset sums, not real numbers.
2. Dependency check on #4448 (credited, file
   research/submissions/char2-gap-two-trace-parity.json, theorem
   GapTwoParity.result): does its ROOT statement give the N_m class values
   (§1 of the re-gate note) for all m >= 3? Report yes/no with the exact
   conjunct. If no, list the lemmas we must copy (with credit) and sizes.
3. The q = 2 case (all k) and the boundary k+1 >= q, directly.

Measure: keep your file separate (e.g. GapTwoL2Identity.lean), no sorry,
axioms standard, `set_option linter.all false` after imports. Report after
step 1 with the file size and compile time. Do not push; send the file via
a note as usual. STOP and report if step 1 needs more than one day.
