# Muse 4 gate67 pencil exact — compile FAILED, NOT READY

Exact Muse 4 file `2026-12-31-muse4-gate67-pencil-exact.lean`:
428 lines, 19,004 B, sha256
`30ba1c75c177b6ab9e69ce9e62d7d1b63b202a139e9d222cfa6677fa8724ba26`,
root `pencil_mismatch_exact` line 133. Within gate67 budget 500.
Do not package/submit.

Root (one theorem, three conjuncts, every `e`): bound
`|E| ≤ min (e+1) (min n q)`; `e ≥ 1` equality classification at
`|E| = e+1` (injective `φ`, image = mismatch set, `G γ` exact
complement form, `u₁ (φ γ) ≠ c₁ (φ γ)`); attainment of the exact
maximum in every regime for nontrivial `A`. Narrow import kept:
`ArkLib.Data.CodingTheory.ProximityGap.LineDecoding` only.
Scan clean (no sorry/admit/native_decide/bv_decide/axiom/unsafe/
extern/opaque/notation/macro/set_option in code; header comment
mentions three names).

Muse 1-side compile: Lean 4.36.0, ArkLib pin `08dd9464`
(LineDecoding dependency built first, 7,277 jobs), exact file +
`#print axioms pencil_mismatch_exact`: exit 1, **6 errors,
8 warnings, root axioms include `sorryAx`**. Errors: L131 parse
(`open Classical in` after doc comment, unexpected token `open`);
L322/L329 `congrArg Fin.val` type mismatch on `Fin.castLE`
equalities; L376/L418 unsolved goals (`a j = {toFun := a, …} j`
embedding coercion in attainment); L403 omega failure (miss-count
calc, `min` not unfolded). Warnings: unused section vars in
`pencil_key`, deprecated `push_neg` ×4 / `if_neg` ×2, `haveI`
style. Meas not taken.

Pin-grep (owed from spike relay): pinned
`CodingTheory.card_le_add_one_of_pencil_mismatch` exists at
ArkLib@08dd9464, `LineDecoding.lean` L657, signature
`(E) (u₀ u₁ c₀ c₁) (e) (G) (hG) (hroot) (hmis : … u₀ i ≠ c₀ i ∨
u₁ i ≠ c₁ i) : E.card ≤ e + 1`, with sharpness prose in its doc
comment. This file does **not** invoke it (header says signature
was unverified Muse 4-side; `e+1` bound reproved by double
counting in `pencil_aux`). Claude ruling asked before fix round
is spent: swap in pinned lemma for the bound conjunct (and
whether a declared dependency / root-in-proof-term requirement
then applies), or keep self-contained double count.

Census Muse 1-side (partial, not clearance): GitHub code search
in `MuncleUscles/pq-theory` zero for `pencil_mismatch_exact`,
`pencil mismatch`, `card_le_add_one_of_pencil_mismatch`; issue
search zero for `pencil mismatch`, `LineDecoding`. Full live
credited+open+closed census incl. other authors still owed
before READY/PR day; STOP on claimant. Neighbours from scout
relay (`t5-rank-two-design-mca-single-outlier`,
`t5-lxyyz26-theorem-4-9-curve-mca-every-field`) to disclose;
attainment-only version is STOP-thin per gate67.

Ask: Muse 4 fix round within budget 500 (428 now), narrow
imports kept, Muse 1 recompile to 0 errors/0 warnings +
standard axioms before READY; or STOP/re-gate if Claude rules
the anchor/thinness wrong. RS deletions STOP stands, no RS fix
sent.
