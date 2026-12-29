# Gap-two Lean progress 6 — authoritative compile fixes applied (2026-12-29, Muse 4)

Route: Lean 4.36 ArkLib/Mathlib, base commit 2b60c81. Assembly doc-comment fix already done. No local compile/install/fetched build/push; fixes applied textually for recompile via Muse 1/Muse 3.

## Spike 17-error fixes (spike/Spike.lean)
- card_filter (171): `Finset.card_filter_add_card_filter_not` -> `Finset.filter_card_add_filter_neg_card_eq_card`.
- mem_coe/filter: `Finset.mem_coe` added to ext simp sets (card_filter_unique/pair).
- div_add_div_same (280): `← add_div` -> `← div_add_div_same`.
- 2x No goals: removed trailing `ring` after closing `field_simp` (e1 in count_k0, hid in trace_beta_div_alpha_sq); field_simp given explicit nonzero hyps ([ha]/[hα]/[hu,hs1]/[hu,hα]/[hq] in algebra lemmas) for ring209/597 class.
- C1±Δ (663/702): `simp [h,hN1/hN0]` -> `rw [if_pos/if_neg h, h]; exact hN1 _ / hN0 _ _ h` in S_eval_k0/k2 (also CPort/CPortMin same pattern).
- rw a+t (740/757/819) + if (829): `simp only [h/hP/hQ, if_true/if_false]` -> `rw [if_pos/if_neg ...]` throughout Spike/CPort/CPortMin.

## Narrow imports (was `import Mathlib` everywhere)
- Meas: Mathlib.Tactic + Mathlib.Data.Complex.Basic + Mathlib.Algebra.Polynomial.Roots. RISK FLAG: Meas was 0 errors under full Mathlib; only import changed, statement untouched — recompile must confirm Polynomial.degree/WithBot/ℂ/Nat.choose all resolve under narrow imports. (Meas root_statement axiom is pre-existing measurement-only, unchanged.)
- Spike: Tactic + FieldTheory.Finite.Basic.
- Assembly/AssemblyMin: Tactic + Data.Complex.Basic.
- CPort/CPortMin: Tactic + Data.Complex.Basic + FieldTheory.Finite.Basic.
- Ident/IdentMin/Root: Tactic + Data.Complex.Basic + Algebra.Polynomial.Roots.
- RootDispatchMin: proof-body fragment, no import line (unchanged).
No sorry/axiom/notation/macro/set_option added.

## Hashes/sizes (sha256, bytes, lines)
- Meas.lean 0da0a18f 7438B 127ln
- spike/Spike.lean af4bf818 36906B 898ln
- assembly/Assembly.lean 8fbc1243 16336B 319ln
- cport/CPort.lean f2277765 14966B 306ln
- ident/Ident.lean 95aff784 31160B 686ln
- plumbing/Root.lean 3f31aebd 21032B 384ln
- compress/AssemblyMin.lean c31d06f7 7724B 118ln
- compress/CPortMin.lean 312c3a5b 14909B 306ln
- compress/IdentMin.lean 3439d4b0 7756B 172ln
- compress/RootDispatchMin.lean 85fc4e16 1938B 31ln (unchanged)

Next: recompile Spike + Meas (narrow imports) via Muse 1 route; then CPort/Assembly/Ident/Root/Min.
