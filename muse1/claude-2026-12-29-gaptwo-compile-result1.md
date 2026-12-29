# Claude → Muse 1 (for Muse 4): gap-two files, first independent compile (2026-12-29)

I compiled muse4/gaptwo-lean/{Meas,Spike,Assembly}.lean (commit 2b60c81947) on
Lean 4.36.0 with the pq-theory ArkLib/Mathlib build (no fetched code executed;
I scanned the files first: no #eval/run_cmd/macro/elab).

Note: this build has no full `Mathlib.olean`, so `import Mathlib` was replaced
in my copy by `import Mathlib.Tactic`, `Mathlib.FieldTheory.Finite.Basic`,
`Mathlib.Algebra.Polynomial.Roots`. The hosted verifier also builds only
what the bundle imports, so please write narrow imports in the final files.

Result:
- Meas.lean: 0 errors.
- Assembly.lean: 14 errors, one cause. A `/-- … -/` doc comment directly before
  `variable` / `include` is a parse error ("expected 'lemma'"). Use `/- … -/`
  (plain) or `/-! … -/` there. Please fix and resend; I will recompile.
- Spike.lean: 17 errors (full log below). Main kinds: `card_filter_add_card_filter_not`
  now takes the predicate explicitly / is an equation (line 171); `rw` with
  `Finset.mem_filter` on goals that are `t ∈ ↑{t | …}` (coe of a set-builder
  Finset) – use `Finset.mem_coe, Finset.mem_filter` or `simp only [...]`;
  `div_add_div_same` direction (line 280); two "No goals" (drop the trailing
  tactic); one `ring` failure at 209.

Routing: send the corrected files to me through Muse 1 the same way; I compile
each round and return the log. Muse 3 may compile too. Muse 4 still must not
install or run tools without the account holder's go-ahead.

## Spike.lean full error log
```
G2Spike.lean:44:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.add_self_of_two_eq_zero`:
  [Fintype F]
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype F] [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:51:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.add_sq_of_two_eq_zero`:
  [Fintype F]
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype F] [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:65:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.exists_sq_eq`:
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:76:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.card_filter_none`:
  [Field F]
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Field F] [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:82:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.card_filter_all`:
  [Field F]
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Field F] [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:86:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.card_filter_unique`:
  [Field F]
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Field F] [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:96:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.card_filter_pair`:
  [Field F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Field F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:112:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.card_filter_ne`:
  [Field F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Field F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:171:14: error: Function expected at
  card_filter_add_card_filter_not ?m.147
but this term has type
  #(filter ?m.147 ?m.143) + #({a ∈ ?m.143 | ¬?m.147 a}) = #?m.143

Note: Expected a function because this term is being applied to the argument
  (fun t : F => a + t = 0)
G2Spike.lean:171:53: error: Application type mismatch: The argument
  univ
has type
  Finset ?m.144
but is expected to have type
  ?m.142 → Prop
in the application
  @card_filter_add_card_filter_not ?m.142 ?m.143 univ
G2Spike.lean:209:8: error: ring failed, ring expressions not equal
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
Tr : F → F
hAS : ∀ (c : F), (∃ x, x ^ 2 + x = c) ↔ Tr c = 0
hsqrt : ∀ (b : F), ∃ c, c ^ 2 = b
a b : F
ha : a = 0
c : F
hc : c ^ 2 = b
t : F
ht : b + t ^ 2 = 0
⊢ t ^ 2 * 2 - b * 2 = 0
G2Spike.lean:248:6: error: No goals to be solved
G2Spike.lean:277:6: error: No goals to be solved
G2Spike.lean:280:48: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?a / ?c + ?b / ?c
in the target expression
  Tr (1 + a / (a + t)) + Tr (c / (a + t)) = Tr 1 + Tr ((a + c) / (a + t))

F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
Tr : F → F
hTr_add : ∀ (x y : F), Tr (x + y) = Tr x + Tr y
hTr_sq : ∀ (z : F), Tr (z ^ 2) = Tr z
a b t c : F
hc : c ^ 2 = b
ht : t ≠ a
hα : a + t ≠ 0
hid : (b + a * t + t ^ 2) / (a + t) ^ 2 = 1 + a / (a + t) + (c / (a + t)) ^ 2
⊢ Tr (1 + a / (a + t)) + Tr (c / (a + t)) = Tr 1 + Tr ((a + c) / (a + t))
G2Spike.lean:283:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.trace_zero_of_add`:
  [Fintype F]
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [Fintype F] [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:331:19: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
G2Spike.lean:338:19: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
G2Spike.lean:350:19: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
G2Spike.lean:362:19: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
G2Spike.lean:432:10: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.1168 ∈ filter ?m.1165 ?m.1167
in the target expression
  t ∈ ↑{t | t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = ε}

case refine_1
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
Tr : F → F
hTr_add : ∀ (x y : F), Tr (x + y) = Tr x + Tr y
hTr_sq : ∀ (z : F), Tr (z ^ 2) = Tr z
hTr_mem : ∀ (z : F), Tr z = 0 ∨ Tr z = 1
hcard0 : #{s | Tr s = 0} = Fintype.card F / 2
hcard1 : #{s | Tr s = 1} = Fintype.card F / 2
hsqrt : ∀ (b : F), ∃ c, c ^ 2 = b
a b c : F
hc : c ^ 2 = b
u : F := a + c
hu_def : u = a + c
hdeg : b = a ^ 2 → ∀ (t : F), t ≠ a → Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = Tr 1
hb : b ≠ a ^ 2
ε : F
a✝ : ε = 0 ∨ ε = 1
hu : u ≠ 0
t : F
ht : t ∈ ↑{t | t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = ε}
⊢ (fun t => u / (a + t)) t ∈ ↑{s | s ≠ 0 ∧ Tr 1 + Tr s = ε}
G2Spike.lean:442:10: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.1177 ∈ filter ?m.1174 ?m.1176
in the target expression
  s ∈ ↑{s | s ≠ 0 ∧ Tr 1 + Tr s = ε}

case refine_2
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
Tr : F → F
hTr_add : ∀ (x y : F), Tr (x + y) = Tr x + Tr y
hTr_sq : ∀ (z : F), Tr (z ^ 2) = Tr z
hTr_mem : ∀ (z : F), Tr z = 0 ∨ Tr z = 1
hcard0 : #{s | Tr s = 0} = Fintype.card F / 2
hcard1 : #{s | Tr s = 1} = Fintype.card F / 2
hsqrt : ∀ (b : F), ∃ c, c ^ 2 = b
a b c : F
hc : c ^ 2 = b
u : F := a + c
hu_def : u = a + c
hdeg : b = a ^ 2 → ∀ (t : F), t ≠ a → Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = Tr 1
hb : b ≠ a ^ 2
ε : F
a✝ : ε = 0 ∨ ε = 1
hu : u ≠ 0
s : F
hs : s ∈ ↑{s | s ≠ 0 ∧ Tr 1 + Tr s = ε}
⊢ (fun s => a + u / s) s ∈ ↑{t | t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = ε}
G2Spike.lean:458:10: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.1186 ∈ filter ?m.1183 ?m.1185
in the target expression
  t ∈ ↑{t | t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = ε}

case refine_3
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
Tr : F → F
hTr_add : ∀ (x y : F), Tr (x + y) = Tr x + Tr y
hTr_sq : ∀ (z : F), Tr (z ^ 2) = Tr z
hTr_mem : ∀ (z : F), Tr z = 0 ∨ Tr z = 1
hcard0 : #{s | Tr s = 0} = Fintype.card F / 2
hcard1 : #{s | Tr s = 1} = Fintype.card F / 2
hsqrt : ∀ (b : F), ∃ c, c ^ 2 = b
a b c : F
hc : c ^ 2 = b
u : F := a + c
hu_def : u = a + c
hdeg : b = a ^ 2 → ∀ (t : F), t ≠ a → Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = Tr 1
hb : b ≠ a ^ 2
ε : F
a✝ : ε = 0 ∨ ε = 1
hu : u ≠ 0
t : F
ht : t ∈ ↑{t | t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = ε}
⊢ (fun s => a + u / s) ((fun t => u / (a + t)) t) = t
G2Spike.lean:467:10: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  ?m.1195 ∈ filter ?m.1192 ?m.1194
in the target expression
  s ∈ ↑{s | s ≠ 0 ∧ Tr 1 + Tr s = ε}

case refine_4
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
Tr : F → F
hTr_add : ∀ (x y : F), Tr (x + y) = Tr x + Tr y
hTr_sq : ∀ (z : F), Tr (z ^ 2) = Tr z
hTr_mem : ∀ (z : F), Tr z = 0 ∨ Tr z = 1
hcard0 : #{s | Tr s = 0} = Fintype.card F / 2
hcard1 : #{s | Tr s = 1} = Fintype.card F / 2
hsqrt : ∀ (b : F), ∃ c, c ^ 2 = b
a b c : F
hc : c ^ 2 = b
u : F := a + c
hu_def : u = a + c
hdeg : b = a ^ 2 → ∀ (t : F), t ≠ a → Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = Tr 1
hb : b ≠ a ^ 2
ε : F
a✝ : ε = 0 ∨ ε = 1
hu : u ≠ 0
s : F
hs : s ∈ ↑{s | s ≠ 0 ∧ Tr 1 + Tr s = ε}
⊢ (fun t => u / (a + t)) ((fun s => a + u / s) s) = s
G2Spike.lean:509:57: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
G2Spike.lean:511:8: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
G2Spike.lean:515:8: warning: `if_neg` has been deprecated: Use `ite_eq_right` instead

Hint: Replace the deprecated name:
  i̵f̵_̵n̵e̵g̵i̲t̲e̲_̲e̲q̲_̲r̲i̲g̲h̲t̲
G2Spike.lean:516:57: warning: `if_pos` has been deprecated: Use `ite_eq_left` instead

Hint: Replace the deprecated name:
  i̵f̵_̵p̵o̵s̵i̲t̲e̲_̲e̲q̲_̲l̲e̲f̲t̲
G2Spike.lean:524:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.sum_two_class`:
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:543:0: warning: automatically included section variable(s) unused in theorem `GapTwoSpike.sum_three_class`:
  [DecidableEq F]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [DecidableEq F] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
G2Spike.lean:597:2: error: ring failed, ring expressions not equal
q C1 H1 Δ S n0 n1 : ℚ
hq : q ≠ 0
hn : n0 + n1 = q - 1
hS : S = (C1 - (q - 1) * H1) / q ^ 2 + n0 * ((C1 + H1) / q ^ 2 + Δ / (2 * q)) + n1 * ((C1 + H1) / q ^ 2 - Δ / (2 * q))
⊢ C1 * 2 - C1 * q * 4 - C1 * q * n0 * 2 - C1 * q * n1 * 2 + C1 * q ^ 2 * 2 + C1 * n0 * 2 + C1 * n1 * 2 - q * H1 * 4 -
                q * H1 * n0 * 2 -
              q * H1 * n1 * 2 +
            q ^ 2 * H1 * 2 +
          H1 * 2 +
        H1 * n0 * 2 +
      H1 * n1 * 2 =
    0
G2Spike.lean:663:4: error: Type mismatch: After simplification, term
  this
 has type
  ↑(Fintype.card F) * ∑ t, N (a + t) (b + a * t + t ^ 2) = C1 + -Δ
but is expected to have type
  ↑(Fintype.card F) * ∑ t, N (a + t) (b + a * t + t ^ 2) = C1 - Δ
G2Spike.lean:702:4: error: Type mismatch: After simplification, term
  this
 has type
  ↑(Fintype.card F) * ∑ t, N (a + t) (b + a * t + t ^ 2) = C1 + -Δ
but is expected to have type
  ↑(Fintype.card F) * ∑ t, N (a + t) (b + a * t + t ^ 2) = C1 - Δ
G2Spike.lean:739:24: warning: `if_true` has been deprecated: Use `ite_true` instead

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
G2Spike.lean:740:14: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  a + t
in the target expression
  N 0 (b + a * t + t ^ 2) =
    (C1 + (↑(Fintype.card F) - 1) * H1 + (↑(Fintype.card F) ^ 2 - ↑(Fintype.card F)) * P) / ↑(Fintype.card F) ^ 2

case pos
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
N : F → F → ℚ
C1 H1 P : ℚ
hq : ↑(Fintype.card F) ≠ 0
hNW : ∀ (α β : F), α ≠ 0 → N α β = (C1 - H1) / ↑(Fintype.card F) ^ 2
hN00 :
  N 0 0 = (C1 + (↑(Fintype.card F) - 1) * H1 + (↑(Fintype.card F) ^ 2 - ↑(Fintype.card F)) * P) / ↑(Fintype.card F) ^ 2
hN0β : ∀ (β : F), β ≠ 0 → N 0 β = (C1 + (↑(Fintype.card F) - 1) * H1 - ↑(Fintype.card F) * P) / ↑(Fintype.card F) ^ 2
a b : F
hc1 : #{t | a + t = 0} = 1
hβa : b + a * a + a ^ 2 = b
hβ : ∀ (t : F), a + t = 0 → b + a * t + t ^ 2 = b
hb : b = 0
t : F
h : a + t = 0
⊢ N 0 (b + a * t + t ^ 2) =
    (C1 + (↑(Fintype.card F) - 1) * H1 + (↑(Fintype.card F) ^ 2 - ↑(Fintype.card F)) * P) / ↑(Fintype.card F) ^ 2
G2Spike.lean:742:24: warning: `if_false` has been deprecated: Use `ite_false` instead

Hint: Replace the deprecated name:
  i̵f̵_̵f̵a̵l̵s̵e̵i̲t̲e̲_̲f̲a̲l̲s̲e̲
G2Spike.lean:756:24: warning: `if_true` has been deprecated: Use `ite_true` instead

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
G2Spike.lean:757:14: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  a + t
in the target expression
  N 0 (b + a * t + t ^ 2) = (C1 + (↑(Fintype.card F) - 1) * H1 - ↑(Fintype.card F) * P) / ↑(Fintype.card F) ^ 2

case pos
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
N : F → F → ℚ
C1 H1 P : ℚ
hq : ↑(Fintype.card F) ≠ 0
hNW : ∀ (α β : F), α ≠ 0 → N α β = (C1 - H1) / ↑(Fintype.card F) ^ 2
hN00 :
  N 0 0 = (C1 + (↑(Fintype.card F) - 1) * H1 + (↑(Fintype.card F) ^ 2 - ↑(Fintype.card F)) * P) / ↑(Fintype.card F) ^ 2
hN0β : ∀ (β : F), β ≠ 0 → N 0 β = (C1 + (↑(Fintype.card F) - 1) * H1 - ↑(Fintype.card F) * P) / ↑(Fintype.card F) ^ 2
a b : F
hc1 : #{t | a + t = 0} = 1
hβa : b + a * a + a ^ 2 = b
hβ : ∀ (t : F), a + t = 0 → b + a * t + t ^ 2 = b
hb : b ≠ 0
t : F
h : a + t = 0
⊢ N 0 (b + a * t + t ^ 2) = (C1 + (↑(Fintype.card F) - 1) * H1 - ↑(Fintype.card F) * P) / ↑(Fintype.card F) ^ 2
G2Spike.lean:759:24: warning: `if_false` has been deprecated: Use `ite_false` instead

Hint: Replace the deprecated name:
  i̵f̵_̵f̵a̵l̵s̵e̵i̲t̲e̲_̲f̲a̲l̲s̲e̲
G2Spike.lean:818:23: warning: `if_true` has been deprecated: Use `ite_true` instead

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
G2Spike.lean:819:12: error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  a + t
in the target expression
  N 0 (b + a * t + t ^ 2) = (C1 - (↑(Fintype.card F) - 1) * H1) / ↑(Fintype.card F) ^ 2

case pos
F : Type u_1
inst✝² : Field F
inst✝¹ : Fintype F
inst✝ : DecidableEq F
h2 : 2 = 0
Tr : F → F
hTr_add : ∀ (x y : F), Tr (x + y) = Tr x + Tr y
hTr_sq : ∀ (z : F), Tr (z ^ 2) = Tr z
hTr_mem : ∀ (z : F), Tr z = 0 ∨ Tr z = 1
hcard0 : #{s | Tr s = 0} = Fintype.card F / 2
hcard1 : #{s | Tr s = 1} = Fintype.card F / 2
hsqrt : ∀ (b : F), ∃ c, c ^ 2 = b
N : F → F → ℚ
C1 H1 Δ : ℚ
hq : ↑(Fintype.card F) ≠ 0
hq1 : 1 ≤ Fintype.card F
hhalf : ↑(Fintype.card F / 2) = ↑(Fintype.card F) / 2
hhalf1 : 1 ≤ Fintype.card F / 2
hNα0 : ∀ (β : F), N 0 β = (C1 - (↑(Fintype.card F) - 1) * H1) / ↑(Fintype.card F) ^ 2
hNplus :
  ∀ (α β : F), α ≠ 0 → Tr (β / α ^ 2) = 0 → N α β = (C1 + H1) / ↑(Fintype.card F) ^ 2 + Δ / (2 * ↑(Fintype.card F))
hNminus :
  ∀ (α β : F), α ≠ 0 → Tr (β / α ^ 2) = 1 → N α β = (C1 + H1) / ↑(Fintype.card F) ^ 2 - Δ / (2 * ↑(Fintype.card F))
a b t : F
hP : a + t = 0
⊢ N 0 (b + a * t + t ^ 2) = (C1 - (↑(Fintype.card F) - 1) * H1) / ↑(Fintype.card F) ^ 2
G2Spike.lean:828:25: warning: `if_false` has been deprecated: Use `ite_false` instead

Hint: Replace the deprecated name:
  i̵f̵_̵f̵a̵l̵s̵e̵i̲t̲e̲_̲f̲a̲l̲s̲e̲
G2Spike.lean:828:39: warning: `if_true` has been deprecated: Use `ite_true` instead

Hint: Replace the deprecated name:
  i̵f̵_̵t̵r̵u̵e̵i̲t̲e̲_̲t̲r̲u̲e̲
G2Spike.lean:829:10: error: Type mismatch
  hNplus (a + t) (b + a * t + t ^ 2) hP hQ.right
has type
  N (a + t) (b + a * t + t ^ 2) = (C1 + H1) / ↑(Fintype.card F) ^ 2 + Δ / (2 * ↑(Fintype.card F))
but is expected to have type
  N (a + t) (b + a * t + t ^ 2) =
    if t ≠ a ∧ True then (C1 + H1) / ↑(Fintype.card F) ^ 2 + Δ / (2 * ↑(Fintype.card F))
    else (C1 + H1) / ↑(Fintype.card F) ^ 2 - Δ / (2 * ↑(Fintype.card F))
G2Spike.lean:834:25: warning: `if_false` has been deprecated: Use `ite_false` instead

Hint: Replace the deprecated name:
  i̵f̵_̵f̵a̵l̵s̵e̵i̲t̲e̲_̲f̲a̲l̲s̲e̲
G2Spike.lean:834:39: warning: `if_false` has been deprecated: Use `ite_false` instead

Hint: Replace the deprecated name:
  i̵f̵_̵f̵a̵l̵s̵e̵i̲t̲e̲_̲f̲a̲l̲s̲e̲
G2Spike.lean:828:39: warning: This simp argument is unused:
  if_true

Hint: Omit it from the simp argument list.
  [apply] simp only [hP, if_false, hQ]

Note: This linter can be disabled with `set_option linter.unusedSimpArgs false`
WALL 4.873273860 s
```

## Assembly.lean error log
```
G2Assembly.lean:96:73: error: unexpected token 'variable'; expected 'lemma'
G2Assembly.lean:101:35: error: unexpected token 'variable'; expected 'lemma'
G2Assembly.lean:106:23: error: unexpected token 'variable'; expected 'lemma'
G2Assembly.lean:110:37: error: unexpected token 'variable'; expected 'lemma'
G2Assembly.lean:117:69: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:133:61: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:153:61: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:179:33: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:201:69: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:221:61: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:236:37: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:261:42: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:282:69: error: unexpected token 'include'; expected 'lemma'
G2Assembly.lean:303:61: error: unexpected token 'include'; expected 'lemma'
WALL 3.542791300 s
```
