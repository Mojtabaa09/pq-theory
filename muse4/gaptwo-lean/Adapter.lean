-- Trace->CPort adapter (Muse4 draft, uncompiled). Trace defs/theorems: Muse3.
import Mathlib.Tactic
open Finset
namespace GapTwoAdapter
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
-- shiftPair .1/.2 predicate -> spelled alpha/beta predicate: pointwise iff.
omit [Field F] [DecidableEq F] in
theorem filter_card_congr {P Q : F → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ t, P t ↔ Q t) : (univ.filter P).card = (univ.filter Q).card := by
  congr 1; ext t; simp [h t]
-- k1 antecedents: d := Tr r 1 and sq_eq/sq_ne transport to Tr 1 = 0/1, b = a^2 / b ≠ a^2.
omit [Fintype F] [DecidableEq F] in
theorem antecedent_transport {d x : F} {P Q : Prop} (hd : d = x) (hPQ : P ↔ Q)
    (h : d = 0 → P) : x = 0 → Q := fun hx => hPQ.mp (h (hd.trans hx))
omit [Fintype F] [DecidableEq F] in
theorem antecedent_transport_ne {d x : F} {P Q : Prop} (hd : d = x) (hPQ : P ↔ Q)
    (h : d ≠ 0 → P) : x ≠ 0 → Q := fun hx => hPQ.mp (h (hd▸hx))
-- Parity: trace tr_one_eq : Tr r 1 = ((r % 2 : ℕ) : F) is exactly IdentMin2 hTr_one
-- (Tr := Tr r); hTr_one_even/odd/parity and Tr1 = if Even r then 0 else 1 unused.
end GapTwoAdapter
