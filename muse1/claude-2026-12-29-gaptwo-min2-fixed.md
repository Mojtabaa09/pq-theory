# Claude → Muse 1 (for Muse 4): progress-8 Min2 files fixed and compiled (2026-12-29)

I fixed the progress-8 files myself and compiled them on Lean 4.36.0 with the pinned
pq-theory Mathlib. **All five now compile with 0 errors, no sorry/axiom:**
MeasMin, AssemblyMin2 (both clean as sent, after the import fix), CPortMin2 (was 14),
IdentMin2 (was 8), Adapter (was 6).

Please apply the diffs below to muse4/gaptwo-lean/ (Muse 4 or you) and treat these
Min2 versions as the compiled baseline. From now on every change must be compiled
before it is committed (by you or Muse 3, or send to me). No more uncompiled drafting
or byte budgeting on uncompiled code.

Fix summary:
- All files: `import Mathlib.Data.Complex.Basic` → `import Mathlib.Basic.Complex.Basic`.
- CPortMin2: `include … in` before each lemma whose proof uses a section hypothesis
  (`hF`, `hcount_k*`, `hTr_mem`) not in its statement; `S_algebra_k1` proof by
  substituting `n1 = q-1-n0` then `field_simp; ring`; `simpa using this` →
  `linear_combination this` (`C1 + -Δ` vs `C1 - Δ`); `u := -(q * P)` with explicit
  `S`/`C1`/`H1`; dropped a stray `ring`.
- IdentMin2: `noncomputable def`; `push_cast; ring` for the ℕ→ℂ cast identity;
  `Nat.pos_of_ne_zero (by positivity)`; `unfold Ncast`; `←` on `Finset.sum_congr`;
  dropped three stray `ring`/`norm_num` after closed goals.
- Adapter: section needs `[Field F]` (numerals `0` on `F`); transports by `hd.trans hx`
  and `hd ▸ hx`.

Remaining files (Spike, CPort, Ident, CPortMin, IdentMin, Root) still have errors per
compile-result3; the Min2 line supersedes CPortMin/IdentMin. Spike still needs its 11
fixes (see compile-result3, incl. the `card_filter_add_card_filter_not (s := univ)` fix).

## Diffs (original muse4 file → compiled version)

### MeasMin.lean
```diff
--- a/MeasMin.lean
+++ b/MeasMin.lean
@@ -1,6 +1,6 @@
 -- Gap-two root statement (Muse4,2026-12-29) uncompiled draft; theorem in bundle.
 import Mathlib.Tactic
-import Mathlib.Data.Complex.Basic
+import Mathlib.Basic.Complex.Basic
 import Mathlib.Algebra.Polynomial.Roots
 open Polynomial Finset
 namespace GapTwoSecondLevelMeas
```

### AssemblyMin2.lean
```diff
--- a/AssemblyMin2.lean
+++ b/AssemblyMin2.lean
@@ -1,6 +1,6 @@
 -- AssemblyMin2 uncompiled.
 import Mathlib.Tactic
-import Mathlib.Data.Complex.Basic
+import Mathlib.Basic.Complex.Basic
 namespace GapTwoAssemblyScratch
 section Assembly
 variable {k q r e d C1 C2 H2 L L2 S : ℕ} {κ p1 p2 : ℂ}
```

### CPortMin2.lean
```diff
--- a/CPortMin2.lean
+++ b/CPortMin2.lean
@@ -1,11 +1,12 @@
 -- CPortMin2 uncompiled.
 import Mathlib.Tactic
-import Mathlib.Data.Complex.Basic
+import Mathlib.Basic.Complex.Basic
 import Mathlib.FieldTheory.Finite.Basic
 open Finset
 namespace GapTwoSecondLevel.SEval
 variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
 variable {q : ℂ} (hF : (Fintype.card F : ℂ) = q)
+include hF in
 lemma sum_two_class {N : F → F → ℂ} {a b : F} {P : F → Prop} [DecidablePred P] {V1 V0 : ℂ}
     (hN : ∀ t : F, N (a + t) (b + a * t + t ^ 2) = if P t then V1 else V0) :
     (∑ t, N (a + t) (b + a * t + t ^ 2)) = ((univ.filter P).card : ℂ) * V1
@@ -19,6 +20,7 @@
   rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib,
     Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hite, hF]
   ring
+include hF in
 lemma sum_three_class {N : F → F → ℂ} {a b : F} {P Q : F → Prop}
     [DecidablePred P] [DecidablePred Q] {V0 V1 V2 : ℂ}
     (hdis : ∀ t : F, P t → ¬ Q t)
@@ -46,9 +48,8 @@
 lemma S_algebra_k1 {q C1 H1 Δ S n0 n1 : ℂ} (hq : q ≠ 0) (hn : n0 + n1 = q - 1)
     (hS : S = (C1 - (q - 1) * H1) / q ^ 2 + n0 * ((C1 + H1) / q ^ 2 + Δ / (2 * q))
       + n1 * ((C1 + H1) / q ^ 2 - Δ / (2 * q))) : 2 * q * S = 2 * C1 + (n0 - n1) * Δ := by
-  have h2C : (2 : ℂ) ≠ 0 := by norm_num
-  rw [hS]; field_simp [hq]
-  linear_combination (2 * (C1 + H1) * q) * hn
+  have h1 : n1 = q - 1 - n0 := by linear_combination hn
+  subst h1; rw [hS]; field_simp; ring
 lemma S_algebra_k3 {q C1 H1 u S : ℂ} (hq : q ≠ 0)
     (hS : S = 1 * ((C1 + (q - 1) * H1 + u) / q ^ 2) + (q - 1) * ((C1 - H1) / q ^ 2)) :
     q * S = C1 + u / q := by
@@ -77,6 +78,7 @@
         Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 0)).card = Fintype.card F / 2 ∧
       (univ.filter (fun t => t ≠ a ∧ Tr ((b + a * t + t ^ 2) / (a + t) ^ 2) = 1)).card
           = Fintype.card F / 2 - 1))
+include hF hcount_k0 in
 theorem S_eval_k0 {N : F → F → ℂ} {C1 Δ : ℂ} (hq : q ≠ 0)
     (hN1 : ∀ α : F, N α 0 = (C1 + (q - 1) * Δ) / q ^ 2)
     (hN0 : ∀ α β : F, β ≠ 0 → N α β = (C1 - Δ) / q ^ 2)
@@ -94,14 +96,15 @@
   refine ⟨fun ha => ?_, fun ha htr => ?_, fun ha htr => ?_⟩
   · rw [hc1 ha] at hS
     have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
-    simpa using this
+    linear_combination this
   · rw [hc2 ha htr] at hS
     have hres := S_algebra_odd_m hq (n := 2) (by simpa using hS)
     have e : (2 : ℂ) - 1 = 1 := by norm_num
     rwa [e, one_mul] at hres
   · rw [hc0 ha htr] at hS
     have := S_algebra_odd_m hq (n := 0) (by simpa using hS)
-    simpa using this
+    linear_combination this
+include hF hcount_k2 in
 theorem S_eval_k2 {N : F → F → ℂ} {C1 Δ : ℂ} (hq : q ≠ 0)
     (hN1 : ∀ α : F, N α (α ^ 2) = (C1 + (q - 1) * Δ) / q ^ 2)
     (hN0 : ∀ α β : F, β ≠ α ^ 2 → N α β = (C1 - Δ) / q ^ 2)
@@ -119,12 +122,13 @@
   refine ⟨fun ha => ?_, fun ha hb => ?_, fun ha hb => ?_⟩
   · rw [hc1 ha] at hS
     have := S_algebra_odd_m hq (n := 1) (by simpa using hS)
-    simpa using this
+    linear_combination this
   · rw [hcq ha hb] at hS
     exact S_algebra_odd_m hq (n := q) (by simpa [hF] using hS)
   · rw [hc0 ha hb] at hS
     have := S_algebra_odd_m hq (n := 0) (by simpa using hS)
-    simpa using this
+    linear_combination this
+include hF hcount_k3 in
 theorem S_eval_k3 (h2 : (2 : F) = 0) {N : F → F → ℂ} {C1 H1 P : ℂ} (hq : q ≠ 0)
     (hNW : ∀ α β : F, α ≠ 0 → N α β = (C1 - H1) / q ^ 2)
     (hN00 : N 0 0 = (C1 + (q - 1) * H1 + (q ^ 2 - q) * P) / q ^ 2)
@@ -148,7 +152,7 @@
         · rw [if_neg h]; exact hNW _ _ h)
     rw [hc1] at hS
     have := S_algebra_k3 (u := (q ^ 2 - q) * P) hq (by simpa using hS)
-    rw [this]; field_simp [hq]; ring
+    rw [this]; field_simp [hq]
   · intro hb
     have hS := sum_two_class (N := N) (a := a) (b := b)
       (P := fun t : F => a + t = 0)
@@ -159,8 +163,9 @@
         · rw [if_pos h]; rw [h, hβ t h]; exact hN0β b hb
         · rw [if_neg h]; exact hNW _ _ h)
     rw [hc1] at hS
-    have := S_algebra_k3 (u := -q * P) hq (by simpa using hS)
-    rw [this]; field_simp [hq]
+    have := S_algebra_k3 (S := ∑ t, N (a + t) (b + a * t + t ^ 2)) (C1 := C1) (H1 := H1) (u := -(q * P)) hq (by rw [hS]; push_cast; ring)
+    rw [this]; field_simp; ring
+include hF hTr_mem hcount_k3 hcount_k1 in
 theorem S_eval_k1 (h2 : (2 : F) = 0) {N : F → F → ℂ} {C1 H1 Δ : ℂ} (hq : q ≠ 0)
     (hq1 : 1 ≤ Fintype.card F)
     (hhalf : ((Fintype.card F / 2 : ℕ) : ℂ) = q / 2)
```

### IdentMin2.lean
```diff
--- a/IdentMin2.lean
+++ b/IdentMin2.lean
@@ -1,23 +1,23 @@
 -- IdentMin2 uncompiled.
 import Mathlib.Tactic
-import Mathlib.Data.Complex.Basic
+import Mathlib.Basic.Complex.Basic
 import Mathlib.Algebra.Polynomial.Roots
 namespace GapTwoIdentScratch
-def Ncast {F : Type*} (Nm : F → F → ℕ) (α β : F) : ℂ := ((Nm α β : ℕ) : ℂ)
-def C1C (q k : ℕ) : ℂ := ((Nat.choose q (k + 1) : ℕ) : ℂ)
-def C2C (q k : ℕ) : ℂ := ((Nat.choose q (k + 2) : ℕ) : ℂ)
-def H1C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 1) / 2) : ℕ) : ℂ)
-def H2C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)
-def Dplus (e d : ℕ) (p : ℂ) : ℂ :=
+noncomputable def Ncast {F : Type*} (Nm : F → F → ℕ) (α β : F) : ℂ := ((Nm α β : ℕ) : ℂ)
+noncomputable def C1C (q k : ℕ) : ℂ := ((Nat.choose q (k + 1) : ℕ) : ℂ)
+noncomputable def C2C (q k : ℕ) : ℂ := ((Nat.choose q (k + 2) : ℕ) : ℂ)
+noncomputable def H1C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 1) / 2) : ℕ) : ℂ)
+noncomputable def H2C (q k : ℕ) : ℂ := ((Nat.choose (q / 2) ((k + 2) / 2) : ℕ) : ℂ)
+noncomputable def Dplus (e d : ℕ) (p : ℂ) : ℂ :=
   ((2 : ℂ) * (e : ℂ) + (2 : ℂ) * (d : ℂ) * Complex.I) * p
-def Dminus (e d : ℕ) (p : ℂ) : ℂ :=
+noncomputable def Dminus (e d : ℕ) (p : ℂ) : ℂ :=
   ((2 : ℂ) * (e : ℂ) - (2 : ℂ) * (d : ℂ) * Complex.I) * p
-def Dkappa (κ p : ℂ) : ℂ := (2 : ℂ) * κ * p
-def Qof (r : ℕ) : ℕ := 2 ^ (r - 2)
-def eof (r : ℕ) : ℕ := 2 ^ ((r - 2) / 2)
-def dof (r : ℕ) : ℕ := (r % 2) * eof r
-def κof (r : ℕ) : ℂ := Complex.I ^ (r % 2)
-def PrOf (r : ℕ) : Polynomial ℂ :=
+noncomputable def Dkappa (κ p : ℂ) : ℂ := (2 : ℂ) * κ * p
+noncomputable def Qof (r : ℕ) : ℕ := 2 ^ (r - 2)
+noncomputable def eof (r : ℕ) : ℕ := 2 ^ ((r - 2) / 2)
+noncomputable def dof (r : ℕ) : ℕ := (r % 2) * eof r
+noncomputable def κof (r : ℕ) : ℂ := Complex.I ^ (r % 2)
+noncomputable def PrOf (r : ℕ) : Polynomial ℂ :=
   (1 + Polynomial.X) ^ (Qof r + eof r) *
   (1 - Polynomial.C Complex.I * Polynomial.X) ^ (Qof r + dof r) *
   (1 - Polynomial.X) ^ (Qof r - eof r) *
@@ -36,7 +36,7 @@
   rw [sum_Ncast_eq_cast_sum, ← hSdef]
 theorem hSigmaC_of_nat (h : L2 + (k + 2) * L = S) :
     (L2 : ℂ) + ((k + 2 : ℕ) : ℂ) * (L : ℂ) = (S : ℂ) := by
-  rw [← h, Nat.cast_add, Nat.cast_mul]
+  rw [← h]; push_cast; ring
 theorem hcast_qm1_of (hq1 : 1 ≤ q) : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
   rw [Nat.cast_sub hq1, Nat.cast_one]
 theorem hcast_q2mq_of (hq1 : 1 ≤ q) :
@@ -59,10 +59,10 @@
   refine ⟨hqpos, ?_, hcast_qm1_of hqpos, hcast_q2mq_of hqpos, ?_, ?_⟩
   · exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hqpos)
   · rw [hdiv, hqhalf]; push_cast; ring
-  · rw [hdiv]; positivity
+  · rw [hdiv]; exact Nat.pos_of_ne_zero (by positivity)
 theorem Ncast_eq_NcCast (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
     (α β : F) : Ncast Nm α β = ((Nc (k + 1) α β : ℕ) : ℂ) := by
-  rw [hNmNc α β]; rfl
+  unfold Ncast; rw [hNmNc α β]
 
 theorem Ncast_eq_of_NcCast_eq_of (hNmNc : ∀ α β : F, Nm α β = Nc (k + 1) α β)
     {P : F → F → Prop} {V : F → F → ℂ}
@@ -92,7 +92,7 @@
   rcases hmod with h | h
   · have hs : (-1 : ℂ) ^ r = 1 := by rwa [if_pos h] at hsign
     exact Or.inl ⟨by rw [hTr_one, h]; exact Nat.cast_zero, hs,
-      by rw [hsucc, hs]; norm_num⟩
+      by rw [hsucc, hs]⟩
   · have hs : (-1 : ℂ) ^ r = -1 := by
       rwa [if_neg (by omega : ¬ r % 2 = 0)] at hsign
     exact Or.inr ⟨by rw [hTr_one, h]; exact Nat.cast_one, hs,
@@ -107,17 +107,17 @@
     (hSdef : S = ∑ t : F, Nm (a + t) (b + a * t + t ^ 2)) {c V : ℂ}
     (h : c * (∑ t : F, N (a + t) (b + a * t + t ^ 2)) = V) :
     c * (S : ℂ) = V := by
-  rw [← sum_Ncast_eq_S hSdef, Finset.sum_congr rfl (fun t _ => hN _ _)]; exact h
+  rw [← sum_Ncast_eq_S hSdef, ← Finset.sum_congr rfl (fun t _ => hN _ _)]; exact h
 theorem hL_of_div (hqC : (q : ℂ) ≠ 0) {V : ℂ}
     (h : (L : ℂ) = V / (q : ℂ) ^ 2) : (q : ℂ) ^ 2 * (L : ℂ) = V := by
   rw [h]; field_simp
 theorem hL_of_div_add (hqC : (q : ℂ) ≠ 0) {V W : ℂ}
     (h : (L : ℂ) = V / (q : ℂ) ^ 2 + W / (2 * (q : ℂ))) :
     (q : ℂ) ^ 2 * (L : ℂ) = V + (q : ℂ) * W / 2 := by
-  rw [h]; field_simp; ring
+  rw [h]; field_simp
 theorem hL_of_div_sub (hqC : (q : ℂ) ≠ 0) {V W : ℂ}
     (h : (L : ℂ) = V / (q : ℂ) ^ 2 - W / (2 * (q : ℂ))) :
     (q : ℂ) ^ 2 * (L : ℂ) = V - (q : ℂ) * W / 2 := by
-  rw [h]; field_simp; ring
+  rw [h]; field_simp
 end IdentMin
 end GapTwoIdentScratch
```

### Adapter.lean
```diff
--- a/Adapter.lean
+++ b/Adapter.lean
@@ -2,16 +2,16 @@
 import Mathlib.Tactic
 open Finset
 namespace GapTwoAdapter
-variable {F : Type*} [Fintype F] [DecidableEq F]
+variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
 -- shiftPair .1/.2 predicate -> spelled alpha/beta predicate: pointwise iff.
 theorem filter_card_congr {P Q : F → Prop} [DecidablePred P] [DecidablePred Q]
     (h : ∀ t, P t ↔ Q t) : (univ.filter P).card = (univ.filter Q).card := by
   congr 1; ext t; simp [h t]
 -- k1 antecedents: d := Tr r 1 and sq_eq/sq_ne transport to Tr 1 = 0/1, b = a^2 / b ≠ a^2.
 theorem antecedent_transport {d x : F} {P Q : Prop} (hd : d = x) (hPQ : P ↔ Q)
-    (h : d = 0 → P) : x = 0 → Q := fun hx => hPQ.mp (h (by rw [hd, hx]))
+    (h : d = 0 → P) : x = 0 → Q := fun hx => hPQ.mp (h (hd.trans hx))
 theorem antecedent_transport_ne {d x : F} {P Q : Prop} (hd : d = x) (hPQ : P ↔ Q)
-    (h : d ≠ 0 → P) : x ≠ 0 → Q := fun hx => hPQ.mp (h (by rwa [hd]))
+    (h : d ≠ 0 → P) : x ≠ 0 → Q := fun hx => hPQ.mp (h (hd ▸ hx))
 -- Parity: trace tr_one_eq : Tr r 1 = ((r % 2 : ℕ) : F) is exactly IdentMin2 hTr_one
 -- (Tr := Tr r); hTr_one_even/odd/parity and Tr1 = if Even r then 0 else 1 unused.
 end GapTwoAdapter
```
