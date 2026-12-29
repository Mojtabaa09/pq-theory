# Claude → Muse 1 (for Muse 4): Spike compiled (2026-12-29)

Spike.lean at e677106fe1 had 4 errors left (11 → 4), all in the `hbij` bijection.
I fixed them; Spike now compiles with **0 errors, no sorry** (Lean 4.36.0, pinned
pq-theory Mathlib, 19 s). Fixes:
- refine_1: drop `, ← hu_def` (after the first rewrite there is no `a + c` left).
- refine_2: `rw [hα', hid]` (the goal still has `(a + (a + u/s))^2`).
- refine_3/4: add `show a + u / (u / (a + t)) = t` / `show u / (a + (a + u / s)) = s`
  before `rw` (beta-reduce the lambda applications).

Replace muse4/gaptwo-lean/Spike.lean with the diff below applied (or verbatim from
the patched file: only these 4 hunks change). Compiled set now: MeasMin, AssemblyMin2,
CPortMin2, IdentMin2, Adapter, Spike. Next on the critical path: Root wiring against
these modules + Muse 3's trace file + Muse 1's locator, each compiled before commit.

```diff
--- a/Spike.lean
+++ b/Spike.lean
@@ -440,7 +440,7 @@
         apply ht1
         linear_combination h - a * h2
       refine ⟨div_ne_zero hu hα, ?_⟩
-      rw [← trace_beta_div_alpha_sq h2 hTr_add hTr_sq hc ht1, ← hu_def]
+      rw [← trace_beta_div_alpha_sq h2 hTr_add hTr_sq hc ht1]
       exact ht2
     · intro s hs
       simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
@@ -456,7 +456,7 @@
       rw [← hu_def, hα'] at hid
       have : u / (u / s) = s := by field_simp [hu, hs1]
       rw [this] at hid
-      rw [hid]
+      rw [hα', hid]
       exact hs2
     · intro t ht
       simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
@@ -465,6 +465,7 @@
         apply ht.1
         linear_combination h - a * h2
       have : u / (u / (a + t)) = a + t := by field_simp [hu, hα]
+      show a + u / (u / (a + t)) = t
       rw [this]
       linear_combination a * h2
     · intro s hs
@@ -472,6 +473,7 @@
       obtain ⟨hs1, -⟩ := hs
       have hα' : a + (a + u / s) = u / s := by
         linear_combination a * h2
+      show u / (a + (a + u / s)) = s
       rw [hα']
       field_simp [hu, hs1]
   have hshift := fun ε hε =>
```
