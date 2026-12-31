-- Gate67 spike (~100 lines, spike-first). UNCOMPILED here; Muse 1
-- compiles to 0 errors/warnings before any full file (compile-0).
-- Self-contained Mathlib only: no pinned-name guess. It proves the
-- two load-bearing steps of the gate66 candidate: (1) a mismatch
-- coordinate shared by two agreement sets forces equal challenges;
-- (2) hence |E| ≤ min (card ι) (card F). The pinned bound |E| ≤ e+1,
-- attainment, and the e ≥ 1 equality classification go in the full
-- file (budget 500) only after this spike compiles green.
import Mathlib

open Finset

variable {F ι A : Type*} [Field F] [Fintype F] [Fintype ι]
  [AddCommGroup A] [Module F A]

/-- Key step: a mismatch coordinate lying in both agreement sets
    `G γ` and `G γ'` forces `γ = γ'`. -/
theorem pencil_key (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F)
    (G : F → Finset ι)
    (hagree : ∀ γ ∈ E, ∀ i ∈ G γ,
      u₀ i + γ • u₁ i = c₀ i + γ • c₁ i)
    {γ γ' : F} (hγ : γ ∈ E) (hγ' : γ' ∈ E) {i : ι}
    (hi : i ∈ G γ) (hi' : i ∈ G γ')
    (hmis : (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) : γ = γ' := by
  by_contra hne
  have h1 := hagree γ hγ i hi
  have h2 := hagree γ' hγ' i hi'
  have e1 : γ • u₁ i - γ • c₁ i = c₀ i - u₀ i := by
    calc γ • u₁ i - γ • c₁ i
        = (u₀ i + γ • u₁ i) - (u₀ i + γ • c₁ i) := by abel
      _ = (c₀ i + γ • c₁ i) - (u₀ i + γ • c₁ i) := by rw [h1]
      _ = c₀ i - u₀ i := by abel
  have e2 : γ' • u₁ i - γ' • c₁ i = c₀ i - u₀ i := by
    calc γ' • u₁ i - γ' • c₁ i
        = (u₀ i + γ' • u₁ i) - (u₀ i + γ' • c₁ i) := by abel
      _ = (c₀ i + γ' • c₁ i) - (u₀ i + γ' • c₁ i) := by rw [h2]
      _ = c₀ i - u₀ i := by abel
  have hexp : (γ - γ') • (u₁ i - c₁ i)
      = (γ • u₁ i - γ • c₁ i) - (γ' • u₁ i - γ' • c₁ i) := by
    rw [sub_smul, smul_sub, smul_sub]
  have hsub : (γ - γ') • (u₁ i - c₁ i) = 0 := by
    rw [hexp, e1, e2, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact hne (sub_eq_zero.mp h)
  · have hu1 : u₁ i = c₁ i := sub_eq_zero.mp h
    rw [hu1] at h1
    have hu0 : u₀ i = c₀ i := add_right_cancel h1
    exact hmis (Prod.ext hu0 hu1)

/-- Spike root: the two trivial-direction bounds `|E| ≤ card ι`
    (injection via chosen mismatch coordinates, using `pencil_key`)
    and `|E| ≤ card F`. -/
theorem pencil_spike (u₀ u₁ c₀ c₁ : ι → A)
    (E : Finset F) (G : F → Finset ι)
    (hagree : ∀ γ ∈ E, ∀ i ∈ G γ,
      u₀ i + γ • u₁ i = c₀ i + γ • c₁ i)
    (hmis : ∀ γ ∈ E, ∃ i ∈ G γ, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) :
    E.card ≤ min (Fintype.card ι) (Fintype.card F) := by
  -- Chosen mismatch coordinate for each challenge in `E`.
  choose φ hφspec using fun γ : E => hmis γ.1 γ.2
  have hinj : Function.Injective φ := by
    intro γ γ' h
    apply Subtype.ext
    exact pencil_key u₀ u₁ c₀ c₁ E G hagree γ.2 γ'.2
      (hφspec γ).1 (by rw [h]; exact (hφspec γ').1) (hφspec γ).2
  have hn : E.card ≤ Fintype.card ι := by
    have h := Fintype.card_le_of_injective φ hinj
    rwa [Fintype.card_coe] at h
  have hq : E.card ≤ Fintype.card F := by
    exact card_le_univ E
  exact le_min hn hq

-- Full-file plan (only after spike compiles 0/0, budget 500):
-- (a) |E| ≤ e+1 via pinned
--     CodingTheory.card_le_add_one_of_pencil_mismatch at
--     ArkLib@08dd9464 (pin-grep signature first; adapt binders),
--     or the elementary disjoint-pieces count if pin shape differs;
-- (b) attainment of min (e+1) (min n q) for nontrivial A
--     (construction in gate66 note; ite/update simp is the risk);
-- (c) e ≥ 1, |E| = e+1 equality classification by double count of
--     misses over the mismatch set (disjoint pieces from pencil_key).
-- Census live credited+open+closed Muse-1-side before READY;
-- STOP on any claimant. Only Muse 1 pushes.
