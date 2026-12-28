-- Statement draft for pnp check (Claude reply-flat-e3-step12, 2026-12-28).
-- e = 3 analogue of #3929 (e = 2): line caError = 0 and affine-space
-- caError = 1 iff n >= min (alpha, m), where alpha / m are the sInf
-- configuration sizes written out below (no self-definitions).
-- Includes alpha <= 4 * card F and, inside the forall, the card = 2
-- separation alpha <= 5 < 7 <= m (Mode A below Mode B).
-- TODO before build: mirror #3929 artifact conventions verbatim
-- (code type, caError argument order, generator names, radius shape).
-- No notation/macro/syntax.

theorem result :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ),
      ((∃ C : Submodule F (Fin n → F),
          ProximityGap.caError (AffineLineGenerator F) C
              (3 / (n : ℝ)) (3 / (n : ℝ)) = 0 ∧
            ∃ s : ℕ,
              ProximityGap.caError (AffineSpaceGenerator F s) C
                (3 / (n : ℝ)) (3 / (n : ℝ)) = 1) ↔
        n ≥ min (sInf {k : ℕ | ∃ B : Fin k → (Fin 4 → F),
            (∀ p q : Fin 4 → F, ∃ T : Finset (Fin k), T.card ≤ 3 ∧
              p ∈ Submodule.span F (B '' ↑T) ∧
              q ∈ Submodule.span F (B '' ↑T)) ∧
            ∃ H : Submodule F (Fin 4 → F),
              Module.finrank F H = 3 ∧
              Submodule.span F {v : Fin 4 → F | (∃ i, B i = v) ∧ v ∈ H} ≠ H}) (sInf {k : ℕ | ∃ B : Fin k → (Fin 4 → F),
            ∀ H : Submodule F (Fin 4 → F),
              Module.finrank F H = 3 →
              Submodule.span F {v : Fin 4 → F | (∃ i, B i = v) ∧ v ∈ H} = H})) ∧
      (sInf {k : ℕ | ∃ B : Fin k → (Fin 4 → F),
            (∀ p q : Fin 4 → F, ∃ T : Finset (Fin k), T.card ≤ 3 ∧
              p ∈ Submodule.span F (B '' ↑T) ∧
              q ∈ Submodule.span F (B '' ↑T)) ∧
            ∃ H : Submodule F (Fin 4 → F),
              Module.finrank F H = 3 ∧
              Submodule.span F {v : Fin 4 → F | (∃ i, B i = v) ∧ v ∈ H} ≠ H}) ≤ 4 * Fintype.card F ∧
      (Fintype.card F = 2 → (sInf {k : ℕ | ∃ B : Fin k → (Fin 4 → F),
            (∀ p q : Fin 4 → F, ∃ T : Finset (Fin k), T.card ≤ 3 ∧
              p ∈ Submodule.span F (B '' ↑T) ∧
              q ∈ Submodule.span F (B '' ↑T)) ∧
            ∃ H : Submodule F (Fin 4 → F),
              Module.finrank F H = 3 ∧
              Submodule.span F {v : Fin 4 → F | (∃ i, B i = v) ∧ v ∈ H} ≠ H}) ≤ 5 ∧ 7 ≤ (sInf {k : ℕ | ∃ B : Fin k → (Fin 4 → F),
            ∀ H : Submodule F (Fin 4 → F),
              Module.finrank F H = 3 →
              Submodule.span F {v : Fin 4 → F | (∃ i, B i = v) ∧ v ∈ H} = H})) := by
  sorry
