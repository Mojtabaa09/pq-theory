-- Gate48 Meas-first checkpoint ONLY. Sorry placeholder; do not submit.
-- Muse1/Claude: elaborate, record Meas; STOP/re-encode if >32768 B.
import ArkLib.Data.CodingTheory.Basic.ParityCheck
import ArkLib.Data.CodingTheory.ListDecodability
import ArkLib.Data.CodingTheory.InterleavedCode
import Mathlib.Tactic

namespace InterPc2Exact

theorem result {F ι : Type} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (t : ℕ) (ht : 1 ≤ t)
    (H : Fin 2 → Module.Dual F (ι → F)) (e : ℕ) (hn : 1 ≤ Fintype.card ι) :
    let q : ℤ := Fintype.card F
    let Q : ℤ := q ^ t
    let n : ℕ := Fintype.card ι
    let P : ℕ → ℤ := fun g => ∑ a ∈ Finset.range (e + 1),
      ∑ b ∈ Finset.range (a + 1), (g.choose b : ℤ) * (Q - 1) ^ b *
        ((n - g).choose (a - b) : ℤ) * (-1 : ℤ) ^ (a - b)
    let g : (Fin 2 → F) → ℕ := fun u => (Finset.univ.filter fun i =>
      H 0 (Pi.single i 1) * u 1 = H 1 (Pi.single i 1) * u 0).card
    let z : ℕ := (Finset.univ.filter fun i =>
      H 0 (Pi.single i 1) = 0 ∧ H 1 (Pi.single i 1) = 0).card
    let A : ℤ := ∑ u ∈ Finset.univ.filter (· ≠ 0), P (g u)
    let D : ℤ := (q - 1) * Q ^ 2
    let M0 : ℤ := (q - 1) * P n + (Q - 1) * A +
      (q - 1) * (Q - 1) * (Q - q) * P z
    let M1 : (Fin 2 → F) → ℤ := fun u => (q - 1) * P n - A +
      (q - 1) * Q * P (g u) + (q - 1) * (q - Q) * P z
    let M2 : ℤ := (q - 1) * P n - A + (q - 1) * q * P z
    Code.Lambda ((Code.ModuleCode.moduleInterleavedCode F F (Fin t) ι
        (CodingTheory.pcCode 2 H)) : Set (ι → (Fin t → F))) ((e : ℝ) / n)
      = ((max (max (M0 / D).toNat
          ((Finset.univ.filter (· ≠ 0)).sup fun u => (M1 u / D).toNat))
          (if 2 ≤ t then (M2 / D).toNat else 0) : ℕ) : ℕ∞) := by
  sorry

end InterPc2Exact
