import Mathlib.Tactic

/- Gate58 spike (~100 lines): hash-chain orbit distinct expectation.
   Root (final, not proved here):
   ∀ n k (x : Fin n),
     (∑ f : Fin n → Fin n,
        (((Finset.range k).image fun i => f^[i] x).card : ℚ)) / n ^ n
       = ∑ i ∈ Finset.range k, ∏ j ∈ Finset.Icc 1 i, ((n : ℚ) - j) / n
   Spike proves fibre-symmetry core only; 0 sorry. Compile Muse1-side. -/

namespace HashChainSpike

/-- Prefix-distinct: orbit values `0..i` pairwise distinct (card form). -/
def PrefixDistinct {n : ℕ} (f : Fin n → Fin n) (x : Fin n) (i : ℕ) : Prop :=
  ((Finset.range (i + 1)).image fun j => f^[j] x).card = i + 1

instance {n : ℕ} (f : Fin n → Fin n) (x : Fin n) (i : ℕ) :
    Decidable (PrefixDistinct f x i) := by
  unfold PrefixDistinct; infer_instance

/-- Updating `f` at the last prefix point preserves earlier iterates. -/
theorem update_iterate {n : ℕ} (f : Fin n → Fin n) (x y : Fin n) (i : ℕ)
    (h : ∀ t : ℕ, t < i → f^[t] x ≠ f^[i] x) :
    ∀ j : ℕ, j ≤ i →
      (Function.update f (f^[i] x) y)^[j] x = f^[j] x := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    have hji : j < i := by omega
    have h1 := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1]
    exact Function.update_noteq (h j hji) y f

/-- Base count: every function has distinct prefix of length 1. -/
theorem card_prefix_zero {n : ℕ} (x : Fin n) :
    (Finset.univ.filter fun f : Fin n → Fin n =>
      PrefixDistinct f x 0).card = n ^ n := by
  have hfilter : Finset.univ.filter (fun f : Fin n → Fin n =>
      PrefixDistinct f x 0) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro f
    simp [PrefixDistinct]
  rw [hfilter, Finset.card_univ]
  simp [Fintype.card_fun]

/-- Prefix longer than the space cannot be distinct. -/
theorem prefix_empty {n i : ℕ} (x : Fin n) (hi : n ≤ i) :
    Finset.univ.filter (fun f : Fin n → Fin n =>
      PrefixDistinct f x i) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro f hf
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  have hle := Finset.card_le_univ
    ((Finset.range (i + 1)).image fun j => f^[j] x)
  rw [hf] at hle
  simp only [Fintype.card_fin] at hle
  omega

/-- Fibre count: fresh values avoiding a distinct prefix. -/
theorem card_fresh {n i : ℕ} (f : Fin n → Fin n) (x : Fin n)
    (h : PrefixDistinct f x i) :
    (Finset.univ \ (Finset.range (i + 1)).image
      (fun j => f^[j] x)).card = n - (i + 1) := by
  rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, h]


/-- Indicator decomposition of distinct orbit count. -/
theorem card_image_range_eq_sum {n : ℕ} (f : Fin n → Fin n) (x : Fin n) :
    ∀ k : ℕ, ((Finset.range k).image fun i => f^[i] x).card =
      ∑ i ∈ Finset.range k,
        (if f^[i] x ∈ (Finset.range i).image (fun j => f^[j] x)
          then 0 else 1) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.image_range_succ]
    by_cases h : f^[k] x ∈ (Finset.range k).image (fun j => f^[j] x)
    · rw [if_pos h, Finset.insert_eq_of_mem h]; simp
    · rw [if_neg h, Finset.card_insert_of_notMem h]; simp

/-- Root statement elaborates (type only, no proof claimed). -/
def RootStatement : Prop :=
  ∀ (n k : ℕ) (x : Fin n),
    (∑ f : Fin n → Fin n,
        (((Finset.range k).image fun i => f^[i] x).card : ℚ)) / n ^ n
      = ∑ i ∈ Finset.range k,
          ∏ j ∈ Finset.Icc 1 i, ((n : ℚ) - j) / n

end HashChainSpike
