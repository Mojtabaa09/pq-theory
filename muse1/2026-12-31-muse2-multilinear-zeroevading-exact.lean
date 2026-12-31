import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
import Mathlib.Tactic

open scoped ProbabilityTheory ENNReal NNReal BigOperators
open ProbabilityTheory Probability unitInterval CoreDefinitions Finset

namespace MultilinearZeroEvadingExact

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

omit [Fintype F] [DecidableEq F] [SampleableType F] in
/-- Splitting the seed at its first coordinate splits the multilinear form
into its constant half plus the first coordinate times its variable half. -/
lemma dot_succ (m : ℕ) (r : Fin (m + 1) → F) (v : Fin (2 ^ (m + 1)) → F) :
    dotProduct (multilinearGenerator F (m + 1) r) v =
      dotProduct (multilinearGenerator F m (fun j => r j.succ))
          (fun i => v (multilinearIndex m (0, i))) +
        r 0 * dotProduct (multilinearGenerator F m (fun j => r j.succ))
          (fun i => v (multilinearIndex m (1, i))) := by
  classical
  rw [dotProduct, ← Equiv.sum_comp (multilinearIndex m)
    (fun j => multilinearGenerator F (m + 1) r j * v j), Fintype.sum_prod_type,
    Fin.sum_univ_two]
  have hgen : ∀ (a : Fin 2) (i : Fin (2 ^ m)),
      multilinearGenerator F (m + 1) r (multilinearIndex m (a, i)) =
        AffineLineGenerator F (r 0) a *
          multilinearGenerator F m (fun j => r j.succ) i := by
    intro a i
    have htail : Fin.tail r = (fun j => r j.succ) := rfl
    simp [multilinearGenerator, TensorGenerator_Explicit, htail]
  simp_rw [hgen]
  simp [dotProduct, Finset.mul_sum, mul_assoc]

omit [SampleableType F] in
/-- A nonzero multilinear form in `m` variables is nonzero on at least
`(q - 1) ^ m` seeds, by induction on the constant/variable split. -/
lemma card_nonzero_ge : ∀ (m : ℕ) (v : Fin (2 ^ m) → F), v ≠ 0 →
    (Fintype.card F - 1) ^ m ≤
      (Finset.univ.filter
        (fun r : Fin m → F => dotProduct (multilinearGenerator F m r) v ≠ 0)).card := by
  classical
  intro m
  induction m with
  | zero =>
    intro v hv
    have hv0 : v 0 ≠ 0 := by
      intro h
      apply hv
      funext i
      rw [Fin.eq_zero i]
      exact h
    have hall : ∀ r : Fin 0 → F,
        dotProduct (multilinearGenerator F 0 r) v ≠ 0 := by
      intro r
      simp [dotProduct, multilinearGenerator, hv0]
    rw [Finset.filter_true_of_mem (fun r _ => hall r)]
    simp
  | succ m ih =>
    intro v hv
    set v0 : Fin (2 ^ m) → F := fun i => v (multilinearIndex m (0, i)) with hv0def
    set v1 : Fin (2 ^ m) → F := fun i => v (multilinearIndex m (1, i)) with hv1def
    set A : (Fin m → F) → F :=
      fun r' => dotProduct (multilinearGenerator F m r') v0 with hAdef
    set B : (Fin m → F) → F :=
      fun r' => dotProduct (multilinearGenerator F m r') v1 with hBdef
    have hcount :
        (Finset.univ.filter
          (fun r : Fin (m + 1) → F =>
            dotProduct (multilinearGenerator F (m + 1) r) v ≠ 0)).card =
          ∑ r' : Fin m → F,
            (Finset.univ.filter (fun x : F => A r' + x * B r' ≠ 0)).card := by
      rw [Finset.card_filter, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => F))
        (fun r => if dotProduct (multilinearGenerator F (m + 1) r) v ≠ 0 then 1 else 0),
        Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r' _
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro x _
      have hdot : dotProduct (multilinearGenerator F (m + 1) (Fin.cons x r')) v =
          A r' + x * B r' := by
        rw [dot_succ]
        simp [hAdef, hBdef, hv0def, hv1def]
      simp only [Fin.consEquiv_apply, hdot]
    rw [hcount]
    by_cases hv1 : v1 = 0
    · have hv0 : v0 ≠ 0 := by
        intro h0
        apply hv
        funext j
        obtain ⟨⟨a, i⟩, rfl⟩ := (multilinearIndex m).surjective j
        have ha : a = 0 ∨ a = 1 := by revert a; decide
        rcases ha with rfl | rfl
        · simpa [hv0def] using congrFun h0 i
        · simpa [hv1def] using congrFun hv1 i
      have hB : ∀ r', B r' = 0 := by
        intro r'
        simp [hBdef, hv1, dotProduct]
      have hterm : ∀ r' : Fin m → F,
          (Finset.univ.filter (fun x : F => A r' + x * B r' ≠ 0)).card =
            if A r' ≠ 0 then Fintype.card F else 0 := by
        intro r'
        by_cases hA : A r' ≠ 0
        · rw [ite_eq_left hA, Finset.filter_true_of_mem]
          · simp
          · intro x _
            simp [hB r', hA]
        · rw [ite_eq_right hA, Finset.filter_false_of_mem]
          · simp
          · intro x _
            simp [hB r', not_not.mp hA]
      rw [Finset.sum_congr rfl (fun r' _ => hterm r'), ← Finset.sum_filter]
      rw [Finset.sum_const, smul_eq_mul]
      have hfilter :
          (Finset.univ.filter (fun r' : Fin m → F => A r' ≠ 0)).card =
            (Finset.univ.filter
              (fun r' : Fin m → F =>
                dotProduct (multilinearGenerator F m r') v0 ≠ 0)).card := rfl
      rw [hfilter]
      calc (Fintype.card F - 1) ^ (m + 1)
          = (Fintype.card F - 1) * (Fintype.card F - 1) ^ m := by
            rw [pow_succ']
        _ ≤ Fintype.card F * (Fintype.card F - 1) ^ m :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ Fintype.card F *
              (Finset.univ.filter
                (fun r' : Fin m → F =>
                  dotProduct (multilinearGenerator F m r') v0 ≠ 0)).card :=
            Nat.mul_le_mul_left _ (ih v0 hv0)
        _ = (Finset.univ.filter
              (fun r' : Fin m → F =>
                dotProduct (multilinearGenerator F m r') v0 ≠ 0)).card *
              Fintype.card F := by ring
    · have hterm : ∀ r' : Fin m → F, B r' ≠ 0 →
          (Finset.univ.filter (fun x : F => A r' + x * B r' ≠ 0)).card =
            Fintype.card F - 1 := by
        intro r' hB
        have hzero :
            (Finset.univ.filter (fun x : F => ¬ (A r' + x * B r' ≠ 0))) =
              {-(A r') / B r'} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
            Finset.mem_singleton]
          constructor
          · intro h
            have : x * B r' = -(A r') := by linear_combination h
            rw [eq_div_iff hB]
            linear_combination this
          · intro h
            rw [h]
            field_simp
            ring
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset F)) (fun x : F => A r' + x * B r' ≠ 0)
        rw [hzero] at hsum
        have hsum' : (Finset.univ.filter
              (fun x : F => A r' + x * B r' ≠ 0)).card + 1 = Fintype.card F := by
          simpa using hsum
        omega
      calc (Fintype.card F - 1) ^ (m + 1)
          = (Fintype.card F - 1) ^ m * (Fintype.card F - 1) := by
            rw [pow_succ]
        _ ≤ (Finset.univ.filter
              (fun r' : Fin m → F =>
                dotProduct (multilinearGenerator F m r') v1 ≠ 0)).card *
              (Fintype.card F - 1) :=
            Nat.mul_le_mul_right _ (ih v1 hv1)
        _ = ∑ r' ∈ Finset.univ.filter
              (fun r' : Fin m → F =>
                dotProduct (multilinearGenerator F m r') v1 ≠ 0),
              (Fintype.card F - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ r' ∈ Finset.univ.filter
              (fun r' : Fin m → F =>
                dotProduct (multilinearGenerator F m r') v1 ≠ 0),
              (Finset.univ.filter (fun x : F => A r' + x * B r' ≠ 0)).card := by
            apply Finset.sum_congr rfl
            intro r' hr'
            rw [Finset.mem_filter] at hr'
            exact (hterm r' hr'.2).symm
        _ ≤ ∑ r' : Fin m → F,
              (Finset.univ.filter (fun x : F => A r' + x * B r' ≠ 0)).card :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun r' _ _ => Nat.zero_le _)

omit [Fintype F] [DecidableEq F] [SampleableType F] in
/-- The full monomial coordinate: the dot product against this vector is the
product of all seed coordinates. -/
lemma dot_single_full (m : ℕ) (r : Fin m → F) :
    dotProduct (multilinearGenerator F m r)
        ((Pi.single ((multilinearBinaryIndex m).symm (fun _ => 1)) (1 : F)) : Fin (2 ^ m) → F) =
      ∏ j, r j := by
  classical
  rw [dotProduct, Finset.sum_eq_single ((multilinearBinaryIndex m).symm (fun _ => 1))]
  · rw [multilinearGenerator_eq_prod]
    simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

omit [Fintype F] [DecidableEq F] [SampleableType F] in
lemma single_full_ne_zero (m : ℕ) :
    ((Pi.single ((multilinearBinaryIndex m).symm (fun _ => 1)) (1 : F)) : Fin (2 ^ m) → F) ≠ 0 := by
  classical
  intro h
  have := congrFun h ((multilinearBinaryIndex m).symm (fun _ => 1))
  simp at this

omit [SampleableType F] in
/-- Exactly `(q - 1) ^ m` seeds have all coordinates nonzero. -/
lemma card_all_nonzero (m : ℕ) :
    (Finset.univ.filter (fun r : Fin m → F => ∀ j, r j ≠ 0)).card =
      (Fintype.card F - 1) ^ m := by
  classical
  have hset : (Finset.univ.filter (fun r : Fin m → F => ∀ j, r j ≠ 0)) =
      Fintype.piFinset (fun _ : Fin m => Finset.univ \ {0}) := by
    ext r
    simp [Fintype.mem_piFinset]
  rw [hset, Fintype.card_piFinset, Finset.prod_const]
  congr 1
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  · simp

/-- The zero probability of any fixed vector is its zero-seed count over
`q ^ m`. -/
lemma prob_eq_card_div (m : ℕ) (v : Fin (2 ^ m) → F) :
    Pr{let r ← $ᵗ (Fin m → F)}[dotProduct (multilinearGenerator F m r) v = 0] =
      ((Finset.univ.filter
        (fun r : Fin m → F => dotProduct (multilinearGenerator F m r) v = 0)).card :
        ENNReal) / (Fintype.card F) ^ m := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  congr 1
  simp [Fintype.card_pi]

omit [DecidableEq F] [SampleableType F] in
/-- The exact bound as a real number is the zero-seed fraction at the
full monomial. -/
lemma bound_eq (m : ℕ) :
    1 - (1 - 1 / (Fintype.card F : ℝ)) ^ m =
      ((Fintype.card F ^ m - (Fintype.card F - 1) ^ m : ℕ) : ℝ) /
        (Fintype.card F : ℝ) ^ m := by
  have hq : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hle : (Fintype.card F - 1) ^ m ≤ Fintype.card F ^ m :=
    Nat.pow_le_pow_left (by omega) m
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  rw [Nat.cast_sub hle]
  push_cast only [Nat.cast_pow]
  rw [Nat.cast_sub hq1]
  push_cast
  have h1 : (1 : ℝ) - 1 / (Fintype.card F : ℝ) =
      ((Fintype.card F : ℝ) - 1) / Fintype.card F := by
    field_simp
  rw [h1, div_pow]
  field_simp

/-- Every nonzero vector vanishes with probability at most the exact bound. -/
lemma prob_le_bound (m : ℕ) (v : Fin (2 ^ m) → F) (hv : v ≠ 0) :
    Pr{let r ← $ᵗ (Fin m → F)}[dotProduct (multilinearGenerator F m r) v = 0] ≤
      ENNReal.ofReal (1 - (1 - 1 / (Fintype.card F : ℝ)) ^ m) := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hzeros :
      (Finset.univ.filter
        (fun r : Fin m → F => dotProduct (multilinearGenerator F m r) v = 0)).card ≤
        Fintype.card F ^ m - (Fintype.card F - 1) ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → F)))
      (fun r : Fin m → F => dotProduct (multilinearGenerator F m r) v ≠ 0)
    have hfilter :
        (Finset.univ.filter
          (fun r : Fin m → F =>
            ¬ dotProduct (multilinearGenerator F m r) v ≠ 0)) =
          Finset.univ.filter
            (fun r : Fin m → F => dotProduct (multilinearGenerator F m r) v = 0) := by
      ext r
      simp
    rw [hfilter] at hsum
    have htotal : (Finset.univ : Finset (Fin m → F)).card = Fintype.card F ^ m := by
      simp [Fintype.card_pi]
    rw [htotal] at hsum
    have hge := card_nonzero_ge m v hv
    omega
  rw [prob_eq_card_div, bound_eq, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hq.le, ENNReal.ofReal_natCast]
  exact ENNReal.div_le_div_right (by exact_mod_cast hzeros) _

/-- The full monomial attains the exact bound. -/
lemma prob_single_full (m : ℕ) :
    Pr{let r ← $ᵗ (Fin m → F)}[
        dotProduct (multilinearGenerator F m r)
          ((Pi.single ((multilinearBinaryIndex m).symm (fun _ => 1)) (1 : F)) :
            Fin (2 ^ m) → F) = 0] =
      ENNReal.ofReal (1 - (1 - 1 / (Fintype.card F : ℝ)) ^ m) := by
  classical
  have hq : (0 : ℝ) < Fintype.card F := by
    exact_mod_cast Fintype.card_pos
  have hzeros :
      (Finset.univ.filter
        (fun r : Fin m → F =>
          dotProduct (multilinearGenerator F m r)
            ((Pi.single ((multilinearBinaryIndex m).symm (fun _ => 1)) (1 : F)) :
              Fin (2 ^ m) → F) = 0)).card =
        Fintype.card F ^ m - (Fintype.card F - 1) ^ m := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m → F)))
      (fun r : Fin m → F => ∀ j, r j ≠ 0)
    rw [card_all_nonzero] at hsum
    have hfilter :
        (Finset.univ.filter (fun r : Fin m → F => ¬ ∀ j, r j ≠ 0)) =
          Finset.univ.filter
            (fun r : Fin m → F =>
              dotProduct (multilinearGenerator F m r)
                ((Pi.single ((multilinearBinaryIndex m).symm (fun _ => 1)) (1 : F)) :
                  Fin (2 ^ m) → F) = 0) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dot_single_full]
      simp [Finset.prod_eq_zero_iff]
    rw [hfilter] at hsum
    have htotal : (Finset.univ : Finset (Fin m → F)).card = Fintype.card F ^ m := by
      simp [Fintype.card_pi]
    rw [htotal] at hsum
    omega
  rw [prob_eq_card_div, hzeros, bound_eq,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow hq.le]
  simp

/-- The least zero-evasion error of the multilinear generator over a finite
field with `q` elements, in `m` variables, is exactly `1 - (1 - 1 / q) ^ m`,
attained at the full monomial. -/
theorem result (m : ℕ) (ε : I) :
    (IsZeroEvadingGenerator (multilinearGenerator F m) ε ↔
      (1 - (1 - 1 / (Fintype.card F : ℝ)) ^ m ≤ (ε : ℝ))) := by
  constructor
  · intro hG
    have hle := hG.prob_le
      ((Pi.single ((multilinearBinaryIndex m).symm (fun _ => 1)) (1 : F)) :
        Fin (2 ^ m) → F) (single_full_ne_zero m)
    rw [prob_single_full] at hle
    exact (ENNReal.ofReal_le_ofReal_iff ε.2.1).mp hle
  · intro hε
    unfold IsZeroEvadingGenerator
    apply sSup_le
    rintro y ⟨v, hv, rfl⟩
    exact (prob_le_bound m v hv).trans (ENNReal.ofReal_le_ofReal hε)

end MultilinearZeroEvadingExact

