import VCVio.OracleComp.Constructions.FirstSuccess.Measure
import Mathlib.Algebra.BigOperators.Fin

/- Gate57: exact heterogeneous first-success law for pinned `indexed`.
   Prior art disclosed: pinned Measure.lean proves the homogeneous `runWith`
   laws; the indexed heterogeneous joint law below is the new content. -/

open VCVio.Algorithms.FirstSuccess ENNReal

namespace Gate57

variable {m : Type → Type} [Monad m] [LawfulMonad m] {R α : Type}

/-- Mass of a predicate event on a computation (proof-internal abbreviation). -/
noncomputable def eventMass (runtime : ProbCompRuntime m) (P : Result R α → Prop)
    (comp : m (Result R α)) : ℝ≥0∞ :=
  runtime.evalDist ((fun r => P r) <$> comp) {True}

/-- One indexed step for an event whose immediate-success value is constant
    and whose tail predicate shifts after a failed draw. -/
theorem eventMass_indexed_succ (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (n : ℕ)
    (sample : Fin (n + 1) → m R) (P Q : Result R α → Prop) [DecidablePred P]
    (c : ℝ≥0∞)
    (hI : ∀ (draw : R) (value : α), accept draw = some value →
      (if P (.success value 1 [draw]) then (1 : ℝ≥0∞) else 0) = c)
    (hT : ∀ (draw : R) (result : Result R α), accept draw = none →
      (P (result.prepend draw) ↔ Q result)) :
    eventMass runtime P (indexed accept (n + 1) sample) =
      c * successMass runtime (sample 0) accept +
        failureMass runtime (sample 0) accept *
          eventMass runtime Q (indexed accept n (fun i => sample i.succ)) := by
  classical
  let : MeasurableSpace R := ⊤
  let : MeasurableSpace (Result R α) := ⊤
  unfold eventMass
  simp only [indexed]
  rw [laws.bind_eq]
  have hpoint (draw : R) :
      runtime.evalDist ((fun r => P r) <$>
        match accept draw with
        | some value => pure (.success value 1 [draw])
        | none => indexed accept n (fun i => sample i.succ) >>=
            fun result => pure (result.prepend draw)) {True} =
        if (accept draw).isNone then
          eventMass runtime Q (indexed accept n (fun i => sample i.succ))
        else c := by
    cases h : accept draw with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      have hfun : (fun r => P (r.prepend draw)) = fun r => Q r :=
        funext fun r => propext (hT draw r h)
      simp [eventMass, hfun]
    | some value =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      rw [runtime.evalDist_map (fun r => P r) Measurable.of_discrete, laws.pure_eq]
      rw [MeasureTheory.Measure.map_apply Measurable.of_discrete
        (MeasurableSet.singleton True)]
      by_cases hP : P (.success value 1 [draw]) <;>
        · have hc := hI draw value h
          simp [hP] at hc ⊢
          exact hc
  trans ∫⁻ draw, if (accept draw).isNone then
      eventMass runtime Q (indexed accept n (fun i => sample i.succ)) else c
      ∂runtime.evalDist (sample 0)
  · exact MeasureTheory.lintegral_congr fun draw => hpoint draw
  let st : Set R := (fun draw => (accept draw).isNone) ⁻¹' {true}
  let sf : Set R := (fun draw => (accept draw).isNone) ⁻¹' {false}
  have hsucc : runtime.evalDist (sample 0) sf = successMass runtime (sample 0) accept := by
    rw [successMass, failureIndicatorDist,
      runtime.evalDist_map (fun draw => (accept draw).isNone) Measurable.of_discrete,
      MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton false)]
  have hfail : runtime.evalDist (sample 0) st = failureMass runtime (sample 0) accept := by
    rw [failureMass, failureIndicatorDist,
      runtime.evalDist_map (fun draw => (accept draw).isNone) Measurable.of_discrete,
      MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton true)]
  calc (∫⁻ draw, if (accept draw).isNone then
        eventMass runtime Q (indexed accept n (fun i => sample i.succ)) else c
        ∂runtime.evalDist (sample 0))
      = ∫⁻ draw, sf.indicator (fun _ => c) draw +
          st.indicator (fun _ =>
            eventMass runtime Q (indexed accept n (fun i => sample i.succ))) draw
          ∂runtime.evalDist (sample 0) :=
        MeasureTheory.lintegral_congr fun draw => by
          cases h : accept draw <;> simp [st, sf, h]
    _ = (∫⁻ draw, sf.indicator (fun _ => c) draw ∂runtime.evalDist (sample 0)) +
          ∫⁻ draw, st.indicator (fun _ =>
            eventMass runtime Q (indexed accept n (fun i => sample i.succ))) draw
            ∂runtime.evalDist (sample 0) := by
        rw [MeasureTheory.lintegral_add_left
          (measurable_const.indicator MeasurableSet.of_discrete)]
    _ = c * successMass runtime (sample 0) accept +
          failureMass runtime (sample 0) accept *
            eventMass runtime Q (indexed accept n (fun i => sample i.succ)) := by
        rw [MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
          MeasureTheory.lintegral_indicator_const MeasurableSet.of_discrete,
          hsucc, hfail,
          mul_comm (eventMass runtime Q (indexed accept n (fun i => sample i.succ)))
            (failureMass runtime (sample 0) accept)]

/-- Exhaustion mass multiplies by the first-draw failure mass. -/
theorem failureMass_indexed_succ (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (n : ℕ)
    (sample : Fin (n + 1) → m R) :
    failureMass runtime (indexed accept (n + 1) sample) Result.output =
      failureMass runtime (sample 0) accept *
        failureMass runtime (indexed accept n (fun i => sample i.succ))
          Result.output := by
  have h := eventMass_indexed_succ runtime laws accept n sample
    (fun r => r.output = none) (fun r => r.output = none) 0
    (by intro draw value _; simp [Result.output])
    (by intro draw result _; simp)
  simpa [eventMass, failureMass_eq_probability] using h

/-- Success mass is immediate success plus failure-then-tail success. -/
theorem successMass_indexed_succ (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (n : ℕ)
    (sample : Fin (n + 1) → m R) :
    successMass runtime (indexed accept (n + 1) sample) Result.output =
      successMass runtime (sample 0) accept +
        failureMass runtime (sample 0) accept *
          successMass runtime (indexed accept n (fun i => sample i.succ))
            Result.output := by
  have h := eventMass_indexed_succ runtime laws accept n sample
    (fun r => r.output.isNone = false) (fun r => r.output.isNone = false) 1
    (by intro draw value _; simp [Result.output])
    (by intro draw result _; simp)
  simpa [eventMass, successMass_eq_probability] using h

omit [LawfulMonad m] in
/-- The impossible event has zero mass. -/
theorem eventMass_false (runtime : ProbCompRuntime m) (comp : m (Result R α)) :
    eventMass runtime (fun _ => False) comp = 0 := by
  let : MeasurableSpace (Result R α) := ⊤
  unfold eventMass
  rw [runtime.evalDist_map (fun _ : Result R α => False) Measurable.of_discrete,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton True)]
  simp

/-- Attempt zero never occurs in an indexed search. -/
theorem attemptZeroMass_indexed (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) :
    ∀ (B : ℕ) (sample : Fin B → m R),
      eventMass runtime (fun r => r.attempt? = some 0) (indexed accept B sample) = 0
  | 0, _ => by
      let : MeasurableSpace (Result R α) := ⊤
      unfold eventMass
      simp only [indexed, map_pure]
      rw [laws.pure_eq]
      simp [Result.attempt?]
  | n + 1, sample => by
      have h := eventMass_indexed_succ runtime laws accept n sample
        (fun r => r.attempt? = some 0) (fun _ => False) 0
        (by intro draw value _; simp [Result.attempt?])
        (by intro draw result _
            cases result <;> simp [Result.attempt?, Result.prepend])
      simpa [eventMass_false] using h

/-- Success on the first attempt is exactly first-draw success. -/
theorem attemptOneMass_indexed_succ (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (n : ℕ)
    (sample : Fin (n + 1) → m R) :
    eventMass runtime (fun r => r.attempt? = some 1)
        (indexed accept (n + 1) sample) =
      successMass runtime (sample 0) accept := by
  have h := eventMass_indexed_succ runtime laws accept n sample
    (fun r => r.attempt? = some 1) (fun r => r.attempt? = some 0) 1
    (by intro draw value _; simp [Result.attempt?])
    (by intro draw result _
        cases result with
        | success value attempt draws =>
          simp only [Result.prepend, Result.attempt?, Option.some.injEq]
          constructor <;> intro h <;> omega
        | exhausted draws => simp [Result.attempt?, Result.prepend])
  simpa [attemptZeroMass_indexed runtime laws] using h

/-- Success on attempt `k + 2` is first-draw failure, then tail attempt `k + 1`. -/
theorem attemptMass_indexed_succ (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (n k : ℕ)
    (sample : Fin (n + 1) → m R) :
    eventMass runtime (fun r => r.attempt? = some (k + 2))
        (indexed accept (n + 1) sample) =
      failureMass runtime (sample 0) accept *
        eventMass runtime (fun r => r.attempt? = some (k + 1))
          (indexed accept n (fun i => sample i.succ)) := by
  have h := eventMass_indexed_succ runtime laws accept n sample
    (fun r => r.attempt? = some (k + 2)) (fun r => r.attempt? = some (k + 1)) 0
    (by intro draw value _; simp [Result.attempt?])
    (by intro draw result _
        cases result with
        | success value attempt draws =>
          simp only [Result.prepend, Result.attempt?, Option.some.injEq]
          constructor <;> intro h <;> omega
        | exhausted draws => simp [Result.attempt?, Result.prepend])
  simpa using h

/-- Missing mass is missing the first draw, or failure then missing the tail. -/
theorem missingMass_indexed_succ (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (n : ℕ)
    (sample : Fin (n + 1) → m R) :
    missingMass runtime (indexed accept (n + 1) sample) =
      missingMass runtime (sample 0) +
        failureMass runtime (sample 0) accept *
          missingMass runtime (indexed accept n (fun i => sample i.succ)) := by
  have hnext := failureMass_add_missingMass_add_successMass runtime
    (indexed accept (n + 1) sample) Result.output
  have hprev := failureMass_add_missingMass_add_successMass runtime
    (indexed accept n (fun i => sample i.succ)) Result.output
  have hone := failureMass_add_missingMass_add_successMass runtime (sample 0) accept
  rw [failureMass_indexed_succ runtime laws, successMass_indexed_succ runtime laws]
    at hnext
  let common :=
    failureMass runtime (sample 0) accept *
      failureMass runtime (indexed accept n (fun i => sample i.succ)) Result.output +
    successMass runtime (sample 0) accept +
    failureMass runtime (sample 0) accept *
      successMass runtime (indexed accept n (fun i => sample i.succ)) Result.output
  have hleft : common + missingMass runtime (indexed accept (n + 1) sample) = 1 := by
    simpa [common, add_assoc, add_left_comm, add_comm] using hnext
  have hright : common + (missingMass runtime (sample 0) +
      failureMass runtime (sample 0) accept *
        missingMass runtime (indexed accept n (fun i => sample i.succ))) = 1 := by
    calc _ = failureMass runtime (sample 0) accept *
            (failureMass runtime (indexed accept n (fun i => sample i.succ))
                Result.output +
              missingMass runtime (indexed accept n (fun i => sample i.succ)) +
              successMass runtime (indexed accept n (fun i => sample i.succ))
                Result.output) +
          missingMass runtime (sample 0) + successMass runtime (sample 0) accept := by
          dsimp [common]; ring
      _ = 1 := by rw [hprev]; simpa using hone
  have hcommon_le : common ≤ 1 := (le_add_right le_rfl).trans (le_of_eq hleft)
  have hcommon_ne_top : common ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hcommon_le
  apply (ENNReal.add_left_inj hcommon_ne_top).mp
  simpa [add_comm] using hleft.trans hright.symm

/-- Product of failure masses strictly before index `k` (proof-internal). -/
noncomputable def prefixFailure (runtime : ProbCompRuntime m) (accept : R → Option α)
    {B : ℕ} (sample : Fin B → m R) (k : Fin B) : ℝ≥0∞ :=
  ∏ i : Fin k.val, failureMass runtime
    (sample (Fin.castLE (le_of_lt k.isLt) i)) accept

omit [LawfulMonad m] in
/-- Prefix products split off the first draw. -/
theorem prefixFailure_succ (runtime : ProbCompRuntime m) (accept : R → Option α)
    {n : ℕ} (sample : Fin (n + 1) → m R) (k : Fin n) :
    prefixFailure runtime accept sample k.succ =
      failureMass runtime (sample 0) accept *
        prefixFailure runtime accept (fun i => sample i.succ) k := by
  simp [prefixFailure, Fin.prod_univ_succ]

omit [LawfulMonad m] in
/-- The empty prefix product is one. -/
theorem prefixFailure_zero (runtime : ProbCompRuntime m) (accept : R → Option α)
    {n : ℕ} (sample : Fin (n + 1) → m R) :
    prefixFailure runtime accept sample 0 = 1 :=
  Finset.prod_empty

/-- Zero budget: exhaustion has unit mass. -/
theorem failureMass_indexed_zero (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (sample : Fin 0 → m R) :
    failureMass runtime (indexed accept 0 sample) Result.output = 1 := by
  let : MeasurableSpace (Result R α) := ⊤
  rw [failureMass_eq_probability]
  simp only [indexed, map_pure]
  rw [laws.pure_eq]
  simp [Result.output]

/-- Zero budget: success has zero mass. -/
theorem successMass_indexed_zero (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (sample : Fin 0 → m R) :
    successMass runtime (indexed accept 0 sample) Result.output = 0 := by
  let : MeasurableSpace (Result R α) := ⊤
  rw [successMass_eq_probability]
  simp only [indexed, map_pure]
  rw [laws.pure_eq]
  simp [Result.output]

/-- Zero budget: missing mass is zero. -/
theorem missingMass_indexed_zero (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) (sample : Fin 0 → m R) :
    missingMass runtime (indexed accept 0 sample) = 0 := by
  let : MeasurableSpace (Result R α) := ⊤
  rw [missingMass]
  simp only [indexed, map_pure]
  rw [laws.pure_eq]
  simp

/-- Heterogeneous exhaustion law. -/
theorem failureMass_indexed_eq_prod (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) :
    ∀ (B : ℕ) (sample : Fin B → m R),
      failureMass runtime (indexed accept B sample) Result.output =
        ∏ i : Fin B, failureMass runtime (sample i) accept
  | 0, sample => by
      rw [failureMass_indexed_zero runtime laws]
      simp
  | n + 1, sample => by
      rw [failureMass_indexed_succ runtime laws, Fin.prod_univ_succ,
        failureMass_indexed_eq_prod runtime laws accept n (fun i => sample i.succ)]

/-- Heterogeneous attempt law: prefix failures, then success at `k`. -/
theorem attemptMass_indexed_eq (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) :
    ∀ (k B : ℕ) (sample : Fin B → m R) (hk : k < B),
      eventMass runtime (fun r => r.attempt? = some (k + 1))
          (indexed accept B sample) =
        (∏ i : Fin k, failureMass runtime
            (sample (Fin.castLE (le_of_lt hk) i)) accept) *
          successMass runtime (sample ⟨k, hk⟩) accept
  | 0, 0, _, hk => absurd hk (Nat.not_lt_zero 0)
  | 0, _ + 1, sample, _ => by
      rw [attemptOneMass_indexed_succ runtime laws]
      simp
  | k + 1, 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, n + 1, sample, hk => by
      have hk' : k < n := by omega
      rw [show k + 1 + 1 = k + 2 from rfl, attemptMass_indexed_succ runtime laws,
        attemptMass_indexed_eq runtime laws accept k n (fun i => sample i.succ) hk',
        Fin.prod_univ_succ]
      simp only [Fin.castLE_zero]
      rw [mul_assoc]
      congr 1

/-- Heterogeneous success law as a prefix-failure sum. -/
theorem successMass_indexed_eq_sum (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) :
    ∀ (B : ℕ) (sample : Fin B → m R),
      successMass runtime (indexed accept B sample) Result.output =
        ∑ k : Fin B, prefixFailure runtime accept sample k *
          successMass runtime (sample k) accept
  | 0, sample => by
      rw [successMass_indexed_zero runtime laws]
      simp
  | n + 1, sample => by
      rw [successMass_indexed_succ runtime laws,
        successMass_indexed_eq_sum runtime laws accept n (fun i => sample i.succ),
        Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · rw [prefixFailure_zero, one_mul]
      · apply Finset.sum_congr rfl
        intro k _
        rw [prefixFailure_succ]
        ring

/-- Heterogeneous missing-mass law as a prefix-failure sum. -/
theorem missingMass_indexed_eq_sum (runtime : ProbCompRuntime m)
    (laws : runtime.SamplingLaws) (accept : R → Option α) :
    ∀ (B : ℕ) (sample : Fin B → m R),
      missingMass runtime (indexed accept B sample) =
        ∑ k : Fin B, prefixFailure runtime accept sample k *
          missingMass runtime (sample k)
  | 0, sample => by
      rw [missingMass_indexed_zero runtime laws]
      simp
  | n + 1, sample => by
      rw [missingMass_indexed_succ runtime laws,
        missingMass_indexed_eq_sum runtime laws accept n (fun i => sample i.succ),
        Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · rw [prefixFailure_zero, one_mul]
      · apply Finset.sum_congr rfl
        intro k _
        rw [prefixFailure_succ]
        ring

/-- Exact heterogeneous first-success law for the pinned indexed search:
    exhaustion, every successful attempt, total success and missing mass,
    for arbitrary per-index samplers and every budget. -/
theorem result (runtime : ProbCompRuntime m) (laws : runtime.SamplingLaws)
    (accept : R → Option α) :
    ∀ (B : ℕ) (sample : Fin B → m R),
      failureMass runtime (indexed accept B sample) Result.output =
          ∏ i : Fin B, failureMass runtime (sample i) accept ∧
        (∀ (k : ℕ) (hk : k < B),
          runtime.evalDist
              ((fun r => r.attempt? = some (k + 1)) <$>
                indexed accept B sample) {True} =
            (∏ i : Fin k, failureMass runtime
                (sample (Fin.castLE (le_of_lt hk) i)) accept) *
              successMass runtime (sample ⟨k, hk⟩) accept) ∧
        successMass runtime (indexed accept B sample) Result.output =
          ∑ k : Fin B,
            (∏ i : Fin k.val, failureMass runtime
                (sample (Fin.castLE (le_of_lt k.isLt) i)) accept) *
              successMass runtime (sample k) accept ∧
        missingMass runtime (indexed accept B sample) =
          ∑ k : Fin B,
            (∏ i : Fin k.val, failureMass runtime
                (sample (Fin.castLE (le_of_lt k.isLt) i)) accept) *
              missingMass runtime (sample k) := by
  intro B sample
  exact ⟨failureMass_indexed_eq_prod runtime laws accept B sample,
    fun k hk => attemptMass_indexed_eq runtime laws accept k B sample hk,
    successMass_indexed_eq_sum runtime laws accept B sample,
    missingMass_indexed_eq_sum runtime laws accept B sample⟩

end Gate57
