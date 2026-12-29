import VCVio.CryptoFoundations.FiatShamir.Sigma
import VCVio.OracleComp.EvalDist.Measure

/-!
# Fiat-Shamir repeated-signing cache-collision covariance

Two sequential honest sign-then-verify runs of the same message under one
`FiatShamir.runtimeWithCache` cache. Signings whose commitments collide
share one cached challenge, so the joint acceptance probability is a
block product over commitment collisions, not the product of the
one-signing marginals; at the empty cache the defect is exactly a
fiber covariance over the shared challenge. A concrete instance has
joint acceptance `1/2` against marginals `1/2`, while programming the
cache attains `1` for both, removing the covariance.
-/

namespace FiatShamirMultiQuery

open OracleComp OracleSpec Finset
open scoped ENNReal

/-- Witness instance: constant commitment and private state, response
constant, verification accepts exactly the challenge `true`. -/
def witSigma : SigmaProtocol ProbComp Unit Unit Unit Unit Bool Unit
    (fun _ _ => true) where
  commit _ _ := pure ((), ())
  respond _ _ _ _ := pure ()
  verify _ _ r _ := r
  sim _ := pure ()
  extract _ _ _ _ := pure ()

section Reduction
variable {Stmt Wit Commit PrvState Chal Resp M : Type} {rel : Stmt → Wit → Bool}
  [SampleableType Chal]
  (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (pk : Stmt) (sk : Wit) (msg : M)

open scoped Classical in
lemma acc_eq (cache : (M × Commit →ₒ Chal).QueryCache) :
    (FiatShamir.runtimeWithCache M cache).evalDist
        (do let sig ← (FiatShamir.inROM σ hr M).sign pk sk msg
            (FiatShamir.inROM σ hr M).verify pk msg sig) {true}
      = 𝒟[do
          let (c, e) ← σ.commit pk sk
          let r ← (cache (msg, c)).elim ($ᵗ Chal) pure
          let s ← σ.respond pk sk e r
          pure (σ.verify pk c r s)] {true} := by
  rw [FiatShamir.runtimeWithCache_evalDist]
  dsimp only [FiatShamir.inROM, FiatShamir]
  simp only [simulateQ_bind, simulateQ_pure]
  have hpeel : ∀ {α β : Type} (oa : ProbComp α)
      (rest : α → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp β)
      (s : (M × Commit →ₒ Chal).QueryCache),
      (simulateQ (M × Commit →ₒ Chal).romImpl (monadLift oa) >>= rest).run' s =
        oa >>= fun x => (rest x).run' s :=
    fun oa rest s => roSim.run'_liftM_bind
      (randomOracle : QueryImpl (M × Commit →ₒ Chal)
        (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) oa rest s
  have hSimQuery : ∀ (q : M × Commit),
      simulateQ (M × Commit →ₒ Chal).romImpl (HasQuery.query q) =
        randomOracle q :=
    roSim.simulateQ_HasQuery_query randomOracle
  simp only [monad_norm]
  rw [hpeel]
  apply congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
  apply congrArg (fun oa : ProbComp Bool => 𝒟[oa])
  apply congrArg (fun f => σ.commit pk sk >>= f)
  funext x
  rcases x with ⟨c, e⟩
  simp_rw [hSimQuery]
  have hro : ∀ (q : M × Commit)
      (rest : Chal → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp Bool)
      (s : (M × Commit →ₒ Chal).QueryCache),
      ((randomOracle : QueryImpl (M × Commit →ₒ Chal)
          (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) q >>= rest).run' s =
        (s q).elim ($ᵗ Chal >>= fun r => (rest r).run' (s.cacheQuery q r))
          (fun r => (rest r).run' s) := by
    intro q rest s
    cases hq : s q with
    | none =>
      rw [StateT.run'_bind']
      simp [randomOracle, QueryImpl.withCaching_apply, uniformSampleImpl, hq]
    | some r =>
      rw [StateT.run'_bind']
      simp [randomOracle, QueryImpl.withCaching_apply, hq]
  rw [hro]
  cases hq : cache (msg, c) with
  | none =>
    simp only [Option.elim_none]
    apply congrArg (fun f => $ᵗ Chal >>= f)
    funext r
    rw [hpeel]
    apply congrArg (fun f => σ.respond pk sk e r >>= f)
    funext s
    rw [hro]
    simp [QueryCache.cacheQuery_self]
  | some r0 =>
    simp only [Option.elim_some, pure_bind]
    rw [hpeel]
    apply congrArg (fun f => σ.respond pk sk e r0 >>= f)
    funext s
    rw [hro, hq]
    simp

end Reduction

section Formula
variable {Stmt Wit Commit PrvState Chal Resp M : Type} {rel : Stmt → Wit → Bool}
  [Fintype Commit] [Fintype PrvState] [Fintype Chal] [SampleableType Chal]
  (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (pk : Stmt) (sk : Wit) (msg : M)

omit [Fintype Commit] [Fintype PrvState] in
lemma inner_eq (c : Commit) (e : PrvState) (o : Option Chal) :
    Pr{let b ← (o.elim ($ᵗ Chal) pure >>= fun r =>
        σ.respond pk sk e r >>= fun s => pure (σ.verify pk c r s))}[b = true]
      = o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
          ∑ r, Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true])
        (fun r => Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true]) := by
  letI : MeasurableSpace Chal := ⊤
  letI : MeasurableSpace Resp := ⊤
  have hresp : ∀ r : Chal,
      Pr{let b ← (σ.respond pk sk e r >>= fun s =>
          pure (σ.verify pk c r s))}[b = true]
        = Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true] := by
    intro r
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
      evalDist_bind_of_discrete, MeasureTheory.Measure.bind_apply]
    · have hfun : (fun s => 𝒟[(pure (σ.verify pk c r s) : ProbComp Bool)]
            {x | x = true})
          = {x | σ.verify pk c r x = true}.indicator (fun _ => 1) := by
        funext s
        by_cases hs : σ.verify pk c r s = true <;> simp [hs, Set.indicator]
      rw [hfun, MeasureTheory.lintegral_indicator_const]
      · simp
      · exact MeasurableSet.of_discrete
    · exact measurableSet_singleton true
    · exact Measurable.aemeasurable Measurable.of_discrete
  cases o with
  | none =>
    simp only [Option.elim_none]
    rw [prEvent_bind_eq_lintegral_of_discrete, MeasureTheory.lintegral_fintype]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [hresp r, SampleableType.evalDist_uniformSample_singleton]
    ring
  | some r =>
    simp only [Option.elim_some, pure_bind]
    exact hresp r


lemma formula (cache : (M × Commit →ₒ Chal).QueryCache) :
    𝒟[do
        let (c, e) ← σ.commit pk sk
        let r ← (cache (msg, c)).elim ($ᵗ Chal) pure
        let s ← σ.respond pk sk e r
        pure (σ.verify pk c r s)] {true}
      = ∑ c, ∑ e, Pr{let x ← σ.commit pk sk}[x = (c, e)] *
          (cache (msg, c)).elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
            ∑ r, Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true])
          (fun r => Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true]) := by
  letI : MeasurableSpace Commit := ⊤
  letI : MeasurableSpace PrvState := ⊤
  letI : MeasurableSpace Chal := ⊤
  letI : MeasurableSpace Resp := ⊤
  have hL : 𝒟[do
        let (c, e) ← σ.commit pk sk
        let r ← (cache (msg, c)).elim ($ᵗ Chal) pure
        let s ← σ.respond pk sk e r
        pure (σ.verify pk c r s)] {true}
      = Pr{let b ← (σ.commit pk sk >>= fun x =>
          (cache (msg, x.1)).elim ($ᵗ Chal) pure >>= fun r =>
            σ.respond pk sk x.2 r >>= fun s => pure (σ.verify pk x.1 r s))}[b = true] := by
    rw [prEvent_eq_evalDist_of_discrete]
    congr 2
  rw [hL, prEvent_bind_eq_lintegral_of_discrete, MeasureTheory.lintegral_fintype,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  rw [inner_eq σ pk sk c e (cache (msg, c)), mul_comm,
    prEvent_eq_evalDist_of_discrete]
  congr 2

end Formula

section Peel
variable {Stmt Wit Commit PrvState Chal Resp M : Type} {rel : Stmt → Wit → Bool}
  [SampleableType Chal]
  (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (pk : Stmt) (sk : Wit) (msg : M)

open scoped Classical in
lemma peel (cache : (M × Commit →ₒ Chal).QueryCache)
    (rest : Bool → OracleComp (unifSpec + (M × Commit →ₒ Chal)) Bool) :
    (FiatShamir.runtimeWithCache M cache).evalDist
        (do let sig ← (FiatShamir.inROM σ hr M).sign pk sk msg
            let b ← (FiatShamir.inROM σ hr M).verify pk msg sig
            rest b)
      = 𝒟[do
          let (c, e) ← σ.commit pk sk
          let r ← (cache (msg, c)).elim ($ᵗ Chal) pure
          let s ← σ.respond pk sk e r
          (simulateQ (M × Commit →ₒ Chal).romImpl
            (rest (σ.verify pk c r s))).run' (cache.cacheQuery (msg, c) r)] := by
  rw [FiatShamir.runtimeWithCache_evalDist]
  dsimp only [FiatShamir.inROM, FiatShamir]
  simp only [simulateQ_bind, simulateQ_pure]
  have hpeel : ∀ {α β : Type} (oa : ProbComp α)
      (rest : α → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp β)
      (s : (M × Commit →ₒ Chal).QueryCache),
      (simulateQ (M × Commit →ₒ Chal).romImpl (monadLift oa) >>= rest).run' s =
        oa >>= fun x => (rest x).run' s :=
    fun oa rest s => roSim.run'_liftM_bind
      (randomOracle : QueryImpl (M × Commit →ₒ Chal)
        (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) oa rest s
  have hSimQuery : ∀ (q : M × Commit),
      simulateQ (M × Commit →ₒ Chal).romImpl (HasQuery.query q) =
        randomOracle q :=
    roSim.simulateQ_HasQuery_query randomOracle
  have hro : ∀ (q : M × Commit)
      (rest : Chal → StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp Bool)
      (s : (M × Commit →ₒ Chal).QueryCache),
      ((randomOracle : QueryImpl (M × Commit →ₒ Chal)
          (StateT ((M × Commit →ₒ Chal).QueryCache) ProbComp)) q >>= rest).run' s =
        (s q).elim ($ᵗ Chal >>= fun r => (rest r).run' (s.cacheQuery q r))
          (fun r => (rest r).run' s) := by
    intro q rest s
    cases hq : s q with
    | none =>
      rw [StateT.run'_bind']
      simp [randomOracle, QueryImpl.withCaching_apply, uniformSampleImpl, hq]
    | some r =>
      rw [StateT.run'_bind']
      simp [randomOracle, QueryImpl.withCaching_apply, hq]
  simp only [monad_norm]
  rw [hpeel]
  apply congrArg (fun oa : ProbComp Bool => 𝒟[oa])
  apply congrArg (fun f => σ.commit pk sk >>= f)
  funext x
  rcases x with ⟨c, e⟩
  simp_rw [hSimQuery]
  rw [hro]
  cases hq : cache (msg, c) with
  | none =>
    simp only [Option.elim_none]
    apply congrArg (fun f => $ᵗ Chal >>= f)
    funext r
    rw [hpeel]
    apply congrArg (fun f => σ.respond pk sk e r >>= f)
    funext s
    rw [hro]
    simp [QueryCache.cacheQuery_self]
  | some r₀ =>
    simp only [Option.elim_some, pure_bind]
    rw [hpeel]
    apply congrArg (fun f => σ.respond pk sk e r₀ >>= f)
    funext s
    rw [hro, hq]
    simp only [Option.elim_some, pure_bind]
    have hcache : cache.cacheQuery (msg, c) r₀ = cache := by
      apply QueryCache.ext
      intro q
      by_cases h : q = (msg, c)
      · subst h
        simp [hq]
      · simp [QueryCache.cacheQuery_of_ne _ _ h]
    rw [hcache]

end Peel


lemma prob_bind {α : Type} [Fintype α] (oa : ProbComp α) (f : α → ProbComp Bool) :
    Pr{let b ← (oa >>= f)}[b = true]
      = ∑ x, Pr{let y ← oa}[y = x] * Pr{let b ← f x}[b = true] := by
  letI : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, MeasureTheory.lintegral_fintype]
  apply Finset.sum_congr rfl
  intro x _
  rw [mul_comm, prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete]
  congr 2

lemma prob_pure_bool (b : Bool) :
    Pr{let x ← (pure b : ProbComp Bool)}[x = true] = if b = true then 1 else 0 := by
  cases b <;> simp

section Formula2
variable {Stmt Wit Commit PrvState Chal Resp M : Type} {rel : Stmt → Wit → Bool}
  [Fintype Commit] [Fintype PrvState] [Fintype Chal] [Fintype Resp]
  [SampleableType Chal] [DecidableEq Chal]
  (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (pk : Stmt) (sk : Wit) (msg : M)

lemma choice_prob (o : Option Chal) (r : Chal) :
    Pr{let y ← o.elim ($ᵗ Chal) pure}[y = r]
      = o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹) (fun r₀ => if r₀ = r then 1 else 0) := by
  cases o with
  | none =>
    simp only [Option.elim_none]
    letI : MeasurableSpace Chal := ⊤
    rw [prEvent_eq_evalDist_of_discrete]
    have hset : {x : Chal | x = r} = {r} := by
      ext x
      simp [eq_comm]
    rw [hset, SampleableType.evalDist_uniformSample_singleton]
  | some r₀ =>
    simp only [Option.elim_some]
    by_cases h : r₀ = r
    · subst h
      simp
    · simp [h, Ne.symm h]

lemma inner_and (b₁ : Bool) (c : Commit) (e : PrvState) (o : Option Chal) :
    Pr{let b ← (o.elim ($ᵗ Chal) pure >>= fun r =>
        σ.respond pk sk e r >>= fun s => pure (b₁ && σ.verify pk c r s))}[b = true]
      = if b₁ then o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
            ∑ r, Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true])
          (fun r => Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true])
        else 0 := by
  cases b₁ with
  | false =>
    simp only [Bool.false_and]
    rw [prob_bind]
    apply Finset.sum_eq_zero
    intro r _
    rw [prob_bind]
    simp [prob_pure_bool]
  | true =>
    simp only [ite_true]
    exact inner_eq σ pk sk c e o

lemma commit_and (b₁ : Bool) (o : Commit → Option Chal) :
    Pr{let b ← (σ.commit pk sk >>= fun x =>
        (o x.1).elim ($ᵗ Chal) pure >>= fun r =>
          σ.respond pk sk x.2 r >>= fun s =>
            pure (b₁ && σ.verify pk x.1 r s))}[b = true]
      = if b₁ then ∑ c₂, ∑ e₂, Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)] *
            (o c₂).elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
              ∑ r, Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
            (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
        else 0 := by
  rw [prob_bind, Fintype.sum_prod_type]
  cases b₁ with
  | false =>
    simp only [ite_false]
    apply Finset.sum_eq_zero
    intro c₂ _
    apply Finset.sum_eq_zero
    intro e₂ _
    rw [inner_and σ pk sk false c₂ e₂ (o c₂)]
    simp
  | true =>
    simp only [ite_true]
    apply Finset.sum_congr rfl
    intro c₂ _
    apply Finset.sum_congr rfl
    intro e₂ _
    rw [inner_and σ pk sk true c₂ e₂ (o c₂)]
    simp



lemma sum_choice_mul (o : Option Chal) (f : Chal → ℝ≥0∞) :
    (∑ r, o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹)
        (fun r₀ => if r₀ = r then 1 else 0) * f r)
      = o.elim (∑ r, (Fintype.card Chal : ℝ≥0∞)⁻¹ * f r) f := by
  cases o with
  | none =>
    simp only [Option.elim_none]
  | some r₀ =>
    simp only [Option.elim_some]
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp

open scoped Classical in
lemma formula2 (cache : (M × Commit →ₒ Chal).QueryCache) :
    (FiatShamir.runtimeWithCache M cache).evalDist
        (do let sig₁ ← (FiatShamir.inROM σ hr M).sign pk sk msg
            let b₁ ← (FiatShamir.inROM σ hr M).verify pk msg sig₁
            let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
            let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
            pure (b₁ && b₂)) {true}
      = ∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂,
          Pr{let x ← σ.commit pk sk}[x = (c₁, e₁)] *
          Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)] *
          (if c₁ = c₂ then
            (cache (msg, c₁)).elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
              ∑ r, Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c₁ r s = true] *
                    Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₁ r s = true])
              (fun r => Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c₁ r s = true] *
                    Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₁ r s = true])
          else
            (cache (msg, c₁)).elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
              ∑ r, Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c₁ r s = true])
              (fun r => Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c₁ r s = true]) *
            (cache (msg, c₂)).elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
              ∑ r, Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
              (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])) := by
  classical
  have hPr : ∀ oa : ProbComp Bool, 𝒟[oa] {true} = Pr{let b ← oa}[b = true] := by
    intro oa
    rw [← prEvent_eq_evalDist_of_discrete]
    congr 1
  have hinner : ∀ (c₁ : Commit) (r₁ : Chal) (s₁ : Resp),
      Pr{let b ← (simulateQ (M × Commit →ₒ Chal).romImpl
          (do let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
              let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
              pure (σ.verify pk c₁ r₁ s₁ && b₂))).run'
          (cache.cacheQuery (msg, c₁) r₁)}[b = true]
        = if σ.verify pk c₁ r₁ s₁ then
            ∑ c₂, ∑ e₂, Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)] *
              ((cache.cacheQuery (msg, c₁) r₁) (msg, c₂)).elim
                ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
                  ∑ r, Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
                (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
          else 0 := by
    intro c₁ r₁ s₁
    rw [← hPr]
    calc 𝒟[(simulateQ (M × Commit →ₒ Chal).romImpl
            (do let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
                let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
                pure (σ.verify pk c₁ r₁ s₁ && b₂))).run'
            (cache.cacheQuery (msg, c₁) r₁)] {true}
        = (FiatShamir.runtimeWithCache M (cache.cacheQuery (msg, c₁) r₁)).evalDist
            (do let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
                let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
                pure (σ.verify pk c₁ r₁ s₁ && b₂)) {true} :=
          congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
            (FiatShamir.runtimeWithCache_evalDist M (cache.cacheQuery (msg, c₁) r₁)
              (do let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
                  let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
                  pure (σ.verify pk c₁ r₁ s₁ && b₂))).symm
      _ = 𝒟[do
            let (c, e) ← σ.commit pk sk
            let r ← ((cache.cacheQuery (msg, c₁) r₁) (msg, c)).elim ($ᵗ Chal) pure
            let s ← σ.respond pk sk e r
            (simulateQ (M × Commit →ₒ Chal).romImpl
              (pure (σ.verify pk c₁ r₁ s₁ && σ.verify pk c r s))).run'
              ((cache.cacheQuery (msg, c₁) r₁).cacheQuery (msg, c) r)] {true} :=
          congrArg (fun μ : MeasureTheory.Measure Bool => μ {true})
            (peel σ hr pk sk msg (cache.cacheQuery (msg, c₁) r₁)
              (fun b₂ => pure (σ.verify pk c₁ r₁ s₁ && b₂)))
      _ = if σ.verify pk c₁ r₁ s₁ then
            ∑ c₂, ∑ e₂, Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)] *
              ((cache.cacheQuery (msg, c₁) r₁) (msg, c₂)).elim
                ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
                  ∑ r, Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
                (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
          else 0 := by
          rw [hPr]
          simp only [simulateQ_pure, StateT.run'_pure']
          exact commit_and σ pk sk (σ.verify pk c₁ r₁ s₁)
            (fun c₂ => (cache.cacheQuery (msg, c₁) r₁) (msg, c₂))
  have hresp : ∀ (c₁ : Commit) (e₁ : PrvState) (r₁ : Chal) (F : ℝ≥0∞),
      (∑ s₁, Pr{let y ← σ.respond pk sk e₁ r₁}[y = s₁] *
          (if σ.verify pk c₁ r₁ s₁ then F else 0))
        = Pr{let s ← σ.respond pk sk e₁ r₁}[σ.verify pk c₁ r₁ s = true] * F := by
    intro c₁ e₁ r₁ F
    have ha : Pr{let s ← σ.respond pk sk e₁ r₁}[σ.verify pk c₁ r₁ s = true]
        = ∑ s₁, Pr{let y ← σ.respond pk sk e₁ r₁}[y = s₁] *
            (if σ.verify pk c₁ r₁ s₁ = true then 1 else 0) := by
      have h := prob_bind (σ.respond pk sk e₁ r₁)
        (fun s₁ => pure (σ.verify pk c₁ r₁ s₁))
      simp only [prob_pure_bool] at h
      simpa using h
    rw [ha, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s₁ _
    cases σ.verify pk c₁ r₁ s₁ <;> simp
  rw [peel σ hr pk sk msg cache, hPr, prob_bind, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c₁ _
  apply Finset.sum_congr rfl
  intro e₁ _
  rw [prob_bind, Finset.mul_sum]
  have hs1 : ∀ r₁ : Chal,
      Pr{let b ← (σ.respond pk sk e₁ r₁ >>= fun s₁ =>
          (simulateQ (M × Commit →ₒ Chal).romImpl
            (do let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
                let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
                pure (σ.verify pk c₁ r₁ s₁ && b₂))).run'
            (cache.cacheQuery (msg, c₁) r₁))}[b = true]
        = Pr{let s ← σ.respond pk sk e₁ r₁}[σ.verify pk c₁ r₁ s = true] *
            ∑ c₂, ∑ e₂, Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)] *
              ((cache.cacheQuery (msg, c₁) r₁) (msg, c₂)).elim
                ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
                  ∑ r, Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])
                (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true]) := by
    intro r₁
    rw [prob_bind, ← hresp c₁ e₁ r₁]
    apply Finset.sum_congr rfl
    intro s₁ _
    rw [hinner c₁ r₁ s₁]
  rw [Finset.sum_congr rfl (fun r₁ _ => by rw [choice_prob, hs1 r₁])]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c₂ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e₂ _
  rw [← Finset.mul_sum]
  conv_rhs => rw [mul_assoc]
  congr 1
  have hpoint : ∀ r₁ : Chal,
      (cache (msg, c₁)).elim ((Fintype.card Chal : ℝ≥0∞)⁻¹)
          (fun r₀ => if r₀ = r₁ then 1 else 0) *
        (Pr{let s ← σ.respond pk sk e₁ r₁}[σ.verify pk c₁ r₁ s = true] *
          (Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)] *
            ((cache.cacheQuery (msg, c₁) r₁) (msg, c₂)).elim
              (∑ i, (Fintype.card Chal : ℝ≥0∞)⁻¹ *
                Pr{let s ← σ.respond pk sk e₂ i}[σ.verify pk c₂ i s = true])
              (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])))
      = Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)] *
          ((cache (msg, c₁)).elim ((Fintype.card Chal : ℝ≥0∞)⁻¹)
              (fun r₀ => if r₀ = r₁ then 1 else 0) *
            (Pr{let s ← σ.respond pk sk e₁ r₁}[σ.verify pk c₁ r₁ s = true] *
              ((cache.cacheQuery (msg, c₁) r₁) (msg, c₂)).elim
                (∑ i, (Fintype.card Chal : ℝ≥0∞)⁻¹ *
                  Pr{let s ← σ.respond pk sk e₂ i}[σ.verify pk c₂ i s = true])
                (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true]))) := by
    intro r₁
    ring
  rw [Finset.sum_congr rfl (fun r₁ _ => hpoint r₁), ← Finset.mul_sum]
  congr 1
  rw [sum_choice_mul]
  rcases eq_or_ne c₁ c₂ with h | h
  · subst h
    simp only [ite_eq_left rfl]
    cases ho : cache (msg, c₁) with
    | none =>
      simp only [Option.elim_none]
      apply Finset.sum_congr rfl
      intro r₁ _
      rw [QueryCache.cacheQuery_self]
      simp only [Option.elim_some]
    | some r₀ =>
      simp only [Option.elim_some]
      rw [QueryCache.cacheQuery_self]
      simp only [Option.elim_some, ite_true]
  · simp only [ite_eq_right h]
    have hcache : ∀ r₁ : Chal,
        (cache.cacheQuery (msg, c₁) r₁) (msg, c₂) = cache (msg, c₂) := by
      intro r₁
      apply QueryCache.cacheQuery_of_ne
      intro heq
      exact h (Prod.mk.injEq .. |>.mp heq).2.symm
    cases ho : cache (msg, c₁) with
    | none =>
      simp only [Option.elim_none]
      rw [Finset.sum_congr rfl (fun r₁ _ => by rw [hcache r₁])]
      rw [Finset.sum_congr rfl (fun r₁ _ => by ring :
        ∀ r₁ ∈ Finset.univ, (Fintype.card Chal : ℝ≥0∞)⁻¹ *
            (Pr{let s ← σ.respond pk sk e₁ r₁}[σ.verify pk c₁ r₁ s = true] *
              (cache (msg, c₂)).elim
                (∑ i, (Fintype.card Chal : ℝ≥0∞)⁻¹ *
                  Pr{let s ← σ.respond pk sk e₂ i}[σ.verify pk c₂ i s = true])
                (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true]))
          = ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
              Pr{let s ← σ.respond pk sk e₁ r₁}[σ.verify pk c₁ r₁ s = true]) *
              (cache (msg, c₂)).elim
                (∑ i, (Fintype.card Chal : ℝ≥0∞)⁻¹ *
                  Pr{let s ← σ.respond pk sk e₂ i}[σ.verify pk c₂ i s = true])
                (fun r => Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true])),
        ← Finset.sum_mul]
    | some r₀ =>
      simp only [Option.elim_some]
      rw [hcache r₀]

end Formula2


section CovAlgebra
variable {Commit PrvState Chal : Type} [Fintype Commit] [Fintype PrvState]
  [Fintype Chal] [DecidableEq Commit]

lemma cov_algebra (M : Commit → PrvState → ℝ) (A : Commit → PrvState → Chal → ℝ)
    (n : ℝ) :
    (∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂, M c₁ e₁ * M c₂ e₂ *
        (if c₁ = c₂ then n⁻¹ * ∑ r, A c₁ e₁ r * A c₁ e₂ r
         else (n⁻¹ * ∑ r, A c₁ e₁ r) * (n⁻¹ * ∑ r, A c₂ e₂ r)))
      - (∑ c, ∑ e, M c e * (n⁻¹ * ∑ r, A c e r)) ^ 2
    = ∑ c, ∑ e₁, ∑ e₂, M c e₁ * M c e₂ *
        (n⁻¹ * ∑ r, A c e₁ r * A c e₂ r
          - (n⁻¹ * ∑ r, A c e₁ r) * (n⁻¹ * ∑ r, A c e₂ r)) := by
  have hsq : (∑ c, ∑ e, M c e * (n⁻¹ * ∑ r, A c e r)) ^ 2
      = ∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂, M c₁ e₁ * M c₂ e₂ *
          ((n⁻¹ * ∑ r, A c₁ e₁ r) * (n⁻¹ * ∑ r, A c₂ e₂ r)) := by
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro c₁ _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c₂ _
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro e₁ _
    apply Finset.sum_congr rfl
    intro e₂ _
    ring
  rw [hsq]
  have hdiff : (∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂, M c₁ e₁ * M c₂ e₂ *
        (if c₁ = c₂ then n⁻¹ * ∑ r, A c₁ e₁ r * A c₁ e₂ r
         else (n⁻¹ * ∑ r, A c₁ e₁ r) * (n⁻¹ * ∑ r, A c₂ e₂ r)))
      - ∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂, M c₁ e₁ * M c₂ e₂ *
          ((n⁻¹ * ∑ r, A c₁ e₁ r) * (n⁻¹ * ∑ r, A c₂ e₂ r))
    = ∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂,
        (if c₁ = c₂ then M c₁ e₁ * M c₂ e₂ *
            (n⁻¹ * ∑ r, A c₁ e₁ r * A c₁ e₂ r
              - (n⁻¹ * ∑ r, A c₁ e₁ r) * (n⁻¹ * ∑ r, A c₁ e₂ r))
         else 0) := by
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c₁ _
    apply Finset.sum_congr rfl
    intro e₁ _
    apply Finset.sum_congr rfl
    intro c₂ _
    apply Finset.sum_congr rfl
    intro e₂ _
    rcases eq_or_ne c₁ c₂ with h | h
    · subst h
      simp only [ite_eq_left rfl, ite_true]
      ring
    · simp only [ite_eq_right h]
      ring
  rw [hdiff]
  apply Finset.sum_congr rfl
  intro c₁ _
  apply Finset.sum_congr rfl
  intro e₁ _
  rw [Finset.sum_eq_single c₁]
  · simp only [ite_eq_left rfl, ite_true]
  · intro c₂ _ hc₂
    apply Finset.sum_eq_zero
    intro e₂ _
    simp only [ite_eq_right (Ne.symm hc₂)]
  · simp

lemma var_nonneg (A : Chal → ℝ) (hn : (0:ℝ) < Fintype.card Chal) :
    0 ≤ (Fintype.card Chal : ℝ)⁻¹ * ∑ r, A r * A r
      - ((Fintype.card Chal : ℝ)⁻¹ * ∑ r, A r) ^ 2 := by
  set n : ℝ := (Fintype.card Chal : ℝ) with hn'
  set avg : ℝ := n⁻¹ * ∑ r, A r with havg
  have hsum : ∑ r, A r = n * avg := by
    rw [havg]
    field_simp
  have hexp : ∑ r, (A r - avg) ^ 2 = ∑ r, A r * A r - n * avg ^ 2 := by
    have h1 : ∑ r, (A r - avg) ^ 2
        = ∑ r, (A r * A r - 2 * avg * A r + avg ^ 2) := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h2 : ∑ r, 2 * avg * A r = 2 * avg * ∑ r, A r := by
      rw [Finset.mul_sum]
    have h3 : ∑ _r : Chal, avg ^ 2 = n * avg ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, hn', nsmul_eq_mul]
    rw [h2, h3, hsum]
    ring
  have hnn : 0 ≤ ∑ r, (A r - avg) ^ 2 :=
    Finset.sum_nonneg fun r _ => sq_nonneg _
  have hdiv : 0 ≤ n⁻¹ * ∑ r, (A r - avg) ^ 2 :=
    mul_nonneg (by positivity) hnn
  rw [hexp] at hdiv
  have heq : n⁻¹ * (∑ r, A r * A r - n * avg ^ 2)
      = n⁻¹ * ∑ r, A r * A r - avg ^ 2 := by
    field_simp
  rw [heq] at hdiv
  exact hdiv

end CovAlgebra


def witHr : GenerableRelation Unit Unit (fun _ _ => true) where
  gen := pure ((), ())
  gen_sound _ _ _ := rfl

lemma wit_acc (cache : (Unit × Unit →ₒ Bool).QueryCache) :
    (FiatShamir.runtimeWithCache Unit cache).evalDist
        (do let sig ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
            (FiatShamir.inROM witSigma witHr Unit).verify () () sig) {true}
      = (cache ((), ())).elim (2 : ℝ≥0∞)⁻¹ (fun r => if r then 1 else 0)
    ∧ (FiatShamir.runtimeWithCache Unit cache).evalDist
        (do let sig₁ ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
            let b₁ ← (FiatShamir.inROM witSigma witHr Unit).verify () () sig₁
            let sig₂ ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
            let b₂ ← (FiatShamir.inROM witSigma witHr Unit).verify () () sig₂
            pure (b₁ && b₂)) {true}
      = (cache ((), ())).elim (2 : ℝ≥0∞)⁻¹ (fun r => if r then 1 else 0) := by
  constructor
  · rw [acc_eq witSigma witHr () () (), formula witSigma () () ()]
    cases ho : cache ((), ()) <;> simp [witSigma, Fintype.sum_bool, ho]
  · rw [formula2 witSigma witHr () () ()]
    cases ho : cache ((), ()) <;> simp [witSigma, Fintype.sum_bool, ho]

section Defs
variable {Stmt Wit Commit PrvState Chal Resp M : Type} {rel : Stmt → Wit → Bool}
  [SampleableType Chal]
  (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
  (hr : GenerableRelation Stmt Wit rel) (pk : Stmt) (sk : Wit) (msg : M)

/-- One honest sign-then-verify run of the pinned Fiat-Shamir scheme. -/
def signVerify : OracleComp (unifSpec + (M × Commit →ₒ Chal)) Bool := do
  let sig ← (FiatShamir.inROM σ hr M).sign pk sk msg
  (FiatShamir.inROM σ hr M).verify pk msg sig

/-- Two sequential honest sign-then-verify runs. -/
def twoRun : OracleComp (unifSpec + (M × Commit →ₒ Chal)) Bool := do
  let b₁ ← signVerify σ hr pk sk msg
  let b₂ ← signVerify σ hr pk sk msg
  pure (b₁ && b₂)

/-- Acceptance probability of an experiment under a programmed cache. -/
noncomputable def runAcc (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) Bool)
    (cache : (M × Commit →ₒ Chal).QueryCache) : ℝ≥0∞ :=
  (FiatShamir.runtimeWithCache M cache).evalDist oa {true}

/-- Acceptance of one (`two = false`) or two (`two = true`) sequential
honest sign-then-verify runs under one programmed cache. -/
noncomputable def acc (two : Bool) (cache : (M × Commit →ₒ Chal).QueryCache) : ℝ≥0∞ :=
  runAcc (M := M) (Commit := Commit) (Chal := Chal)
    (if two then twoRun σ hr pk sk msg else signVerify σ hr pk sk msg) cache

end Defs

lemma accTwo_eq {Stmt Wit Commit PrvState Chal Resp M : Type}
    {rel : Stmt → Wit → Bool} [SampleableType Chal]
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) (pk : Stmt) (sk : Wit) (msg : M)
    (cache : (M × Commit →ₒ Chal).QueryCache) :
    acc σ hr pk sk msg true cache
      = (FiatShamir.runtimeWithCache M cache).evalDist
          (do let sig₁ ← (FiatShamir.inROM σ hr M).sign pk sk msg
              let b₁ ← (FiatShamir.inROM σ hr M).verify pk msg sig₁
              let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
              let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
              pure (b₁ && b₂)) {true} := by
  simp only [acc, runAcc, twoRun, signVerify, bind_assoc, ite_true]

open scoped Classical in
theorem result : ∀ {Stmt Wit Commit PrvState Chal Resp M : Type}
    {rel : Stmt → Wit → Bool}
    [Fintype Commit] [Fintype PrvState] [Fintype Chal] [Fintype Resp]
    [SampleableType Chal] [DecidableEq Chal]
    (σ : SigmaProtocol ProbComp Stmt Wit Commit PrvState Chal Resp rel)
    (hr : GenerableRelation Stmt Wit rel) (pk : Stmt) (sk : Wit) (msg : M),
    let m : Commit → PrvState → ℝ≥0∞ := fun c e =>
      Pr{let x ← σ.commit pk sk}[x = (c, e)]
    let a : Commit → PrvState → Chal → ℝ≥0∞ := fun c e r =>
      Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true]
    let A : Commit → PrvState → Option Chal → ℝ≥0∞ := fun c e o =>
      o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ * ∑ r, a c e r) (a c e)
    let shared : Commit → PrvState → PrvState → Option Chal → ℝ≥0∞ :=
      fun c e₁ e₂ o => o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
        ∑ r, a c e₁ r * a c e₂ r) (fun r => a c e₁ r * a c e₂ r)
    (∀ cache, acc σ hr pk sk msg true cache
      = ∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂,
          m c₁ e₁ * m c₂ e₂ *
          (if c₁ = c₂ then shared c₁ e₁ e₂ (cache (msg, c₁))
           else A c₁ e₁ (cache (msg, c₁)) *
                A c₂ e₂ (cache (msg, c₂)))) ∧
    ((acc σ hr pk sk msg true ∅).toReal - (acc σ hr pk sk msg false ∅).toReal ^ 2
      = ∑ c, ∑ e₁, ∑ e₂, (m c e₁).toReal * (m c e₂).toReal *
          ((shared c e₁ e₂ none).toReal
            - (A c e₁ none).toReal * (A c e₂ none).toReal)) ∧
    (∃ hr : GenerableRelation Unit Unit (fun _ _ => true),
      (acc witSigma hr () () () true ∅).toReal
        - (acc witSigma hr () () () false ∅).toReal ^ 2 = 1 / 4) := by
  intro Stmt Wit Commit PrvState Chal Resp M rel _ _ _ _ _ _ σ hr pk sk msg
  classical
  have hm1 : ∀ c e, Pr{let x ← σ.commit pk sk}[x = (c, e)] ≤ 1 :=
    fun c e => prEvent_le_one _
  have ha1 : ∀ c e r,
      Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true] ≤ 1 :=
    fun c e r => prEvent_le_one _
  have hcard : (0 : ℝ≥0∞) < Fintype.card Chal := by
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    exact ⟨Classical.choice inferInstance⟩
  have hmul1 : ∀ a b : ℝ≥0∞, a ≤ 1 → b ≤ 1 → a * b ≤ 1 := by
    intro a b ha hb
    calc a * b ≤ 1 * b := by gcongr
      _ = b := one_mul b
      _ ≤ 1 := hb
  have havg : ∀ f : Chal → ℝ≥0∞, (∀ r, f r ≤ 1) →
      (Fintype.card Chal : ℝ≥0∞)⁻¹ * ∑ r, f r ≤ 1 := by
    intro f hf
    calc (Fintype.card Chal : ℝ≥0∞)⁻¹ * ∑ r, f r
        ≤ (Fintype.card Chal : ℝ≥0∞)⁻¹ * ∑ _r : Chal, 1 := by
          gcongr
          exact hf _
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
            ENNReal.inv_mul_cancel hcard.ne' (ENNReal.natCast_ne_top _)]
  have hA1 : ∀ (c : Commit) (e : PrvState) (o : Option Chal), o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
        ∑ r, Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true])
        (fun r => Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true]) ≤ 1 := by
    intro c e o
    cases o with
    | none =>
      simp only [Option.elim_none]
      exact havg _ fun r => ha1 c e r
    | some r =>
      simp only [Option.elim_some]
      exact ha1 c e r
  have hshared1 : ∀ (c : Commit) (e₁ e₂ : PrvState) (o : Option Chal), o.elim ((Fintype.card Chal : ℝ≥0∞)⁻¹ *
        ∑ r, Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c r s = true] *
              Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c r s = true])
        (fun r => Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c r s = true] *
              Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c r s = true]) ≤ 1 := by
    intro c e₁ e₂ o
    cases o with
    | none =>
      simp only [Option.elim_none]
      exact havg _ fun r => hmul1 _ _ (ha1 c e₁ r) (ha1 c e₂ r)
    | some r =>
      simp only [Option.elim_some]
      exact hmul1 _ _ (ha1 c e₁ r) (ha1 c e₂ r)
  have hfin : ∀ x : ℝ≥0∞, x ≤ 1 → x ≠ ⊤ :=
    fun x hx => ne_top_of_le_ne_top ENNReal.one_ne_top hx
  have hacc₁ : ((FiatShamir.runtimeWithCache M ∅).evalDist
        (do let sig ← (FiatShamir.inROM σ hr M).sign pk sk msg
            (FiatShamir.inROM σ hr M).verify pk msg sig) {true}).toReal
      = ∑ c, ∑ e, (Pr{let x ← σ.commit pk sk}[x = (c, e)]).toReal *
          ((Fintype.card Chal : ℝ)⁻¹ *
            ∑ r, (Pr{let s ← σ.respond pk sk e r}[σ.verify pk c r s = true]).toReal) := by
    rw [acc_eq σ hr pk sk msg ∅, formula σ pk sk msg ∅]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro c _
      rw [ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro e _
        rw [QueryCache.empty_apply]
        simp only [Option.elim_none, ENNReal.toReal_mul, ENNReal.toReal_inv,
          ENNReal.toReal_natCast]
        congr 1
        congr 1
        rw [ENNReal.toReal_sum]
        intro r _
        exact hfin _ (ha1 c e r)
      · intro e _
        apply hfin
        rw [QueryCache.empty_apply]
        exact hmul1 _ _ (hm1 c e) (hA1 c e none)
    · intro c _
      rw [ENNReal.sum_ne_top]
      intro e _
      apply hfin
      exact hmul1 _ _ (hm1 c e) (hA1 c e _)
  have hacc₂ : ((FiatShamir.runtimeWithCache M ∅).evalDist
        (do let sig₁ ← (FiatShamir.inROM σ hr M).sign pk sk msg
            let b₁ ← (FiatShamir.inROM σ hr M).verify pk msg sig₁
            let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
            let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
            pure (b₁ && b₂)) {true}).toReal
      = ∑ c₁, ∑ e₁, ∑ c₂, ∑ e₂,
          (Pr{let x ← σ.commit pk sk}[x = (c₁, e₁)]).toReal *
          (Pr{let x ← σ.commit pk sk}[x = (c₂, e₂)]).toReal *
          (if c₁ = c₂ then (Fintype.card Chal : ℝ)⁻¹ *
              ∑ r, (Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c₁ r s = true]).toReal *
                    (Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₁ r s = true]).toReal
           else ((Fintype.card Chal : ℝ)⁻¹ *
              ∑ r, (Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c₁ r s = true]).toReal) *
            ((Fintype.card Chal : ℝ)⁻¹ *
              ∑ r, (Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c₂ r s = true]).toReal)) := by
    rw [formula2 σ hr pk sk msg ∅]
    rw [ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro c₁ _
      rw [ENNReal.toReal_sum]
      · apply Finset.sum_congr rfl
        intro e₁ _
        rw [ENNReal.toReal_sum]
        · apply Finset.sum_congr rfl
          intro c₂ _
          rw [ENNReal.toReal_sum]
          · apply Finset.sum_congr rfl
            intro e₂ _
            rw [QueryCache.empty_apply, QueryCache.empty_apply]
            simp only [Option.elim_none, ENNReal.toReal_mul, ENNReal.toReal_inv,
              ENNReal.toReal_natCast]
            by_cases h : c₁ = c₂
            · simp only [ite_eq_left h, ENNReal.toReal_mul, ENNReal.toReal_inv,
                ENNReal.toReal_natCast]
              congr 1
              congr 1
              rw [ENNReal.toReal_sum]
              · apply Finset.sum_congr rfl
                intro r _
                rw [ENNReal.toReal_mul]
              · intro r _
                exact hfin _ (hmul1 _ _ (ha1 c₁ e₁ r) (ha1 c₁ e₂ r))
            · simp only [ite_eq_right h, ENNReal.toReal_mul, ENNReal.toReal_inv,
                ENNReal.toReal_natCast]
              rw [ENNReal.toReal_sum (fun r _ => hfin _ (ha1 c₁ e₁ r)),
                ENNReal.toReal_sum (fun r _ => hfin _ (ha1 c₂ e₂ r))]
          · intro e₂ _
            apply hfin
            by_cases h : c₁ = c₂
            · simp only [ite_eq_left h]
              exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
                (hshared1 c₁ e₁ e₂ none)
            · simp only [ite_eq_right h]
              exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
                (hmul1 _ _ (hA1 c₁ e₁ none) (hA1 c₂ e₂ none))
        · intro c₂ _
          rw [ENNReal.sum_ne_top]
          intro e₂ _
          apply hfin
          by_cases h : c₁ = c₂
          · simp only [ite_eq_left h]
            exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
              (hshared1 c₁ e₁ e₂ _)
          · simp only [ite_eq_right h]
            exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
              (hmul1 _ _ (hA1 c₁ e₁ _) (hA1 c₂ e₂ _))
      · intro e₁ _
        rw [ENNReal.sum_ne_top]
        intro c₂ _
        rw [ENNReal.sum_ne_top]
        intro e₂ _
        apply hfin
        by_cases h : c₁ = c₂
        · simp only [ite_eq_left h]
          exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
            (hshared1 c₁ e₁ e₂ _)
        · simp only [ite_eq_right h]
          exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
            (hmul1 _ _ (hA1 c₁ e₁ _) (hA1 c₂ e₂ _))
    · intro c₁ _
      rw [ENNReal.sum_ne_top]
      intro e₁ _
      rw [ENNReal.sum_ne_top]
      intro c₂ _
      rw [ENNReal.sum_ne_top]
      intro e₂ _
      apply hfin
      by_cases h : c₁ = c₂
      · simp only [ite_eq_left h]
        exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
          (hshared1 c₁ e₁ e₂ _)
      · simp only [ite_eq_right h]
        exact hmul1 _ _ (hmul1 _ _ (hm1 c₁ e₁) (hm1 c₂ e₂))
          (hmul1 _ _ (hA1 c₁ e₁ _) (hA1 c₂ e₂ _))
  have hcov : ((FiatShamir.runtimeWithCache M ∅).evalDist
        (do let sig₁ ← (FiatShamir.inROM σ hr M).sign pk sk msg
            let b₁ ← (FiatShamir.inROM σ hr M).verify pk msg sig₁
            let sig₂ ← (FiatShamir.inROM σ hr M).sign pk sk msg
            let b₂ ← (FiatShamir.inROM σ hr M).verify pk msg sig₂
            pure (b₁ && b₂)) {true}).toReal
      - ((FiatShamir.runtimeWithCache M ∅).evalDist
        (do let sig ← (FiatShamir.inROM σ hr M).sign pk sk msg
            (FiatShamir.inROM σ hr M).verify pk msg sig) {true}).toReal ^ 2
      = ∑ c, ∑ e₁, ∑ e₂,
          (Pr{let x ← σ.commit pk sk}[x = (c, e₁)]).toReal *
          (Pr{let x ← σ.commit pk sk}[x = (c, e₂)]).toReal *
          ((Fintype.card Chal : ℝ)⁻¹ *
              ∑ r, (Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c r s = true]).toReal *
                    (Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c r s = true]).toReal
            - ((Fintype.card Chal : ℝ)⁻¹ *
                ∑ r, (Pr{let s ← σ.respond pk sk e₁ r}[σ.verify pk c r s = true]).toReal) *
              ((Fintype.card Chal : ℝ)⁻¹ *
                ∑ r, (Pr{let s ← σ.respond pk sk e₂ r}[σ.verify pk c r s = true]).toReal)) := by
    rw [hacc₂, hacc₁]
    exact cov_algebra _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro cache
    rw [accTwo_eq]
    beta_reduce
    exact formula2 σ hr pk sk msg cache
  · rw [accTwo_eq]
    simp only [acc, runAcc, twoRun, signVerify, bind_assoc, ite_true, Bool.false_eq_true, ite_false]
    beta_reduce
    rw [hcov]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro e₁ _
    apply Finset.sum_congr rfl
    intro e₂ _
    simp only [Option.elim_none, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast,
      ENNReal.toReal_sum (fun r _ => hfin _ (hmul1 _ _ (ha1 c e₁ r) (ha1 c e₂ r))),
      ENNReal.toReal_sum (fun r _ => hfin _ (ha1 c e₁ r)),
      ENNReal.toReal_sum (fun r _ => hfin _ (ha1 c e₂ r))]
  · have hw := fun cache => wit_acc cache
    have hw₁ : ∀ cache : (Unit × Unit →ₒ Bool).QueryCache,
        (FiatShamir.runtimeWithCache Unit cache).evalDist
          (do let sig ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
              (FiatShamir.inROM witSigma witHr Unit).verify () () sig) {true}
        = (cache ((), ())).elim (2 : ℝ≥0∞)⁻¹ (fun r => if r then 1 else 0) :=
      fun cache => (hw cache).1
    have hw₂ : ∀ cache : (Unit × Unit →ₒ Bool).QueryCache,
        (FiatShamir.runtimeWithCache Unit cache).evalDist
          (do let sig₁ ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
              let b₁ ← (FiatShamir.inROM witSigma witHr Unit).verify () () sig₁
              let sig₂ ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
              let b₂ ← (FiatShamir.inROM witSigma witHr Unit).verify () () sig₂
              pure (b₁ && b₂)) {true}
        = (cache ((), ())).elim (2 : ℝ≥0∞)⁻¹ (fun r => if r then 1 else 0) :=
      fun cache => (hw cache).2
    have hsup : (⨆ cache : (Unit × Unit →ₒ Bool).QueryCache,
          (cache ((), ())).elim (2 : ℝ≥0∞)⁻¹ (fun r => if r then 1 else 0)) = 1 := by
      apply le_antisymm
      · apply iSup_le
        intro cache
        cases cache ((), ()) with
        | none =>
          simp only [Option.elim_none]
          norm_num
        | some r =>
          cases r <;> simp
      · have h := le_iSup (fun cache : (Unit × Unit →ₒ Bool).QueryCache =>
            (cache ((), ())).elim (2 : ℝ≥0∞)⁻¹ (fun r => if r then 1 else 0))
          (QueryCache.ofFn fun _ => some true)
        simpa using h
    refine ⟨witHr, ?_⟩
    · show ((FiatShamir.runtimeWithCache Unit ∅).evalDist
          (do let sig₁ ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
              let b₁ ← (FiatShamir.inROM witSigma witHr Unit).verify () () sig₁
              let sig₂ ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
              let b₂ ← (FiatShamir.inROM witSigma witHr Unit).verify () () sig₂
              pure (b₁ && b₂)) {true}).toReal
        - ((FiatShamir.runtimeWithCache Unit ∅).evalDist
          (do let sig ← (FiatShamir.inROM witSigma witHr Unit).sign () () ()
              (FiatShamir.inROM witSigma witHr Unit).verify () () sig) {true}).toReal ^ 2
        = 1 / 4
      rw [hw₁ ∅, hw₂ ∅]
      simp
      norm_num

end FiatShamirMultiQuery
