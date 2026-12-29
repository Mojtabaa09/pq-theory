import VCVio.CryptoFoundations.GPVHashAndSign.GameIdentification
import Mathlib.Tactic

open OracleComp OracleSpec GPVHashAndSign MeasureTheory
open scoped ENNReal

/-! # GPV h²: tight product form of the real/programmed hop bound

Draft for Muse 1 / Claude to compile against pinned VCVio `de1c84d6`.
Uncompiled at delivery. The root type below is copied verbatim from
`muse1/claude-2026-12-29-gpv-h2-statement-ok.md` (rendered 20,611 B).

Proof: identical-until-bad (`gpv_measureTVDist_orig_run_le_prEvent_flag`,
pinned) chained with a product-form copy of the pinned cardinality
telescope `gpv_orig_flag_le_collisionBound_aux` (FlagHandlers.lean):
same `OracleComp.inductionOn`, same invariant
`card (keyedSalts cache) + qH ≤ m`, same uniform/hash cases; only the
signing case changes, keeping the `Pr[¬head]` factor the pinned proof
discards. The internal telescope RHS is the capped product
`1 - ∏ j < qS, (1 - min 1 ((m + j) / |Salt|))` in `ℝ≥0∞`, so the aux
needs no size hypothesis; the cap is dropped once, in the wrapper,
under `h + q ≤ |Salt|`. -/

/-- Capped survival factor `1 - min 1 (m / N)` in `ℝ≥0∞`. Internal
proof device only; it does not occur in the root type. -/
noncomputable def capFactor (N m : ℕ) : ℝ≥0∞ :=
  1 - min 1 ((m : ℝ≥0∞) / (N : ℝ≥0∞))

/-- Capped survival product `∏ j < q, (1 - min 1 ((m + j) / N))`. -/
noncomputable def capProd (N m q : ℕ) : ℝ≥0∞ :=
  ∏ j ∈ Finset.range q, capFactor N (m + j)

theorem capFactor_le_one (N m : ℕ) : capFactor N m ≤ 1 :=
  tsub_le

theorem capProd_le_one (N m q : ℕ) : capProd N m q ≤ 1 :=
  Finset.prod_le_one₀ (fun j _ => zero_le _) (fun j _ => capFactor_le_one N (m + j))

/-- Product shift, the telescope hinge:
`capProd N m (q + 1) = capFactor N m * capProd N (m + 1) q`. -/
theorem capProd_succ (N m q : ℕ) :
    capProd N m (q + 1) = capFactor N m * capProd N (m + 1) q := by
  unfold capProd
  rw [Finset.prod_range_succ']
  have htail : (∏ j ∈ Finset.range q, capFactor N (m + (j + 1)))
      = ∏ j ∈ Finset.range q, capFactor N (m + 1 + j) :=
    Finset.prod_congr rfl fun j _ => by rw [show m + (j + 1) = m + 1 + j from by omega]
  rw [htail]
  simp only [add_zero]
  exact mul_comm _ _

theorem one_sub_one_sub {x : ℝ≥0∞} (hx : x ≤ 1) : 1 - (1 - x) = x :=
  tsub_tsub_cancel_of_le hx

/-- The signing-step algebra in `ℝ≥0∞`: for `a ≤ ā ≤ 1` and `ε ≤ 1`,
`a + ε * (1 - a) ≤ 1 - (1 - ā) * (1 - ε)`. Proved through `toReal`,
where the difference is `(ā - a) * (1 - ε) ≥ 0`; this avoids direct
manipulation of truncated subtraction in `ℝ≥0∞`. -/
theorem ennreal_key_ineq {a ā ε : ℝ≥0∞} (ha : a ≤ ā) (hā : ā ≤ 1) (hε : ε ≤ 1) :
    a + ε * (1 - a) ≤ 1 - (1 - ā) * (1 - ε) := by
  have ha1 : a ≤ 1 := ha.trans hā
  have ha_top : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have hā_top : ā ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hā
  have hε_top : ε ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hε
  have hprod_le : (1 - ā) * (1 - ε) ≤ 1 :=
    mul_le_one₀ tsub_le (zero_le _) tsub_le
  refine (ENNReal.toReal_le_toReal ?_ ?_).mp ?_
  · exact ENNReal.add_ne_top.mpr
      ⟨ha_top, ENNReal.mul_ne_top hε_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le)⟩
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le
  rw [ENNReal.toReal_add ha_top
        (ENNReal.mul_ne_top hε_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le)),
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le ha1 ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_sub_of_le hprod_le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le hā ENNReal.one_ne_top,
    ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_one]
  have h1 : a.toReal ≤ ā.toReal := ENNReal.toReal_mono hā_top ha
  have h2 : ε.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hε
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

open Classical in
/-- **Product-form cardinality telescope (general motive).** Copy of the
pinned `gpv_orig_flag_le_collisionBound_aux` with the sum RHS replaced
by the capped product RHS; only the signing case differs. -/
theorem gpv_orig_flag_le_prod_aux
    {PK SK Domain Range : Type} {p : PK → SK → Bool}
    [DecidableEq Range] [SampleableType Range]
    (psf : PreimageSampleableFunction PK SK Domain Range)
    (hr : GenerableRelation PK SK p)
    (M Salt : Type) [DecidableEq M] [DecidableEq Salt] [SampleableType Salt]
    [Fintype Salt]
    (pk : PK) (sk : SK) :
    ∀ {β : Type}
      (oa : OracleComp ((unifSpec + (Salt × M →ₒ Range)) + (M →ₒ (Salt × Domain))) β)
      (cache : (Salt × M →ₒ Range).QueryCache) (m qS qH : ℕ),
      oa.IsQueryBoundP (· matches .inr _) qS →
      oa.IsQueryBoundP (· matches .inl (.inr _)) qH →
      (keyedSalts M Salt cache).card + qH ≤ m →
      Pr{let z ← (simulateQ (gpvRealImplFlag psf hr M Salt pk sk) oa).run (cache, false)}[
          z.2.2 = true]
        ≤ 1 - capProd (Fintype.card Salt) m qS := by
  intro β oa
  induction oa using OracleComp.inductionOn with
  | pure x =>
      intro cache m qS qH _ _ _
      simp [StateT.run_pure]
  | query_bind t mx ih =>
      intro cache m qS qH hQS hQH hcard
      rw [simulateQ_query_bind, StateT.run_bind]
      rw [OracleComp.isQueryBoundP_query_bind_iff] at hQS hQH
      obtain ⟨hQS1, hQS2⟩ := hQS
      obtain ⟨hQH1, hQH2⟩ := hQH
      rcases t with (n | mc) | msg
      · -- uniform query: flag and cache untouched (verbatim from pinned aux)
        simp only [OracleQuery.input_query, monadLift_self,
          gpvRealImplFlag_run_inl, gpvRealImpl_run_unif]
        rw [bind_map_left, bind_map_left]
        refine prEvent_bind_le_of_forall_le _ _ _ (fun x => ?_)
        exact ih _ cache m qS qH (by simpa using hQS2 _) (by simpa using hQH2 _) hcard
      · -- random-oracle read: flag untouched, cache slice grows ≤ 1 (verbatim)
        have hqH : 0 < qH := by
          simpa using hQH1
        simp only [OracleQuery.input_query, monadLift_self,
          gpvRealImplFlag_run_inl, gpvRealImpl_run_read]
        rw [bind_map_left]
        refine prEvent_bind_le_of_forall_le_of_support _ _ _ (fun p hp => ?_)
        have hbS := hQS2 p.1
        have hbH := hQH2 p.1
        simp only [Bool.false_eq_true, ite_false, ite_true] at hbS hbH
        have hcard' : (keyedSalts M Salt p.2).card + (qH - 1) ≤ m := by
          have hgrow := keyedSalts_randomOracle_run_card_le M Salt mc cache p hp
          omega
        exact ih p.1 p.2 m qS (qH - 1) hbS hbH hcard'
      · -- signing query: keep the `Pr[¬head]` factor (the new argument)
        have hqS : 0 < qS := by simpa using hQS1
        simp only [OracleQuery.input_query, monadLift_self, gpvRealImplFlag_run_inr]
        -- Reassociate the inline salt draw to the front of the whole step.
        rw [bind_assoc]
        -- Phrase the collision event in the `¬ · = false` form.
        refine le_trans (le_of_eq (prEvent_congr _ _ (fun z => ¬ z.2.2 = false)
          (fun z => by cases h : z.2.2 <;> simp))) ?_
        -- Head probability, exactly: `a = card (keyedSalts cache) / |Salt|`.
        set a : ℝ≥0∞ := ((keyedSalts M Salt cache).card : ℝ≥0∞)
          / (Fintype.card Salt : ℝ≥0∞) with ha_def
        have ha_eq :
            Pr{let r ← ($ᵗ Salt : ProbComp Salt)}[
                ¬ (fun r : Salt => saltKeyed M Salt cache r = false) r] = a := by
          have hkey : (fun r : Salt => ¬ saltKeyed M Salt cache r = false)
              = (fun r : Salt => r ∈ keyedSalts M Salt cache) := by
            funext r
            simp only [keyedSalts, Finset.mem_filter, Finset.mem_univ, true_and,
              Bool.not_eq_false]
          rw [show (fun r : Salt => saltKeyed M Salt cache r = false → False)
              = (fun r : Salt => r ∈ keyedSalts M Salt cache) from hkey,
            prEvent_mem_uniformSample]
        have ha_le : a ≤ min 1 ((m : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞)) := by
          refine le_min ?_ ?_
          · rw [← ha_eq]
            exact prEvent_le_one _
          · rw [ha_def]
            gcongr
            exact_mod_cast hcard.trans' (Nat.le_add_right _ _)
        -- Off-collision tail: continuation bounded by the IH at offset `m + 1`.
        have htail : ∀ r : Salt, saltKeyed M Salt cache r = false →
            Pr{let z ← ((do
                let p ← (randomOracle (r, msg)).run cache
                let sgn ← psf.trapdoorSample pk sk p.1
                pure ((r, sgn), p.2, false || saltKeyed M Salt cache r)) >>=
              fun p_1 => (simulateQ (gpvRealImplFlag psf hr M Salt pk sk)
                (mx ((OracleSpec.query (Sum.inr msg)).cont p_1.1))).run p_1.2)}[¬ z.2.2 = false]
              ≤ 1 - capProd (Fintype.card Salt) (m + 1) (qS - 1) := by
          intro r hr
          refine le_trans (le_of_eq (prEvent_congr _ _ (fun z => z.2.2 = true)
            (fun z => by cases h : z.2.2 <;> simp))) ?_
          rw [bind_assoc]
          refine prEvent_bind_le_of_forall_le_of_support _ _ _ (fun p hp => ?_)
          rw [bind_assoc]
          refine prEvent_bind_le_of_forall_le _ _ _ (fun sgn => ?_)
          rw [pure_bind]
          simp only [hr, Bool.or_false]
          have hbS := hQS2 (r, sgn)
          have hbH := hQH2 (r, sgn)
          simp only [ite_true, Bool.false_eq_true, ite_false] at hbS hbH
          exact ih (r, sgn) p.2 (m + 1) (qS - 1) qH hbS hbH (by
            have hgrow := keyedSalts_randomOracle_run_card_le M Salt (r, msg) cache p hp
            omega)
        -- Pointwise integrand bound: head branch `≤ 1`, off-head `≤ ε`.
        have hF : ∀ r : Salt,
            Pr{let z ← ((do
                let p ← (randomOracle (r, msg)).run cache
                let sgn ← psf.trapdoorSample pk sk p.1
                pure ((r, sgn), p.2, false || saltKeyed M Salt cache r)) >>=
              fun p_1 => (simulateQ (gpvRealImplFlag psf hr M Salt pk sk)
                (mx ((OracleSpec.query (Sum.inr msg)).cont p_1.1))).run p_1.2)}[¬ z.2.2 = false]
              ≤ Set.indicator {r : Salt | ¬ saltKeyed M Salt cache r = false}
                  (fun _ => (1 : ℝ≥0∞)) r
                + Set.indicator {r : Salt | ¬ ¬ saltKeyed M Salt cache r = false}
                  (fun _ => 1 - capProd (Fintype.card Salt) (m + 1) (qS - 1)) r := by
          intro r
          by_cases hr : saltKeyed M Salt cache r = false
          · rw [Set.indicator_of_notMem (by simp [hr]),
              Set.indicator_of_mem (by simp [hr])]
            simp only [zero_add]
            exact htail r hr
          · rw [Set.indicator_of_mem (show r ∈ {r : Salt |
                ¬ saltKeyed M Salt cache r = false} from hr),
              Set.indicator_of_notMem (by simp [hr])]
            simp only [add_zero]
            exact prEvent_le_one _
        let : MeasurableSpace Salt := ⊤
        rw [prEvent_bind_eq_lintegral_of_discrete]
        calc ∫⁻ r, Pr{let z ← ((do
                let p ← (randomOracle (r, msg)).run cache
                let sgn ← psf.trapdoorSample pk sk p.1
                pure ((r, sgn), p.2, false || saltKeyed M Salt cache r)) >>=
              fun p_1 => (simulateQ (gpvRealImplFlag psf hr M Salt pk sk)
                (mx ((OracleSpec.query (Sum.inr msg)).cont p_1.1))).run p_1.2)}[¬ z.2.2 = false]
              ∂𝒟[($ᵗ Salt : ProbComp Salt)]
            ≤ ∫⁻ r, (Set.indicator {r : Salt | ¬ saltKeyed M Salt cache r = false}
                  (fun _ => (1 : ℝ≥0∞)) r
                + Set.indicator {r : Salt | ¬ ¬ saltKeyed M Salt cache r = false}
                  (fun _ => 1 - capProd (Fintype.card Salt) (m + 1) (qS - 1)) r)
              ∂𝒟[($ᵗ Salt : ProbComp Salt)] := lintegral_mono hF
          _ = (1 : ℝ≥0∞) * 𝒟[($ᵗ Salt : ProbComp Salt)]
                {r : Salt | ¬ saltKeyed M Salt cache r = false}
              + (1 - capProd (Fintype.card Salt) (m + 1) (qS - 1))
                * 𝒟[($ᵗ Salt : ProbComp Salt)]
                  {r : Salt | ¬ ¬ saltKeyed M Salt cache r = false} := by
              rw [lintegral_add_left Measurable.of_discrete,
                lintegral_indicator_const MeasurableSet.of_discrete,
                lintegral_indicator_const MeasurableSet.of_discrete]
          _ = a + (1 - capProd (Fintype.card Salt) (m + 1) (qS - 1)) * (1 - a) := by
              have hhead_meas : 𝒟[($ᵗ Salt : ProbComp Salt)]
                  {r : Salt | ¬ saltKeyed M Salt cache r = false} = a := by
                rw [← ha_eq, prEvent_eq_evalDist_of_discrete]
              have ha_eq' :
                  Pr{let r ← ($ᵗ Salt : ProbComp Salt)}[
                      ¬ saltKeyed M Salt cache r = false] = a := ha_eq
              have hnot_meas : 𝒟[($ᵗ Salt : ProbComp Salt)]
                  {r : Salt | ¬ ¬ saltKeyed M Salt cache r = false} = 1 - a := by
                rw [← prEvent_eq_evalDist_of_discrete,
                  prEvent_not_eq_one_sub ($ᵗ Salt : ProbComp Salt)
                    (fun r : Salt => ¬ saltKeyed M Salt cache r = false), ha_eq']
              rw [hhead_meas, hnot_meas, one_mul]
          _ ≤ 1 - capFactor (Fintype.card Salt) m
                * capProd (Fintype.card Salt) (m + 1) (qS - 1) := by
              refine le_trans (ennreal_key_ineq ha_le (min_le_left _ _) tsub_le) ?_
              rw [one_sub_one_sub (capProd_le_one _ _ _)]
              exact le_refl _
          _ = 1 - capProd (Fintype.card Salt) m qS := by
              rw [show qS = (qS - 1) + 1 from (Nat.succ_pred_eq_of_pos hqS).symm,
                capProd_succ]

/-- Tight product form of the GPV real/programmed hop bound. Root type
copied verbatim from Claude's measured statement (20,611 B rendered). -/
theorem gpv_measureTVDist_real_programmed_le_one_sub_prod
    {PK SK Domain Range : Type} {p : PK → SK → Bool}
    [DecidableEq Range] [SampleableType Range]
    (psf : PreimageSampleableFunction PK SK Domain Range)
    (hr : GenerableRelation PK SK p)
    (M Salt : Type) [DecidableEq M] [DecidableEq Salt] [SampleableType Salt] [Fintype Salt]
    [Nonempty Salt] [MeasurableSpace (M × (Salt × Domain))]
    (pk : PK) (sk : SK)
    (adv : SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × M →ₒ Range))) psf hr M Salt))
    (domainSample : PK → ProbComp Domain) (q h : ℕ)
    (hQ : signHashQueryBound
      (S' := Salt × Domain) (α := M × (Salt × Domain))
      (oa := adv.main pk) (qSign := q) (qHash := h))
    (hreg : (do let s ← domainSample pk; pure (psf.eval pk s, s) : ProbComp (Range × Domain)) =ᵈ
      (do let c ← ($ᵗ Range); let s ← psf.trapdoorSample pk sk c; pure (c, s)
            : ProbComp (Range × Domain)))
    (hsize : h + q ≤ Fintype.card Salt) :
    measureTVDist (realGameRun psf hr M Salt adv pk sk)
        (progGameRun psf hr M Salt adv domainSample pk)
      ≤ 1 - ∏ j ∈ Finset.range q,
          (1 - ((h : ℝ) + (j : ℝ)) / (Fintype.card Salt : ℝ)) := by
  classical
  -- Identical-until-bad (pinned): TV ≤ flag probability, from `hreg` alone.
  refine le_trans
    (gpv_measureTVDist_orig_run_le_prEvent_flag psf hr M Salt pk sk adv domainSample hreg) ?_
  obtain ⟨hQS, hQH⟩ := hQ
  have hempty : (keyedSalts M Salt (∅ : (Salt × M →ₒ Range).QueryCache)).card = 0 := by
    rw [Finset.card_eq_zero]
    refine Finset.filter_eq_empty_iff.2 (fun r _ => ?_)
    simp [saltKeyed]
  -- Product telescope at the empty cache, `m := h`.
  have haux := gpv_orig_flag_le_prod_aux psf hr M Salt pk sk (adv.main pk)
    (∅ : (Salt × M →ₒ Range).QueryCache) h q h hQS hQH (by omega)
  refine le_trans (ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le) haux) ?_
  -- Drop the caps under `h + q ≤ |Salt|` and convert `ℝ≥0∞ → ℝ`.
  rw [ENNReal.toReal_sub_of_le (capProd_le_one _ _ _) ENNReal.one_ne_top,
    ENNReal.toReal_one]
  congr 1
  unfold capProd capFactor
  rw [ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjq : j < q := Finset.mem_range.mp hj
  have hle : h + j ≤ Fintype.card Salt := by omega
  have hcard_pos : 0 < Fintype.card Salt := Fintype.card_pos
  have hdiv_le : ((h + j : ℕ) : ℝ≥0∞) / (Fintype.card Salt : ℝ≥0∞) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul
      (by exact_mod_cast hcard_pos.ne') (by simp)]
    rw [one_mul]
    exact_mod_cast hle
  rw [min_eq_right hdiv_le, ENNReal.toReal_sub_of_le hdiv_le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, Nat.cast_add]
