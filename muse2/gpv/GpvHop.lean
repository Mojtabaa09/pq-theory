import VCVio.CryptoFoundations.GPVHashAndSign.GameIdentification

open OracleComp OracleSpec GPVHashAndSign MeasureTheory
open scoped ENNReal

namespace GpvHop

variable {Salt R : Type} [Fintype Salt] [DecidableEq Salt] [SampleableType Salt] [Inhabited Salt]
  [Fintype R] [DecidableEq R] [SampleableType R] [Inhabited R]

/-- The identity preimage-sampleable function on `R`. -/
def psfId : PreimageSampleableFunction Unit Unit R R :=
  ⟨fun _ x => x, fun _ _ y => pure y, fun _ => true⟩

/-- The one-key relation. -/
def hrU : GenerableRelation Unit Unit (fun _ _ => true) :=
  ⟨pure ((), ()), fun _ _ _ => rfl⟩

abbrev Sp (Salt R : Type) := (unifSpec + (Salt × Bool →ₒ R)) + (Bool →ₒ (Salt × R))

def hq (s : Salt) : OracleComp (Sp Salt R) R :=
  liftM ((Sp Salt R).query (Sum.inl (Sum.inr (s, false))))

def sq : OracleComp (Sp Salt R) (Salt × R) :=
  liftM ((Sp Salt R).query (Sum.inr false))

def hashAll : List Salt → OracleComp (Sp Salt R) (List (Salt × R))
  | [] => pure []
  | s :: l => do
      let y ← hq (R := R) s
      let K ← hashAll l
      pure ((s, y) :: K)

def flagOf (K : List (Salt × R)) (p : Salt × R) : Bool :=
  match K.lookup p.1 with
  | some y => decide (p.2 ≠ y)
  | none => false

def loop : ℕ → List (Salt × R) → Bool → OracleComp (Sp Salt R) Bool
  | 0, _, b => pure b
  | n + 1, K, b => do
      let p ← sq
      loop n (p :: K) (b || flagOf K p)

def adv (Ls : List Salt) (q : ℕ) :
    SignatureAlg.UnforgeableAdversary
      (GPVHashAndSign (m := OracleComp (unifSpec + (Salt × Bool →ₒ R))) (psfId (R := R)) hrU Bool Salt) where
  main _ := do
    let K ← hashAll Ls
    let b ← loop q K false
    pure (b, default)

noncomputable def realRun (Ls : List Salt) (q : ℕ) : ProbComp (Bool × (Salt × R)) :=
  realGameRun (psfId (R := R)) hrU Bool Salt (adv Ls q) () ()

noncomputable def progRun (Ls : List Salt) (q : ℕ) : ProbComp (Bool × (Salt × R)) :=
  progGameRun (psfId (R := R)) hrU Bool Salt (adv Ls q) (fun _ => $ᵗ R) ()


abbrev Cache (Salt R : Type) := (Salt × Bool →ₒ R).QueryCache

/-- The adversary's table agrees with the oracle cache on message `false`. -/
def Cons (K : List (Salt × R)) (c : Cache Salt R) : Prop :=
  ∀ s y, K.lookup s = some y → c (s, false) = some y

noncomputable abbrev IR : QueryImpl (Sp Salt R) (StateT (Cache Salt R) ProbComp) :=
  gpvRealImpl (psfId (R := R)) hrU Bool Salt () ()

lemma real_sign_support (c : Cache Salt R) (z : (Salt × R) × Cache Salt R)
    (hz : z ∈ support ((IR (Salt := Salt) (R := R) (Sum.inr false)).run c)) :
    (∀ y, c (z.1.1, false) = some y → z.1.2 = y) ∧ z.2 = c.cacheQuery (z.1.1, false) z.1.2 := by
  rw [gpvRealImpl_run_sign] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨r, -, p, hp, s, hs, hz⟩ := hz
  simp only [psfId, support_pure, Set.mem_singleton_iff] at hs hz
  subst hz; subst hs
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [randomOracle.run_eq] at hp
    simp only [hy, support_pure, Set.mem_singleton_iff] at hp
    rw [hp]
  · exact QueryImpl.withCaching_run_eq_cacheQuery _ hp


lemma cons_step (K : List (Salt × R)) (c : Cache Salt R) (h : Cons K c) (r : Salt) (v : R) :
    Cons ((r, v) :: K) (c.cacheQuery (r, false) v) := by
  intro s y hy
  by_cases hs : s = r
  · subst hs
    simp only [List.lookup_cons_self, Option.some.injEq] at hy
    subst hy
    exact QueryCache.cacheQuery_self _ _ _
  · have hne : (s, false) ≠ (r, false) := fun e => hs (Prod.mk.inj e).1
    rw [QueryCache.cacheQuery_of_ne _ _ hne]
    have hb : (s == r) = false := by simpa using hs
    rw [List.lookup_cons, hb] at hy
    exact h s y hy

lemma loop_succ (n : ℕ) (K : List (Salt × R)) (b : Bool) :
    loop (n + 1) K b = sq >>= fun p => loop n (p :: K) (b || flagOf K p) := rfl

lemma real_loop (n : ℕ) : ∀ (K : List (Salt × R)) (b : Bool) (c : Cache Salt R), Cons K c →
    ∀ z ∈ support ((simulateQ (IR (Salt := Salt) (R := R)) (loop n K b)).run c), z.1 = b := by
  induction n with
  | zero =>
    intro K b c _ z hz
    simp only [loop, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | succ n ih =>
    intro K b c hc z hz
    rw [loop_succ, simulateQ_bind, StateT.run_bind, sq, simulateQ_spec_query] at hz
    simp only [support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    obtain ⟨h1, h2⟩ := real_sign_support c w hw
    have hf : flagOf K w.1 = false := by
      unfold flagOf
      cases hl : K.lookup w.1.1 with
      | none => rfl
      | some y => simp [h1 y (hc _ _ hl)]
    have hc' : Cons (w.1 :: K) w.2 := by
      rw [h2]; exact cons_step K c hc w.1.1 w.1.2
    have := ih (w.1 :: K) (b || flagOf K w.1) w.2 hc' z hz
    rw [this, hf, Bool.or_false]


noncomputable abbrev IP : QueryImpl (Sp Salt R) (StateT (Cache Salt R) ProbComp) :=
  progGameRunImplNoRec (psfId (R := R)) Bool Salt (fun _ => $ᵗ R) ()

/-- The salts the adversary has seen. -/
def keys (K : List (Salt × R)) : Finset Salt := (K.map Prod.fst).toFinset

/-- The recursive upper bound on the probability that the programmed game is not detected. -/
noncomputable def G (S Rc : ℕ) : ℕ → ℕ → ℝ≥0∞
  | _, 0 => 1
  | d, n + 1 => (d : ℝ≥0∞) / S * (1 / Rc) + ((S - d : ℕ) : ℝ≥0∞) / S * G S Rc (d + 1) n

lemma prog_true (n : ℕ) : ∀ (K : List (Salt × R)) (c : Cache Salt R),
    ∀ z ∈ support ((simulateQ (IP (Salt := Salt) (R := R)) (loop n K true)).run c), z.1 = true := by
  induction n with
  | zero =>
    intro K c z hz
    simp only [loop, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
  | succ n ih =>
    intro K c z hz
    rw [loop_succ, simulateQ_bind, StateT.run_bind, sq, simulateQ_spec_query] at hz
    simp only [support_bind, Set.mem_iUnion, Bool.true_or] at hz
    obtain ⟨w, -, hz⟩ := hz
    exact ih _ _ z hz

lemma lookup_eq_none_of_not_mem (K : List (Salt × R)) (r : Salt) (h : r ∉ keys K) :
    K.lookup r = none := by
  induction K with
  | nil => rfl
  | cons a K ih =>
    obtain ⟨s, v⟩ := a
    simp only [keys, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
      not_or] at h
    have hb : (r == s) = false := by simpa using h.1
    rw [List.lookup_cons, hb]
    exact ih (by simpa [keys] using h.2)

lemma lookup_isSome_of_mem (K : List (Salt × R)) (r : Salt) (h : r ∈ keys K) :
    ∃ y, K.lookup r = some y := by
  induction K with
  | nil => simp [keys] at h
  | cons a K ih =>
    obtain ⟨s, v⟩ := a
    by_cases hs : r = s
    · subst hs; exact ⟨v, List.lookup_cons_self⟩
    · have hb : (r == s) = false := by simpa using hs
      rw [List.lookup_cons, hb]
      apply ih
      simpa [keys, hs] using h


lemma keys_cons (K : List (Salt × R)) (r : Salt) (s : R) (h : r ∉ keys K) :
    (keys ((r, s) :: K)).card = (keys K).card + 1 := by
  simp only [keys, List.map_cons, List.toFinset_cons]
  exact Finset.card_insert_of_notMem h

lemma prog_loop (n : ℕ) : ∀ (K : List (Salt × R)) (c : Cache Salt R),
    Pr{let z ← (simulateQ (IP (Salt := Salt) (R := R)) (loop n K false)).run c}[z.1 = false]
      ≤ G (Fintype.card Salt) (Fintype.card R) (keys K).card n := by
  classical
  induction n with
  | zero => intro K c; exact prEvent_le_one _
  | succ n ih =>
    intro K c
    rw [loop_succ, simulateQ_bind, StateT.run_bind, sq, simulateQ_spec_query,
      progGameRunImplNoRec_run_sign]
    simp only [bind_assoc, pure_bind, Bool.false_or]
    let : MeasurableSpace Salt := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete]
    set D := keys K
    have hF : ∀ r, Pr{let z ← (do
          let s ← ($ᵗ R : ProbComp R)
          (simulateQ (IP (Salt := Salt) (R := R)) (loop n ((r, s) :: K) (flagOf K (r, s)))).run
            (c.cacheQuery (r, false) ((psfId (R := R)).eval () s)))}[z.1 = false]
        ≤ Set.indicator {r | r ∈ D} (fun _ => 1 / (Fintype.card R : ℝ≥0∞)) r
          + Set.indicator {r | r ∉ D} (fun _ => G (Fintype.card Salt) (Fintype.card R)
              (D.card + 1) n) r := by
      intro r
      by_cases hr : r ∈ D
      · obtain ⟨y, hy⟩ := lookup_isSome_of_mem K r hr
        rw [Set.indicator_of_mem (show r ∈ {r | r ∈ D} from hr),
          Set.indicator_of_notMem (show r ∉ {r | r ∉ D} from fun h => h hr), add_zero]
        calc _ ≤ Pr{let s ← ($ᵗ R : ProbComp R)}[s = y] * 1 := by
                refine prEvent_bind_le_prEvent_mul_of_forall_le _ _ _ _ (fun _ _ => prEvent_le_one _)
                  (fun s hs => prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz => ?_))
                have hf : flagOf K (r, s) = true := by simp [flagOf, hy, hs]
                rw [hf] at hz
                simp [prog_true n _ _ z hz]
          _ = 1 / (Fintype.card R : ℝ≥0∞) := by
                rw [mul_one, SampleableType.prEvent_uniformSample]
                simp [Finset.filter_eq']
      · rw [Set.indicator_of_notMem (show r ∉ {r | r ∈ D} from hr),
          Set.indicator_of_mem (show r ∈ {r | r ∉ D} from hr), zero_add]
        refine prEvent_bind_le_of_forall_le _ _ _ (fun s => ?_)
        have hf : flagOf K (r, s) = false := by
          simp [flagOf, lookup_eq_none_of_not_mem K r hr]
        rw [hf, ← keys_cons K r s hr]
        exact ih _ _
    calc _ ≤ ∫⁻ r, (Set.indicator {r | r ∈ D} (fun _ => 1 / (Fintype.card R : ℝ≥0∞)) r
          + Set.indicator {r | r ∉ D} (fun _ => G (Fintype.card Salt) (Fintype.card R)
              (D.card + 1) n) r) ∂𝒟[($ᵗ Salt : ProbComp Salt)] := lintegral_mono hF
      _ = 1 / (Fintype.card R : ℝ≥0∞) * 𝒟[($ᵗ Salt : ProbComp Salt)] {r | r ∈ D}
          + G (Fintype.card Salt) (Fintype.card R) (D.card + 1) n
            * 𝒟[($ᵗ Salt : ProbComp Salt)] {r | r ∉ D} := by
        rw [lintegral_add_left (Measurable.of_discrete), lintegral_indicator_const
          MeasurableSet.of_discrete, lintegral_indicator_const MeasurableSet.of_discrete]
      _ = G (Fintype.card Salt) (Fintype.card R) D.card (n + 1) := by
        rw [SampleableType.evalDist_uniformSample_eq_encard_div,
          SampleableType.evalDist_uniformSample_eq_encard_div]
        have h1 : ({r | r ∈ D} : Set Salt).encard = D.card := by
          rw [show ({r | r ∈ D} : Set Salt) = (D : Set Salt) from rfl, Set.encard_coe_eq_coe_finsetCard]
        have h2 : ({r | r ∉ D} : Set Salt).encard = (Fintype.card Salt - D.card : ℕ) := by
          rw [show ({r | r ∉ D} : Set Salt) = ((Finset.univ \ D : Finset Salt) : Set Salt) by
            ext; simp, Set.encard_coe_eq_coe_finsetCard, Finset.card_sdiff_of_subset
            (Finset.subset_univ _), Finset.card_univ]
        rw [h1, h2, G]
        simp only [ENat.toENNReal_coe]
        ring

omit [Fintype Salt] [DecidableEq Salt] [SampleableType Salt] [Inhabited Salt]
  [Fintype R] [DecidableEq R] [SampleableType R] [Inhabited R] in
/-- Auxiliary conjunction: `G` is finite and its real value is the
collision-product expression, proved together by induction on `n`. -/
lemma G_ne_top_and_toReal (S Rc : ℕ) (hS : 1 ≤ S) (hRc : 1 ≤ Rc) :
    ∀ (n d : ℕ), d + n ≤ S →
      G S Rc d n ≠ ⊤ ∧
        (G S Rc d n).toReal =
          (∏ j ∈ Finset.range n, (1 - ((d + j : ℕ) : ℝ) / S)) +
            (1 - ∏ j ∈ Finset.range n, (1 - ((d + j : ℕ) : ℝ) / S)) / Rc := by
  intro n
  induction n with
  | zero =>
    intro d _
    refine ⟨by simp [G], ?_⟩
    simp [G]
  | succ n ih =>
    intro d hd
    have hdS : d ≤ S := by omega
    have hdn : d + 1 + n ≤ S := by omega
    obtain ⟨ih_top, ih_real⟩ := ih (d + 1) hdn
    have hS' : (S : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (by omega : S ≠ 0)
    have hRc' : (Rc : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (by omega : Rc ≠ 0)
    have hfin1 : (d : ℝ≥0∞) / S * (1 / Rc) ≠ ⊤ := by
      apply ENNReal.mul_ne_top
      · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top d) hS'
      · exact ENNReal.div_ne_top ENNReal.one_ne_top hRc'
    have hfin2 : ((S - d : ℕ) : ℝ≥0∞) / S * G S Rc (d + 1) n ≠ ⊤ := by
      apply ENNReal.mul_ne_top _ ih_top
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hS'
    have hG : G S Rc d (n + 1) =
        (d : ℝ≥0∞) / S * (1 / Rc) + ((S - d : ℕ) : ℝ≥0∞) / S * G S Rc (d + 1) n := rfl
    refine ⟨?_, ?_⟩
    · rw [hG]
      exact ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩
    · -- Shift identity for the product.
      have hprod : (∏ j ∈ Finset.range (n + 1), (1 - ((d + j : ℕ) : ℝ) / S)) =
          (1 - (d : ℝ) / S) * ∏ j ∈ Finset.range n, (1 - ((d + 1 + j : ℕ) : ℝ) / S) := by
        rw [Finset.prod_range_succ']
        rw [mul_comm]
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        push_cast
        ring_nf
      rw [hG, ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div,
        ih_real, hprod]
      simp only [ENNReal.toReal_natCast, ENNReal.toReal_one]
      have hSℝ : (S : ℝ) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
      have hRcℝ : (Rc : ℝ) ≠ 0 := by exact_mod_cast (by omega : Rc ≠ 0)
      have hsub : ((S - d : ℕ) : ℝ) = (S : ℝ) - d := by
        exact Nat.cast_sub hdS
      rw [hsub]
      field_simp
      ring

omit [Fintype Salt] [DecidableEq Salt] [SampleableType Salt] [Inhabited Salt]
  [Fintype R] [DecidableEq R] [SampleableType R] [Inhabited R] in
/-- `G` is finite whenever `d + n ≤ S` and `S, Rc ≥ 1`. -/
lemma G_ne_top (S Rc d n : ℕ) (hS : 1 ≤ S) (hRc : 1 ≤ Rc) (hdn : d + n ≤ S) :
    G S Rc d n ≠ ⊤ :=
  (G_ne_top_and_toReal S Rc hS hRc n d hdn).1

omit [Fintype Salt] [DecidableEq Salt] [SampleableType Salt] [Inhabited Salt]
  [Fintype R] [DecidableEq R] [SampleableType R] [Inhabited R] in
/-- Real value of `G`: with `P` the no-collision product,
`(G S Rc d n).toReal = P + (1 - P) / Rc`. -/
lemma G_toReal (S Rc d n : ℕ) (hS : 1 ≤ S) (hRc : 1 ≤ Rc) (hdn : d + n ≤ S) :
    (G S Rc d n).toReal =
      (∏ j ∈ Finset.range n, (1 - ((d + j : ℕ) : ℝ) / S)) +
        (1 - ∏ j ∈ Finset.range n, (1 - ((d + j : ℕ) : ℝ) / S)) / Rc :=
  (G_ne_top_and_toReal S Rc hS hRc n d hdn).2

end GpvHop
