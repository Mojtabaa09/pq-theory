import VCVio.CryptoFoundations.GPVHashAndSign.GameIdentification

open OracleComp OracleSpec GPVHashAndSign MeasureTheory
open scoped ENNReal


namespace GpvArith

/-- The product `∏ j ∈ range n, (1 - (d + j) / S)`. -/
noncomputable def P (S : ℝ) (d n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 - ((d : ℝ) + (j : ℝ)) / S)

/-- The mixture `P d n + (1 - P d n) / R`. -/
noncomputable def g (S R : ℝ) (d n : ℕ) : ℝ :=
  P S d n + (1 - P S d n) / R

/-- Each factor of `P S d n` is nonnegative when `d + n ≤ S` and `S > 0`. -/
theorem factor_nonneg {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) {j : ℕ} (hj : j ∈ Finset.range n) :
    0 ≤ 1 - ((d : ℝ) + (j : ℝ)) / S := by
  have hjle : (j : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_of_lt (Finset.mem_range.mp hj)
  have hle : (d : ℝ) + (j : ℝ) ≤ S := by linarith
  have hdiv : ((d : ℝ) + (j : ℝ)) / S ≤ 1 := (div_le_one hS).mpr hle
  linarith

/-- `0 ≤ P S d n` when `d + n ≤ S` and `S > 0`. -/
theorem P_nonneg {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) :
    0 ≤ P S d n := by
  unfold P
  exact Finset.prod_nonneg fun j hj => factor_nonneg hS hdn hj

/-- `P S d n ≤ 1` when `d + n ≤ S` and `S > 0`. -/
theorem P_le_one {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) :
    P S d n ≤ 1 := by
  unfold P
  refine Finset.prod_le_one₀ (fun j hj => factor_nonneg hS hdn hj) fun j _ => ?_
  have hdiv : 0 ≤ ((d : ℝ) + (j : ℝ)) / S :=
    div_nonneg (by positivity) hS.le
  linarith

/-- `0 ≤ P S d n ≤ 1` when `d + n ≤ S` and `S > 0`. -/
theorem P_mem_Icc {S : ℝ} (hS : 0 < S) {d n : ℕ}
    (hdn : (d : ℝ) + (n : ℝ) ≤ S) :
    P S d n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨P_nonneg hS hdn, P_le_one hS hdn⟩

/-- Shift identity: `P S d (n + 1) = (1 - d / S) * P S (d + 1) n`. -/
theorem P_succ (S : ℝ) (d n : ℕ) :
    P S d (n + 1) = (1 - (d : ℝ) / S) * P S (d + 1) n := by
  unfold P
  rw [Finset.prod_range_succ']
  have hprod :
      (∏ j ∈ Finset.range n, (1 - ((d : ℝ) + ((j + 1 : ℕ) : ℝ)) / S))
        = ∏ j ∈ Finset.range n, (1 - (((d + 1 : ℕ) : ℝ) + (j : ℝ)) / S) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hprod]
  push_cast
  ring

/-- Main step inequality. The hypotheses `d + n ≤ S` and `0 ≤ x` are part of
the stated interface; the algebra only needs `x ≤ 1` together with the shift
identity. -/
theorem g_step_le {S R x : ℝ} (hS : 0 < S) (hR : 1 ≤ R) (d n : ℕ)
    (_hdn : (d : ℝ) + (n : ℝ) ≤ S) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - (d : ℝ) / S) * g S R (d + 1) n + ((d : ℝ) / S) * (1 / R) * x
      ≤ g S R d (n + 1) := by
  have hRpos : 0 < R := by linarith
  have hSne : S ≠ 0 := ne_of_gt hS
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hcoef : 0 ≤ (d : ℝ) / (S * R) :=
    div_nonneg (Nat.cast_nonneg d) (mul_nonneg hS.le hRpos.le)
  have hdiff :
      g S R d (n + 1)
        - ((1 - (d : ℝ) / S) * g S R (d + 1) n + ((d : ℝ) / S) * (1 / R) * x)
        = ((d : ℝ) / (S * R)) * (1 - x) := by
    unfold g
    rw [P_succ]
    field_simp [hSne, hRne]
    ring
  have hnonneg : 0 ≤ ((d : ℝ) / (S * R)) * (1 - x) :=
    mul_nonneg hcoef (by linarith)
  linarith

end GpvArith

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

def hashAcc : List Salt → List (Salt × R) → OracleComp (Sp Salt R) (List (Salt × R))
  | [], K => pure K
  | s :: l, K => do
      let y ← hq (R := R) s
      hashAcc l ((s, y) :: K)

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
    let K ← hashAcc Ls []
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



lemma cache_self (c : Cache Salt R) (t : Salt × Bool) (v : R) (h : c t = some v) :
    c.cacheQuery t v = c := by
  refine QueryCache.ext fun t' => ?_
  by_cases ht : t' = t
  · subst ht; rw [QueryCache.cacheQuery_self, h]
  · rw [QueryCache.cacheQuery_of_ne _ _ ht]

lemma real_hash (l : List Salt) : ∀ (K : List (Salt × R)) (c : Cache Salt R), Cons K c →
    ∀ z ∈ support ((simulateQ (IR (Salt := Salt) (R := R)) (hashAcc l K)).run c), Cons z.1 z.2 := by
  induction l with
  | nil =>
    intro K c hc z hz
    simp only [hashAcc, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]; exact hc
  | cons s l ih =>
    intro K c hc z hz
    simp only [hashAcc, simulateQ_bind, StateT.run_bind, hq, simulateQ_spec_query,
      support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, hw, hz⟩ := hz
    have hw' : w ∈ support ((randomOracle (spec := (Salt × Bool →ₒ R)) (s, false)).run c) := by
      rw [← gpvRealImpl_run_read (psfId (R := R)) hrU Bool Salt () ()]; exact hw
    have hw2 := QueryImpl.withCaching_run_eq_cacheQuery _ hw'
    refine ih _ _ ?_ z hz
    rw [hw2]; exact cons_step K c hc s w.1

lemma prog_hash (l : List Salt) : ∀ (K : List (Salt × R)) (c : Cache Salt R), l.Nodup →
    (∀ s ∈ l, s ∉ keys K) →
    ∀ z ∈ support ((simulateQ (IP (Salt := Salt) (R := R)) (hashAcc l K)).run c),
      (keys z.1).card = (keys K).card + l.length := by
  induction l with
  | nil =>
    intro K c _ _ z hz
    simp only [hashAcc, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]; rfl
  | cons s l ih =>
    intro K c hn hk z hz
    simp only [hashAcc, simulateQ_bind, StateT.run_bind, hq, simulateQ_spec_query,
      support_bind, Set.mem_iUnion] at hz
    obtain ⟨w, -, hz⟩ := hz
    rw [List.nodup_cons] at hn
    have hk' : ∀ s' ∈ l, s' ∉ keys ((s, w.1) :: K) := by
      intro s' hs' hmem
      simp only [keys, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hmem
      rcases hmem with h | h
      · exact hn.1 (h ▸ hs')
      · exact hk s' (List.mem_cons_of_mem _ hs') (by simpa [keys] using h)
    rw [ih _ _ hn.2 hk' z hz, keys_cons K s w.1 (hk s (List.mem_cons_self))]
    simp only [List.length_cons]; ring


lemma adv_main (Ls : List Salt) (q : ℕ) :
    (adv (R := R) Ls q).main () =
      hashAcc Ls [] >>= fun K => loop q K false >>= fun b => pure (b, default) := rfl

lemma real_zero (Ls : List Salt) (q : ℕ) :
    Pr{let z ← realRun (Salt := Salt) (R := R) Ls q}[z.1 = true] = 0 := by
  refine prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz => ?_)
  rw [realRun, realGameRun_eq_run'_implReal, adv_main, StateT.run'_eq] at hz
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, support_map,
    support_bind, Set.mem_iUnion, Set.mem_image, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨x, ⟨w, hw, u, hu, hx⟩, rfl⟩ := hz
  have hc := real_hash Ls [] ∅ (fun s y h => by simp at h) w hw
  have hb := real_loop q w.1 false w.2 hc u hu
  subst hx
  simp [hb]

lemma prog_false_le (Ls : List Salt) (q : ℕ) (hL : Ls.Nodup) :
    Pr{let z ← progRun (Salt := Salt) (R := R) Ls q}[z.1 = false]
      ≤ G (Fintype.card Salt) (Fintype.card R) Ls.length q := by
  have e : Pr{let z ← progRun (Salt := Salt) (R := R) Ls q}[z.1 = false] =
      Pr{let y ← ((simulateQ (IP (Salt := Salt) (R := R)) (hashAcc Ls [])).run ∅ >>= fun w =>
        (simulateQ (IP (Salt := Salt) (R := R)) (loop q w.1 false)).run w.2)}[y.1 = false] := by
    rw [progRun, progGameRun_eq_run'_implNoRec, adv_main, StateT.run'_eq]
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, map_bind,
      map_pure]
    rw [prEvent_def, prEvent_def]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def]
  rw [e]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ (fun w hw => ?_)
  have hk := prog_hash Ls [] ∅ hL (fun s _ h => by simp [keys] at h) w hw
  simp only [keys, List.map_nil, List.toFinset_nil, Finset.card_empty, zero_add] at hk
  have := prog_loop q w.1 w.2
  rw [show (keys w.1).card = Ls.length from hk] at this
  exact this



lemma G_toReal (S Rc : ℕ) (hS : 1 ≤ S) (hR : 1 ≤ Rc) (n : ℕ) : ∀ d : ℕ, d + n ≤ S →
    (G S Rc d n).toReal = GpvArith.g S Rc d n ∧ G S Rc d n ≠ ⊤ := by
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have hR0 : (0 : ℝ) < Rc := by exact_mod_cast hR
  induction n with
  | zero =>
    intro d _
    simp [G, GpvArith.g, GpvArith.P]
  | succ n ih =>
    intro d hd
    obtain ⟨h1, h2⟩ := ih (d + 1) (by omega)
    have hdS : d ≤ S := by omega
    have hS' : (S : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show S ≠ 0 by omega)
    have hR' : (Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show Rc ≠ 0 by omega)
    have ht1 : (d : ℝ≥0∞) / S * (1 / Rc) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) hS') (ENNReal.div_ne_top (by simp) hR')
    have ht2 : ((S - d : ℕ) : ℝ≥0∞) / S * G S Rc (d + 1) n ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.div_ne_top (by simp) hS') h2
    refine ⟨?_, by rw [G]; exact ENNReal.add_ne_top.2 ⟨ht1, ht2⟩⟩
    rw [G, ENNReal.toReal_add ht1 ht2, ENNReal.toReal_mul, ENNReal.toReal_mul, h1,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_div]
    simp only [ENNReal.toReal_natCast, ENNReal.toReal_one]
    rw [Nat.cast_sub hdS]
    unfold GpvArith.g
    rw [GpvArith.P_succ]
    field_simp
    push_cast
    ring

lemma prog_true_ge (Ls : List Salt) (q : ℕ) (hL : Ls.Nodup) :
    1 - G (Fintype.card Salt) (Fintype.card R) Ls.length q
      ≤ Pr{let z ← progRun (Salt := Salt) (R := R) Ls q}[z.1 = true] := by
  have h := prEvent_not_eq_one_sub (progRun (Salt := Salt) (R := R) Ls q) (fun z => z.1 = false)
  have he : Pr{let z ← progRun (Salt := Salt) (R := R) Ls q}[¬ z.1 = false]
      = Pr{let z ← progRun (Salt := Salt) (R := R) Ls q}[z.1 = true] := by
    simp only [Bool.not_eq_false]
  rw [← he, h]
  exact tsub_le_tsub_left (prog_false_le Ls q hL) 1

/-- **Main lower bound.** -/
theorem tv_ge (Ls : List Salt) (q : ℕ) (hL : Ls.Nodup) (hq : Ls.length + q ≤ Fintype.card Salt)
    [MeasurableSpace (Bool × (Salt × R))]
    (hm : MeasurableSet {z : Bool × (Salt × R) | z.1 = true}) :
    (1 - 1 / (Fintype.card R : ℝ)) *
        (1 - ∏ j ∈ Finset.range q, (1 - ((Ls.length : ℝ) + j) / Fintype.card Salt))
      ≤ measureTVDist (realRun (Salt := Salt) (R := R) Ls q) (progRun Ls q) := by
  have hS : 1 ≤ Fintype.card Salt := Fintype.card_pos
  have hR : 1 ≤ Fintype.card R := Fintype.card_pos
  obtain ⟨hG, hGt⟩ := G_toReal _ _ hS hR q Ls.length hq
  have habs := abs_prEvent_toReal_sub_le_measureTVDist (realRun (Salt := Salt) (R := R) Ls q)
    (progRun Ls q) (fun z => z.1 = true) (measurableSet_setOfPred.mp hm)
  rw [real_zero, ENNReal.toReal_zero, zero_sub, abs_neg] at habs
  refine le_trans ?_ (le_trans (le_abs_self _) habs)
  have h1 := prog_true_ge (Salt := Salt) (R := R) Ls q hL
  have h2 : (1 - G (Fintype.card Salt) (Fintype.card R) Ls.length q).toReal
      ≤ (Pr{let z ← progRun (Salt := Salt) (R := R) Ls q}[z.1 = true]).toReal :=
    ENNReal.toReal_mono (prEvent_ne_top _) h1
  refine le_trans (le_of_eq ?_) h2
  have hle : G (Fintype.card Salt) (Fintype.card R) Ls.length q ≤ 1 := by
    have hg1 : GpvArith.g (Fintype.card Salt) (Fintype.card R) Ls.length q ≤ 1 := by
      have := GpvArith.P_le_one (S := (Fintype.card Salt : ℝ)) (by exact_mod_cast hS)
        (d := Ls.length) (n := q) (by exact_mod_cast hq)
      have hR0 : (1 : ℝ) ≤ Fintype.card R := by exact_mod_cast hR
      have hP0 := GpvArith.P_nonneg (S := (Fintype.card Salt : ℝ)) (by exact_mod_cast hS)
        (d := Ls.length) (n := q) (by exact_mod_cast hq)
      have hd : (1 - GpvArith.P (Fintype.card Salt) Ls.length q) / (Fintype.card R : ℝ)
          ≤ 1 - GpvArith.P (Fintype.card Salt) Ls.length q := div_le_self (by linarith) hR0
      unfold GpvArith.g
      linarith
    rw [← ENNReal.toReal_le_toReal hGt ENNReal.one_ne_top, hG]; simpa using hg1
  rw [ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_one, hG]
  unfold GpvArith.g GpvArith.P
  have hR0 : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast (show Fintype.card R ≠ 0 by omega)
  field_simp
  ring

lemma hashAcc_queryBound (l : List Salt) (K : List (Salt × R)) :
    (hashAcc (Salt := Salt) (R := R) l K).IsQueryBoundP (· matches .inr _) 0 ∧
    (hashAcc (Salt := Salt) (R := R) l K).IsQueryBoundP (· matches .inl (.inr _)) l.length := by
  induction l generalizing K with
  | nil => exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  | cons s l ih =>
    have hq0 : (hq (Salt := Salt) (R := R) s).IsQueryBoundP (· matches .inr _) 0 := by
      rw [hq, isQueryBoundP_query_iff]; intro h; cases h
    have hq1 : (hq (Salt := Salt) (R := R) s).IsQueryBoundP (· matches .inl (.inr _)) 1 := by
      rw [hq, isQueryBoundP_query_iff]; intro _; exact Nat.one_pos
    have heq : hashAcc (Salt := Salt) (R := R) (s :: l) K =
        hq (Salt := Salt) (R := R) s >>= fun y => hashAcc l ((s, y) :: K) := rfl
    rw [heq]
    constructor
    · exact (isQueryBoundP_bind hq0 (fun y _ => (ih (K := (s, y) :: K)).1)).mono (by simp)
    · exact (isQueryBoundP_bind hq1 (fun y _ => (ih (K := (s, y) :: K)).2)).mono
        (by simp [List.length_cons, Nat.add_comm])

lemma loop_queryBound (n : ℕ) (K : List (Salt × R)) (b : Bool) :
    (loop (Salt := Salt) (R := R) n K b).IsQueryBoundP (· matches .inr _) n ∧
    (loop (Salt := Salt) (R := R) n K b).IsQueryBoundP (· matches .inl (.inr _)) 0 := by
  induction n generalizing K b with
  | zero => exact ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩
  | succ n ih =>
    have hs1 : (sq (Salt := Salt) (R := R)).IsQueryBoundP (· matches .inr _) 1 := by
      rw [sq, isQueryBoundP_query_iff]; intro _; exact Nat.one_pos
    have hs0 : (sq (Salt := Salt) (R := R)).IsQueryBoundP (· matches .inl (.inr _)) 0 := by
      rw [sq, isQueryBoundP_query_iff]; intro h; cases h
    rw [loop_succ]
    constructor
    · exact (isQueryBoundP_bind hs1
        (fun p _ => (ih (K := p :: K) (b := b || flagOf K p)).1)).mono
        (by simp [Nat.add_comm])
    · exact (isQueryBoundP_bind hs0
        (fun p _ => (ih (K := p :: K) (b := b || flagOf K p)).2)).mono (by simp)

theorem adv_queryBound (Ls : List Salt) (q : ℕ) :
    signHashQueryBound (Salt := Salt) (M := Bool) (Range := R)
      ((adv (R := R) Ls q).main ()) q Ls.length := by
  rw [adv_main]
  constructor
  · refine IsQueryBoundP.of_imp (p' := (· matches .inr _)) (fun t ht => ?_) ?_
    · cases t with
      | inl t => cases t <;> simp at ht
      | inr b => rfl
    refine IsQueryBoundP.mono ?_ (show 0 + q ≤ q by simp)
    refine isQueryBoundP_bind (hashAcc_queryBound Ls []).1 (fun K _ => ?_)
    refine IsQueryBoundP.mono ?_ (show q + 0 ≤ q by simp)
    exact isQueryBoundP_bind (loop_queryBound q K false).1
      (fun b _ => isQueryBoundP_pure _ _ 0)
  · refine IsQueryBoundP.of_imp (p' := (· matches .inl (.inr _))) (fun t ht => ?_) ?_
    · cases t with
      | inl t => cases t with
        | inl n => simp at ht
        | inr x => rfl
      | inr b => simp at ht
    refine IsQueryBoundP.mono ?_ (show Ls.length + 0 ≤ Ls.length by simp)
    refine isQueryBoundP_bind (hashAcc_queryBound Ls []).2 (fun K _ => ?_)
    refine IsQueryBoundP.mono ?_ (show 0 + 0 ≤ 0 by simp)
    exact isQueryBoundP_bind (loop_queryBound q K false).2
      (fun b _ => isQueryBoundP_pure _ _ 0)

end GpvHop
