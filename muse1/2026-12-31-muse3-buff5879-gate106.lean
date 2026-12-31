import Statement.SufCma
import Statement.Keccak
import VCVio.OracleComp.SimSemantics.StateT.UntilBad
import VCVio.OracleComp.EvalDist.Sum
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
open OracleComp OracleSpec ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e
open B_657d404a17af11ea9d7df5b3fa517b37bf670b06466b68c99d67df09554f54f7
namespace Nr2
noncomputable abbrev L := lazyRandomPermutationOracles
abbrev Y := Digest256
abbrev Z := KeccakState
abbrev O := RandomPermutationOracles
abbrev QC {α : Type} (c : OracleComp O α) (n : ℕ) := QueryCostAtMost c permutationCallCost n
open Nr
theorem m2 {σ : Type} (D : ProbComp σ) (k : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ 2⁻¹ ^ k) (g g' : σ → Z) (P : Prop)
    (hg : ∀ m m', m ∈ support D → m' ∈ support D → g m = g m' → m = m')
    (hg' : ∀ m m', m ∈ support D → m' ∈ support D → g' m = g' m' → m = m')
    (hc : P → ∀ m m', m ∈ support D → m' ∈ support D → g m = g' m' → m = m')
    (l : List Z) :
    Pr{let m ← D}[g m ∈ l ∨ (P ∧ g' m ∈ l)] ≤ (l.length : ℝ≥0∞) * 2⁻¹ ^ k := by
  induction l with
  | nil =>
    rw [prEvent_eq_zero_of_forall_mem_support D _ fun _ _ h => by simp at h]
    exact zero_le
  | cons e l ih =>
    have h1 : Pr{let m ← D}[g m = e ∨ (P ∧ g' m = e)] ≤ 2⁻¹ ^ k := by
      by_cases hex : ∃ m0 ∈ support D, g m0 = e ∨ (P ∧ g' m0 = e)
      · obtain ⟨m0, hm0, he⟩ := hex
        refine (prEvent_mono_of_support D _ (· = m0) fun m hm h => ?_).trans (hk m0)
        rcases h with h | ⟨hP, h⟩
        · rcases he with he | ⟨hP', he⟩
          · exact hg m m0 hm hm0 (h.trans he.symm)
          · exact hc hP' m m0 hm hm0 (h.trans he.symm)
        · rcases he with he | ⟨_, he⟩
          · exact (hc hP m0 m hm0 hm (he.trans h.symm)).symm
          · exact hg' m m0 hm hm0 (h.trans he.symm)
      · rw [prEvent_eq_zero_of_forall_mem_support D _ fun m hm h => hex ⟨m, hm, h⟩]
        exact zero_le
    calc Pr{let m ← D}[g m ∈ e :: l ∨ (P ∧ g' m ∈ e :: l)]
        ≤ Pr{let m ← D}[(g m = e ∨ (P ∧ g' m = e)) ∨ (g m ∈ l ∨ (P ∧ g' m ∈ l))] :=
          prEvent_mono_of_support D _ _ fun m _ h => by
            simp only [List.mem_cons] at h; tauto
      _ ≤ Pr{let m ← D}[g m = e ∨ (P ∧ g' m = e)] + Pr{let m ← D}[g m ∈ l ∨ (P ∧ g' m ∈ l)] :=
          prEvent_or_le D _ _
      _ ≤ 2⁻¹ ^ k + (l.length : ℝ≥0∞) * 2⁻¹ ^ k := add_le_add h1 ih
      _ = ((e :: l).length : ℝ≥0∞) * 2⁻¹ ^ k := by
          rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
theorem m3 {α γ σ : Type} (P : α → Y → OracleComp O γ)
    (D : ProbComp σ) (x : α → σ → Z) (x' : γ → σ → Z) (ok : α → γ → Prop)
    (K₂ : ℕ) (hsep : ∀ a c m, m ∈ support D → ok a c → x' c m ≠ x a m)
    (hpost : ∀ a d, QC (P a d) K₂)
    (a : α) (m : σ) (hm : m ∈ support D) (E : PermutationEdges Z) :
    prEvent ((L (Sum.inr (.forward (x a m)))).run E >>= fun q =>
        (fun r => ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ L (P a (dig q.1))).run q.2) ≤
      prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ L (P a (dig y))).run E) := by
  cases hl : forwardLookup E (x a m) with
  | some _ =>
    have h1 : prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ L (P a (dig y))).run E) = 1 :=
      n3_bind_one _ _ fun y _ => prEvent_eq_one_of_forall_mem_support _ _ fun r hr => by
        obtain ⟨N, hr2, _⟩ := n3_run_supp _ K₂ E (hpost a (dig y)) r hr
        rw [hr2, List.map_append]
        exact Or.inl (Or.inl (List.mem_append_right _ (n3_fl_mem hl)))
    rw [h1]
    exact prEvent_le_one _
  | none =>
    rw [n3_run_fwd_none hl, bind_map_left]
    refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
    refine (n3_post (P a (dig u)) (x a m) u E
      (fun r => ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)).trans
      (prEvent_mono_of_support _ _ _ fun r _ h => ?_)
    rcases h with ⟨hok, hmem⟩ | hb
    · rcases (n3f_fst _ _ _ _ _).1 hmem with he | he
      · exact absurd he (hsep a r.1 m hm hok)
      · exact Or.inl (Or.inr ⟨hok, he⟩)
    · rcases hb with hb | hb
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hb
theorem b2 {α γ σ : Type} (P : α → Y → OracleComp O γ)
    (D : ProbComp σ) (x : α → σ → Z) (x' : γ → σ → Z) (ok : α → γ → Prop) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ 2⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ support D → m' ∈ support D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ support D → m' ∈ support D → x' c m = x' c m' → m = m')
    (hc : ∀ a c m m', m ∈ support D → m' ∈ support D → ok a c → x a m = x' c m' → m = m')
    (hpost : ∀ a d, QC (P a d) K₂)
    (hT : K₁ + K₂ + 2 ≤ 2 ^ 64)
    (a : α) (E : PermutationEdges Z) (hE : E.length ≤ K₁) :
    prEvent (D >>= fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ L (P a (dig y))).run E) ≤
      ((K₁ + K₂ : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k + (K₂ : ℝ≥0∞) * 2⁻¹ ^ 256 := by
  have hor : ∀ m y, prEvent ((fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
        y ∈ r.2.map Prod.snd) <$>
          (simulateQ L (P a (dig y))).run E) ≤
      prEvent ((fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
          (simulateQ L (P a (dig y))).run E) +
      prEvent ((fun r => y ∈ r.2.map Prod.snd) <$>
          (simulateQ L (P a (dig y))).run E) := fun m y =>
    prEvent_or_le ((simulateQ L (P a (dig y))).run E)
      (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst))
      (fun r => y ∈ r.2.map Prod.snd)
  refine (n3_bind_le_add D _
    (fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
      (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
        (simulateQ L (P a (dig y))).run E)
    (fun _ => uniformAvoiding (E.map Prod.snd) >>= fun y =>
      (fun r => y ∈ r.2.map Prod.snd) <$>
        (simulateQ L (P a (dig y))).run E)
    fun m _ => n3_bind_le_add (uniformAvoiding (E.map Prod.snd)) _ _ _
      fun y _ => hor m y).trans (add_le_add ?_ ?_)
  · calc prEvent (D >>= fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
          (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
            (simulateQ L (P a (dig y))).run E)
        = prEvent (D >>= fun m =>
          (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
            (uniformAvoiding (E.map Prod.snd) >>= fun y =>
              (simulateQ L (P a (dig y))).run E)) := by
          simp only [map_bind]
      _ ≤ _ := n3_swap_le _ _ _ _ fun r hr => by
          rw [mem_support_bind_iff] at hr
          obtain ⟨y, _, hr⟩ := hr
          obtain ⟨N, hr2, hN⟩ := n3_run_supp _ K₂ E (hpost a (dig y)) r hr
          have hlen : (r.2.map Prod.fst).length ≤ K₁ + K₂ := by
            rw [List.length_map, hr2, List.length_append]
            omega
          calc Pr{let m ← D}[x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)]
              ≤ ((r.2.map Prod.fst).length : ℝ≥0∞) * 2⁻¹ ^ k :=
                m2 D k hk (x a) (x' r.1) (ok a r.1) (hx a) (hx' r.1)
                  (fun hP m m' hm hm' h => hc a r.1 m m' hm hm' hP h) _
            _ ≤ _ := by
                gcongr
  · rw [OracleComp.prEvent_bind_const]
    have hcard : Fintype.card (Fin 4 → UInt64) = 2 ^ 256 := by
      rw [Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard,
        FinEnum.card_UInt64, ← pow_mul]
    have hE64 : E.length ≤ 2 ^ 64 := by omega
    calc prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
          (fun r => y ∈ r.2.map Prod.snd) <$>
            (simulateQ L (P a (dig y))).run E)
        = prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
          (fun r => y ∈ r.2.map Prod.snd) <$>
            (fun d => (simulateQ L (P a (n3g d))).run E)
              (fun i : Fin 4 => Keccak.lane y i)) := rfl
      _ ≤ (Fintype.card (Fin 4 → UInt64) : ℝ≥0∞) *
            ((K₂ : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 1600 - (E.map Prod.snd).length)) :=
          n3_fib (δ := Fin 4 → UInt64) (uniformAvoiding (E.map Prod.snd))
            (fun y (i : Fin 4) => Keccak.lane y i)
            (fun d => (simulateQ L (P a (n3g d))).run E)
            (fun y r => y ∈ r.2.map Prod.snd) _ fun d r hr => by
            obtain ⟨N, hr2, hN⟩ := n3_run_supp _ K₂ E (hpost a (n3g d)) r hr
            have e : Pr{let y ← uniformAvoiding (E.map Prod.snd)}[y ∈ r.2.map Prod.snd] =
                Pr{let y ← uniformAvoiding (E.map Prod.snd)}[
                  y ∈ (N.map Prod.snd ++ E.map Prod.snd).toFinset] :=
              prEvent_congr _ _ _ fun y => by
                rw [List.mem_toFinset, hr2, List.map_append]
            show Pr{let y ← uniformAvoiding (E.map Prod.snd)}[y ∈ r.2.map Prod.snd] ≤ _
            rw [e, ← n3_cardE]
            refine n3_avoid_ub _ _ _ ((n3_filt_app _ _).trans ?_) ?_
            · rw [List.length_map]
              exact hN
            · rw [n3_card, List.length_map]
              exact n3_lt _ 1600 hE64 (by norm_num)
      _ ≤ _ := by
          rw [hcard, List.length_map]
          exact n3_epsy K₂ E.length hE64
theorem h2 {α γ σ : Type} (pre : OracleComp O α) (D : ProbComp σ)
    (x : α → σ → Z) (P : α → Y → OracleComp O γ)
    (x' : γ → σ → Z) (ok : α → γ → Prop) (tgt : γ → Y) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ 2⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ support D → m' ∈ support D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ support D → m' ∈ support D → x' c m = x' c m' → m = m')
    (hsep : ∀ a c m, m ∈ support D → ok a c → x' c m ≠ x a m)
    (hc : ∀ a c m m', m ∈ support D → m' ∈ support D → ok a c → x a m = x' c m' → m = m')
    (hpre : QC pre K₁)
    (hpost : ∀ a d, QC (P a d) K₂)
    (hT : K₁ + K₂ + 2 ≤ 2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (hideGame pre D x P x' ok tgt)}[b = true] ≤
      ((K₁ + K₂ : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k +
        ((K₂ + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 := by
  rw [n3_game]
  calc prEvent ((simulateQ L pre).run [] >>= fun p => D >>= fun m =>
        (L (Sum.inr (.forward (x p.1 m)))).run p.2 >>= fun q =>
        (simulateQ L (P p.1 (dig q.1))).run q.2 >>= fun r =>
        (fun s => ok p.1 r.1 ∧ dig s.1 = tgt r.1) <$>
          (L (Sum.inr (.forward (x' r.1 m)))).run r.2)
      ≤ prEvent ((simulateQ L pre).run [] >>= fun p => D >>= fun m =>
        (L (Sum.inr (.forward (x p.1 m)))).run p.2 >>= fun q =>
        (fun r => ok p.1 r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ L (P p.1 (dig q.1))).run q.2) +
          2 * 2⁻¹ ^ 256 :=
        n3_bind_add _ _ _ _ fun p hp => n3_bind_add _ _ _ _ fun m _ =>
          n3_bind_add _ _ _ _ fun q hq => n3_bind_split _ _ _ _ fun r hr hn => by
            obtain ⟨N1, h1, l1⟩ := n3_run_supp pre K₁ [] hpre p hp
            obtain ⟨N2, h2, l2⟩ := n3_step_supp _ p.2 q hq
            obtain ⟨N3, h3, l3⟩ := n3_run_supp _ K₂ q.2 (hpost p.1 (dig q.1)) r hr
            rw [n3_pcc_inr] at l2
            have hlen : r.2.length ≤ 2 ^ 64 := by
              rw [h3, List.length_append, h2, List.length_append, h1, List.length_append]
              simp only [List.length_nil]
              omega
            exact n3_last r.2 (x' r.1 m) (ok p.1 r.1) (tgt r.1) hlen hn
    _ ≤ prEvent ((simulateQ L pre).run [] >>= fun p => D >>= fun m =>
        uniformAvoiding (p.2.map Prod.snd) >>= fun y =>
        (fun r => (x p.1 m ∈ r.2.map Prod.fst ∨ (ok p.1 r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ L (P p.1 (dig y))).run p.2) +
          2 * 2⁻¹ ^ 256 := by
        gcongr ?_ + _
        exact prEvent_bind_mono_of_support _ _ _ fun p _ =>
          prEvent_bind_mono_of_support _ _ _ fun m hm =>
            m3 P D x x' ok K₂ hsep hpost p.1 m hm p.2
    _ ≤ (((K₁ + K₂ : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k + (K₂ : ℝ≥0∞) * 2⁻¹ ^ 256) +
          2 * 2⁻¹ ^ 256 := by
        gcongr ?_ + _
        exact n3_bind_le _ _ _ fun p hp => by
          obtain ⟨N1, h1, l1⟩ := n3_run_supp pre K₁ [] hpre p hp
          refine b2 P D x x' ok k K₁ K₂ hk hx hx' hc hpost hT p.1 p.2 ?_
          rw [h1, List.append_nil]
          exact l1
    _ = ((K₁ + K₂ : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k +
          ((K₂ + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 := by
        push_cast; ring
variable {E P W R M G F X : Type}
theorem up (B : Scheme E P W R (Option G) F)
    (p : P → List UInt8) (r : X → M → R) (t : Y → M)
    (m : M → G → F) (a : X) (D : ProbComp (List UInt8))
    (A : P → G × Y →
      OracleComp O (P × (G × Y)))
    (n L k K S Q : ℕ) (hlen : ∀ pk, (p pk).length = n)
    (hinj : Function.Injective p) (hL : n + L ≤ 135)
    (hD : ∀ M ∈ support D, M.length ≤ L) (hk : ∀ M, Pr{let x ← D}[x = M] ≤ 2⁻¹ ^ k)
    (hK : ∀ seed, QC (B.generateKeys seed) K)
    (hS : ∀ sk r, QC (B.sign sk r) S)
    (hA : ∀ pk s, QC (A pk s) Q)
    (hT : K + Q + S + 2 ≤ 2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (nrGame B p r t m a D A)}[b = true] ≤
      ((K + S + Q : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k +
        ((S + Q + 2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 256 := by
  have hlenM : ∀ (q : P) M, M ∈ support D → (p q ++ M).length ≤ 135 := by
    intro p M hM
    rw [List.length_append, hlen]
    have := hD M hM
    omega
  have hML : ∀ M, M ∈ support D → M.length ≤ 135 := fun M hM => by
    have := hD M hM
    omega
  refine le_trans (nr_le_hide' B p r t m a D A n L hlen hL hD) ?_
  refine le_trans (h2 (preN B) D (fun key M => blk (p key.1 ++ M))
    (postN B r t a A) (xN' p) okN tgtN k K (S + Q) hk ?_ ?_ ?_ ?_
    (nc_pre B K hK) (nc_post B r t a A S Q hS hA) (by omega)) ?_
  · intro key m m' hm hm' h
    exact List.append_cancel_left (blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h)
  · intro c m m' hm hm' h
    rcases c with _ | c
    · exact blk_inj' (hML m hm) (hML m' hm') h
    · exact List.append_cancel_left (blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h)
  · intro key c m hm hok h
    rcases c with _ | c
    · exact hok
    · have e := blk_inj' (hlenM _ m hm) (hlenM _ m hm) h
      have e2 : p c.1 = p key.1 := by
        have h1 := congrArg (List.take n) e
        rwa [List.take_left' (hlen _), List.take_left' (hlen _)] at h1
      exact hok (hinj e2)
  · intro key c m m' hm hm' hok h
    rcases c with _ | c
    · exact hok.elim
    · have e := blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h
      exact (List.append_inj e (by rw [hlen, hlen])).2
  · rw [show K + (S + Q) = K + S + Q by omega, show S + Q + 2 = S + Q + 2 from rfl]
theorem pn (M : List UInt8) (d : Y) :
    ∀ (l : List (List UInt8)) (hs : List Y), Nrt.good M d l hs → M ∉ l → Nrt.pick l hs d = []
  | [], [], _, _ => rfl
  | m :: l, h :: hs, ⟨e, g⟩, hM => by
    rw [Nrt.pick_cons]
    have hm : m ≠ M := fun h' => hM (h' ▸ List.mem_cons_self)
    have hd : h ≠ d := fun h' => hm (e.1 h')
    simp only [hd, ↓reduceIte]
    exact pn M d l hs g fun h' => hM (List.mem_cons_of_mem _ h')
theorem pick_good' (M : List UInt8) (d : Y) (l : List (List UInt8)) (hs : List Y)
    (g : Nrt.good M d l hs) (hM : M ∈ l ∨ (M = [] ∧ [] ∉ l)) : Nrt.pick l hs d = M := by
  rcases hM with hM | ⟨rfl, h0⟩
  · exact Nrt.pick_good M d l hs g hM
  · exact pn [] d l hs g h0
theorem nw (S : List (List UInt8)) (hS : S.Nodup) (hSL : ∀ m ∈ S, m.length ≤ 134)
    (hT : S.length + 1 ≤ 2 ^ 64) (M : List UInt8) (hM : M.length ≤ 134)
    (hMS : M ∈ S ∨ (M = [] ∧ [] ∉ S)) :
    Pr{let z ← ((simulateQ L (keccak256With queryPermutation (Nrt.kb false ++ M))).run [] >>= fun a_1 =>
          (simulateQ L (Nrt.resign S false ((), a_1.1))).run a_1.2 >>= fun a_2 =>
          (simulateQ L (keccak256With queryPermutation (Nrt.kb a_2.1.1 ++ M))).run a_2.2 >>= fun a =>
          pure (Nr.cdec (a_2.1.1 ≠ false ∧ a.1 = a_2.1.2.2) && true, a.2))}[¬ z.1 = true] ≤
      S.length * (2 * 2⁻¹ ^ 256) := by
  rw [Nr.keccak_one' _ _ (Nrt.kb_len false M hM), simulateQ_map, StateT.run_map, Nr.n3_run_qp,
    Nr.n3_run_fwd_none rfl]
  delta Nrt.resign
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_map_left,
    Functor.map_map, pure_bind, bind_assoc, map_bind]
  refine Nr.n3_bind_le _ _ _ fun y _ => (Nrt.bind_le_bad _ _ (fun r => ¬ Nrt.good M (Nr.dig y) S r.1)
    fun r hr => ?_).trans ?_
  · rw [pick_good' M (Nr.dig y) S r.1 (not_not.1 hr) hMS]
    rw [Nr.keccak_one' _ _ (Nrt.kb_len _ M hM)]
    simp only [simulateQ_map, StateT.run_map, Nr.n3_run_qp, bind_map_left]
    refine Nrt.pe_zero _ fun b hb => ?_
    rw [mem_support_bind_iff] at hb
    obtain ⟨q, hq, hb⟩ := hb
    rw [Nr.n3_run_fwd_some (Nrt.fwd_rec _ _ q hq), pure_bind, map_pure, support_pure,
      Set.mem_singleton_iff] at hb
    rw [hb, not_not, Bool.and_true, Nr.n3_cdec]
    exact ⟨Bool.noConfusion, rfl⟩
  · exact Nrt.tests_bad false M hM y S _ hS hSL (Nrt.fl_hit _ _ _) (fun m hm hmM => by
      simp only [Nr.n3_fl_cons, Nrt.blk_ne false false M m hM (hSL m hm) (Ne.symm hmM), ↓reduceIte]; rfl)
      (by simp only [List.length_cons, List.length_nil]; omega)
theorem lo (D : ProbComp (List UInt8)) (S : List (List UInt8)) (hS : S.Nodup)
    (hSL : ∀ m ∈ S, m.length ≤ 134) (hD : ∀ M ∈ support D, M.length ≤ 134)
    (hT : S.length + 1 ≤ 2 ^ 64) (h0 : [] ∉ S) :
    Pr{let M ← D}[M ∈ S ∨ M = []] ≤ Nrt.win D (Nrt.resign S) + S.length * (2 * 2⁻¹ ^ 256) := by
  have e1 : runWithRandomPermutation (Nr.nrGame Nrt.triv Nrt.kb (fun _ _ => ()) id (fun _ _ => ()) () D
      (Nrt.resign S)) = Prod.fst <$> (simulateQ L (Nr.nrGame Nrt.triv Nrt.kb
        (fun _ _ => ()) id (fun _ _ => ()) () D (Nrt.resign S))).run [] := rfl
  delta Nrt.win
  rw [e1, Functor.map_map]
  delta Nr.nrGame
  simp only [Nrt.triv, simulateQ_bind, StateT.run_bind, Nr.n3_run_liftM, simulateQ_pure, StateT.run_pure,
    pure_bind, bind_map_left, map_bind]
  rw [map_eq_bind_pure_comp]
  refine Nr.n3_bind_add D _ _ _ fun M hM => ?_
  by_cases hMS : M ∈ S ∨ M = []
  · simp only [Function.comp_apply, prEvent_pure_prop, hMS, ↓reduceIte]
    have h := nw S hS hSL hT M (hD M hM) (hMS.imp_right fun e => ⟨e, h0⟩)
    rw [prEvent_not_eq_one_sub] at h
    have h2 := tsub_le_iff_left.1 h
    simpa only [map_bind] using h2
  · simp only [Function.comp_apply, prEvent_pure_prop, hMS, ↓reduceIte]
    exact zero_le
theorem uses {E P W R M G F X : Type} (B : Scheme E P W R (Option G) F)
    (p : P → List UInt8) (r : X → M → R) (t : Digest256 → M) (m : M → G → F) (x : X)
    (D : ProbComp (List UInt8))
    (A : P → G × Digest256 → OracleComp RandomPermutationOracles (P × (G × Digest256)))
    (n L k K S V Q : ℕ) (h1 : ∀ q, (p q).length = n) (h2 : Function.Injective p)
    (h3 : n + L ≤ 135) (h4 : ∀ M ∈ support D, M.length ≤ L)
    (h5 : ∀ M, prEvent ((· = M) <$> D) ≤ Nrt.pw k)
    (h6 : ∀ e, QueryCostAtMost (B.generateKeys e) permutationCallCost K)
    (h7 : ∀ w q, QueryCostAtMost (B.sign w q) permutationCallCost S)
    (h8 : ∀ q f, QueryCostAtMost (B.verify q f) permutationCallCost V)
    (h9 : ∀ q g, QueryCostAtMost (A q g) permutationCallCost Q)
    (h10 : K + Q + S + V + 2 ≤ 2 ^ 64) :
    prEvent ((· = true) <$> runWithRandomPermutation (Nr.nrGame B p r t m x D A)) ≤
      (2 * (K + Q + S + V + 2)) • (Nrt.pw k + Nrt.pw 256) := by
  rw [nsmul_eq_mul]
  exact Nr.result B p r t m x D A n L k K S V Q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
theorem result :
    (∀ {E P W R M G F : Type} (B : Scheme E P W R (Option G) F) (p : P → List UInt8)
      (r : Unit → M → R) (t : Digest256 → M) (m : M → G → F) (D : ProbComp (List UInt8))
      (A : P → G × Digest256 → OracleComp RandomPermutationOracles (P × (G × Digest256)))
      (n k K S Q : ℕ), (∀ q, (p q).length = n) → Function.Injective p →
      (∀ M, prEvent ((· = M) <$> D) ≤ Nrt.pw k ∧ (M ∈ support D → n + M.length ≤ 135)) →
      (∀ e, QueryCostAtMost (B.generateKeys e) permutationCallCost K) →
      (∀ w q, QueryCostAtMost (B.sign w q) permutationCallCost S) →
      (∀ q g, QueryCostAtMost (A q g) permutationCallCost Q) → K + Q + S + 2 ≤ 2 ^ 64 →
      prEvent ((· = true) <$> runWithRandomPermutation (Nr.nrGame B p r t m () D A)) ≤
        (K + S + Q) • Nrt.pw k + (S + Q + 2) • Nrt.pw 256) ∧
    (∀ (D : ProbComp (List UInt8)) (S : List (List UInt8)) (k : ℕ), S.Nodup → [] ∉ S →
      (∀ M, prEvent ((· = M) <$> D) ≤ Nrt.pw k ∧ (M ∈ S → M.length ≤ 134) ∧
        (M ∈ support D → M.length ≤ 134)) → S.length + 3 ≤ 2 ^ 64 →
      ∃ z s, s = S.length ∧
        prEvent ((fun M => M ∈ S ∨ M = []) <$> D) ≤ z + s • (2 * Nrt.pw 256) ∧
        z ≤ (s + 1) • Nrt.pw k + (s + 3) • Nrt.pw 256 ∧ z = Nrt.best D (s + 1)) := by
  refine ⟨fun B p r t m D A n k K S Q h1 h2 h3 h4 h5 h6 h7 => ?_, ?_⟩
  · by_cases hn : n ≤ 135
    · have h := up B p r t m () D A n (135 - n) k K S Q h1 h2 (by omega)
        (fun M hM => by have := (h3 M).2 hM; omega) (fun M => (h3 M).1) h4 h5 h6 (by omega)
      rw [nsmul_eq_mul, nsmul_eq_mul] at *
      assumption
    · obtain ⟨M, hM⟩ := support_nonempty D
      have := (h3 M).2 hM
      omega
  · intro D S k hS h0 h3 hT
    have hk : ∀ M, prEvent ((· = M) <$> D) ≤ Nrt.pw k := fun M => (h3 M).1
    have hSL : ∀ M ∈ S, M.length ≤ 134 := fun M hM => (h3 M).2.1 hM
    have hD : ∀ M ∈ support D, M.length ≤ 134 := fun M hM => (h3 M).2.2 hM
    have hcost := (Nrt.result D S k hS hSL hD hk hT).1
    have hwin : Nrt.win D (Nrt.resign S) ≤ Nrt.best D (S.length + 1) :=
      le_iSup_of_le (Nrt.resign S) (le_iSup_of_le hcost le_rfl)
    refine ⟨Nrt.best D (S.length + 1), S.length, rfl, ?_, ?_, rfl⟩
    · have h := lo D S hS hSL hD (by omega) h0
      rw [nsmul_eq_mul]
      delta Nrt.pw
      exact h.trans (add_le_add hwin le_rfl)
    · rw [nsmul_eq_mul, nsmul_eq_mul]
      refine iSup_le fun A => iSup_le fun hA => ?_
      have h := up Nrt.triv Nrt.kb (fun _ _ => ()) id (fun _ _ => ()) () D A
        1 134 k 0 0 (S.length + 1) (fun _ => rfl)
        (fun a b h => by cases a <;> cases b <;> first | rfl | cases h) (by omega) hD hk
        (fun _ => Nr.nc_pure _ _) (fun _ _ => Nr.nc_pure _ _) hA (by omega)
      refine h.trans (le_of_eq ?_)
      simp only [zero_add]
      delta Nrt.pw
      rw [show S.length + 1 + 2 = S.length + 3 by omega]
end Nr2
