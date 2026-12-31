-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
import Statement.SufCma
import Statement.Keccak
import VCVio.OracleComp.SimSemantics.StateT.UntilBad
import VCVio.OracleComp.EvalDist.Sum
open OracleComp OracleSpec ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e
open B_657d404a17af11ea9d7df5b3fa517b37bf670b06466b68c99d67df09554f54f7
namespace Nr2
open Nr Nrt
abbrev RPO := RandomPermutationOracles
noncomputable abbrev LRP := lazyRandomPermutationOracles
abbrev KS := KeccakState
noncomputable abbrev UA (l : List KS) : ProbComp KS := uniformAvoiding l
noncomputable abbrev PE (mx : ProbComp Prop) : ℝ≥0∞ := prEvent mx
abbrev SP {α : Type} (mx : ProbComp α) : Set α := support mx
abbrev Dg : Type := Digest256
abbrev QC {α : Type} (x : OracleComp RPO α) (n : ℕ) : Prop := QueryCostAtMost x permutationCallCost n
theorem m2 {σ : Type} (D : ProbComp σ) (k : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m]≤2⁻¹ ^ k) (g g' : σ → KS) (P : Prop)
    (hg : ∀ m m', m ∈ SP D → m' ∈ SP D → g m = g m' → m = m')
    (hg' : ∀ m m', m ∈ SP D → m' ∈ SP D → g' m = g' m' → m = m')
    (hc : P → ∀ m m', m ∈ SP D → m' ∈ SP D → g m = g' m' → m = m')
    (l : List KS) :
    Pr{let m ← D}[g m ∈ l∨(P∧g' m ∈ l)]≤(l.length : ℝ≥0∞)*2⁻¹ ^ k := by
  induction l with
  | nil =>
    rw [prEvent_eq_zero_of_forall_mem_support D _ fun _ _ h => by simp at h]; exact zero_le
  | cons e l ih =>
    have h1 : Pr{let m ← D}[g m = e∨(P∧g' m = e)]≤2⁻¹ ^ k := by
      by_cases hex : ∃ m0 ∈ SP D, g m0 = e∨(P∧g' m0 = e)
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
    calc Pr{let m ← D}[g m ∈ e :: l∨(P∧g' m ∈ e :: l)] ≤Pr{let m ← D}[(g m = e∨(P∧g' m = e))∨(g m ∈ l∨(P∧g' m ∈ l))] := prEvent_mono_of_support D _ _ fun m _ h => by
            simp only [List.mem_cons] at h; tauto
      _≤Pr{let m ← D}[g m = e∨(P∧g' m = e)]+Pr{let m ← D}[g m ∈ l∨(P∧g' m ∈ l)] := prEvent_or_le D _ _
      _≤2⁻¹ ^ k+(l.length : ℝ≥0∞)*2⁻¹ ^ k := add_le_add h1 ih
      _ = ((e :: l).length : ℝ≥0∞)*2⁻¹ ^ k := by
          rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
theorem d2 {α γ σ : Type} (f : α → Dg → OracleComp RPO γ)
    (D : ProbComp σ) (x : α → σ → KS) (x' : γ → σ → KS) (ok : α → γ → Prop)
    (K₂ : ℕ) (hsep : ∀ a c m, m ∈ SP D → ok a c → x' c m ≠ x a m)
    (hf : ∀ a d, QC (f a d) K₂)
    (a : α) (m : σ) (hm : m ∈ SP D) (E : PermutationEdges KS) :
    PE ((LRP (Sum.inr (.forward (x a m)))).run E >>= fun q =>
        (fun r => ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ LRP (f a (dig q.1))).run q.2)≤ PE (UA (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst))∨ y ∈ r.2.map Prod.snd) <$>
          (simulateQ LRP (f a (dig y))).run E) := by
  cases hl : forwardLookup E (x a m) with
  | some _ =>
    have h1 : PE (UA (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst))∨ y ∈ r.2.map Prod.snd) <$>
          (simulateQ LRP (f a (dig y))).run E) = 1 := n3_bind_one _ _ fun y _ => prEvent_eq_one_of_forall_mem_support _ _ fun r hr => by
        obtain ⟨N, hr2, _⟩ := n3_run_supp _ K₂ E (hf a (dig y)) r hr; rw [hr2, List.map_append]
        exact Or.inl (Or.inl (List.mem_append_right _ (n3_fl_mem hl)))
    rw [h1]; exact prEvent_le_one _
  | none =>
    rw [n3_run_fwd_none hl, bind_map_left]; refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
    refine (n3_post (f a (dig u)) (x a m) u E
      (fun r => ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst)).trans
      (prEvent_mono_of_support _ _ _ fun r _ h => ?_)
    rcases h with ⟨hok, hmem⟩ | hb
    · rcases (n3f_fst _ _ _ _ _).1 hmem with he | he
      · exact absurd he (hsep a r.1 m hm hok)
      · exact Or.inl (Or.inr ⟨hok, he⟩)
    · rcases hb with hb | hb
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hb
theorem b2 {α γ σ : Type} (f : α → Dg → OracleComp RPO γ)
    (D : ProbComp σ) (x : α → σ → KS) (x' : γ → σ → KS) (ok : α → γ → Prop) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m]≤2⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ SP D → m' ∈ SP D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ SP D → m' ∈ SP D → x' c m = x' c m' → m = m')
    (hc : ∀ a c m m', m ∈ SP D → m' ∈ SP D → ok a c → x a m = x' c m' → m = m')
    (hf : ∀ a d, QC (f a d) K₂)
    (hT : K₁+K₂+2≤2 ^ 64)
    (a : α) (E : PermutationEdges KS) (hE : E.length≤K₁) :
    PE (D >>= fun m => UA (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst))∨ y ∈ r.2.map Prod.snd) <$>
          (simulateQ LRP (f a (dig y))).run E)≤ ((K₁+K₂ : ℕ) : ℝ≥0∞)*2⁻¹ ^ k+(K₂ : ℝ≥0∞)*2⁻¹ ^ 256 := by
  have hor : ∀ m y, PE ((fun r => (x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst))∨ y ∈ r.2.map Prod.snd) <$>
          (simulateQ LRP (f a (dig y))).run E)≤ PE ((fun r => x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst)) <$>
          (simulateQ LRP (f a (dig y))).run E)+ PE ((fun r => y ∈ r.2.map Prod.snd) <$>
          (simulateQ LRP (f a (dig y))).run E) := fun m y =>
    prEvent_or_le ((simulateQ LRP (f a (dig y))).run E)
      (fun r => x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst))
      (fun r => y ∈ r.2.map Prod.snd)
  refine (n3_bind_le_add D _
    (fun m => UA (E.map Prod.snd) >>= fun y =>
      (fun r => x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst)) <$>
        (simulateQ LRP (f a (dig y))).run E)
    (fun _ => UA (E.map Prod.snd) >>= fun y =>
      (fun r => y ∈ r.2.map Prod.snd) <$>
        (simulateQ LRP (f a (dig y))).run E)
    fun m _ => n3_bind_le_add (UA (E.map Prod.snd)) _ _ _
      fun y _ => hor m y).trans (add_le_add ?_ ?_)
  · calc PE (D >>= fun m => UA (E.map Prod.snd) >>= fun y =>
          (fun r => x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst)) <$>
            (simulateQ LRP (f a (dig y))).run E) = PE (D >>= fun m =>
          (fun r => x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst)) <$>
            (UA (E.map Prod.snd) >>= fun y =>
              (simulateQ LRP (f a (dig y))).run E)) := by
          simp only [map_bind]
      _≤_ := n3_swap_le _ _ _ _ fun r hr => by
          rw [mem_support_bind_iff] at hr; obtain ⟨y, _, hr⟩ := hr
          obtain ⟨N, hr2, hN⟩ := n3_run_supp _ K₂ E (hf a (dig y)) r hr
          have hlen : (r.2.map Prod.fst).length≤K₁+K₂ := by
            rw [List.length_map, hr2, List.length_append]; omega
          calc Pr{let m ← D}[x a m ∈ r.2.map Prod.fst∨(ok a r.1∧x' r.1 m ∈ r.2.map Prod.fst)] ≤((r.2.map Prod.fst).length : ℝ≥0∞)*2⁻¹ ^ k := m2 D k hk (x a) (x' r.1) (ok a r.1) (hx a) (hx' r.1)
                  (fun hP m m' hm hm' h => hc a r.1 m m' hm hm' hP h) _
            _≤_ := by
                gcongr
  · rw [OracleComp.prEvent_bind_const]
    have hcard : Fintype.card (Fin 4 → UInt64) = 2 ^ 256 := by
      rw [Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64, ← pow_mul]
    have hE64 : E.length≤2 ^ 64 := by omega
    calc PE (UA (E.map Prod.snd) >>= fun y =>
          (fun r => y ∈ r.2.map Prod.snd) <$>
            (simulateQ LRP (f a (dig y))).run E) = PE (UA (E.map Prod.snd) >>= fun y =>
          (fun r => y ∈ r.2.map Prod.snd) <$>
            (fun d => (simulateQ LRP (f a (n3g d))).run E)
              (fun i : Fin 4 => Keccak.lane y i)) := rfl
      _≤(Fintype.card (Fin 4 → UInt64) : ℝ≥0∞)* ((K₂ : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 1600 - (E.map Prod.snd).length)) := n3_fib (δ := Fin 4 → UInt64) (UA (E.map Prod.snd))
            (fun y (i : Fin 4) => Keccak.lane y i)
            (fun d => (simulateQ LRP (f a (n3g d))).run E)
            (fun y r => y ∈ r.2.map Prod.snd) _ fun d r hr => by
            obtain ⟨N, hr2, hN⟩ := n3_run_supp _ K₂ E (hf a (n3g d)) r hr
            have e : Pr{let y ← UA (E.map Prod.snd)}[y ∈ r.2.map Prod.snd] = Pr{let y ← UA (E.map Prod.snd)}[ y ∈ (N.map Prod.snd++E.map Prod.snd).toFinset] := prEvent_congr _ _ _ fun y => by
                rw [List.mem_toFinset, hr2, List.map_append]
            show Pr{let y ← UA (E.map Prod.snd)}[y ∈ r.2.map Prod.snd]≤_; rw [e, ← n3_cardE]
            refine n3_avoid_ub _ _ _ ((n3_filt_app _ _).trans ?_) ?_
            · rw [List.length_map]
              exact hN
            · rw [n3_card, List.length_map]
              exact n3_lt _ 1600 hE64 (by norm_num)
      _≤_ := by
          rw [hcard, List.length_map]; exact n3_epsy K₂ E.length hE64
theorem h2 {α γ σ : Type} (pre : OracleComp RPO α) (D : ProbComp σ)
    (x : α → σ → KS) (f : α → Dg → OracleComp RPO γ)
    (x' : γ → σ → KS) (ok : α → γ → Prop) (tgt : γ → Dg) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m]≤2⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ SP D → m' ∈ SP D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ SP D → m' ∈ SP D → x' c m = x' c m' → m = m')
    (hsep : ∀ a c m, m ∈ SP D → ok a c → x' c m ≠ x a m)
    (hc : ∀ a c m m', m ∈ SP D → m' ∈ SP D → ok a c → x a m = x' c m' → m = m')
    (hpre : QC pre K₁)
    (hf : ∀ a d, QC (f a d) K₂)
    (hT : K₁+K₂+2≤2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (hideGame pre D x f x' ok tgt)}[b = true]≤ ((K₁+K₂ : ℕ) : ℝ≥0∞)*2⁻¹ ^ k+ ((K₂+2 : ℕ) : ℝ≥0∞)*2⁻¹ ^ 256 := by
  rw [n3_game]
  calc PE ((simulateQ LRP pre).run [] >>= fun p => D >>= fun m =>
        (LRP (Sum.inr (.forward (x p.1 m)))).run p.2 >>= fun q =>
        (simulateQ LRP (f p.1 (dig q.1))).run q.2 >>= fun r =>
        (fun s => ok p.1 r.1∧dig s.1 = tgt r.1) <$>
          (LRP (Sum.inr (.forward (x' r.1 m)))).run r.2) ≤PE ((simulateQ LRP pre).run [] >>= fun p => D >>= fun m =>
        (LRP (Sum.inr (.forward (x p.1 m)))).run p.2 >>= fun q =>
        (fun r => ok p.1 r.1∧x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ LRP (f p.1 (dig q.1))).run q.2)+ 2*2⁻¹ ^ 256 := n3_bind_add _ _ _ _ fun p hp => n3_bind_add _ _ _ _ fun m _ =>
          n3_bind_add _ _ _ _ fun q hq => n3_bind_split _ _ _ _ fun r hr hn => by
            obtain ⟨N1, h1, l1⟩ := n3_run_supp pre K₁ [] hpre p hp
            obtain ⟨N2, h2, l2⟩ := n3_step_supp _ p.2 q hq
            obtain ⟨N3, h3, l3⟩ := n3_run_supp _ K₂ q.2 (hf p.1 (dig q.1)) r hr; rw [n3_pcc_inr] at l2
            have hlen : r.2.length≤2 ^ 64 := by
              rw [h3, List.length_append, h2, List.length_append, h1, List.length_append]
              simp only [List.length_nil]; omega
            exact n3_last r.2 (x' r.1 m) (ok p.1 r.1) (tgt r.1) hlen hn
    _≤PE ((simulateQ LRP pre).run [] >>= fun p => D >>= fun m =>
        UA (p.2.map Prod.snd) >>= fun y =>
        (fun r => (x p.1 m ∈ r.2.map Prod.fst∨(ok p.1 r.1∧x' r.1 m ∈ r.2.map Prod.fst))∨ y ∈ r.2.map Prod.snd) <$>
          (simulateQ LRP (f p.1 (dig y))).run p.2)+ 2*2⁻¹ ^ 256 := by
        gcongr ?_+_; exact prEvent_bind_mono_of_support _ _ _ fun p _ =>
          prEvent_bind_mono_of_support _ _ _ fun m hm =>
            d2 f D x x' ok K₂ hsep hf p.1 m hm p.2
    _≤(((K₁+K₂ : ℕ) : ℝ≥0∞)*2⁻¹ ^ k+(K₂ : ℝ≥0∞)*2⁻¹ ^ 256)+ 2*2⁻¹ ^ 256 := by
        gcongr ?_+_; exact n3_bind_le _ _ _ fun p hp => by
          obtain ⟨N1, h1, l1⟩ := n3_run_supp pre K₁ [] hpre p hp
          refine b2 f D x x' ok k K₁ K₂ hk hx hx' hc hf hT p.1 p.2 ?_; rw [h1, List.append_nil]; exact l1
    _ = ((K₁+K₂ : ℕ) : ℝ≥0∞)*2⁻¹ ^ k+ ((K₂+2 : ℕ) : ℝ≥0∞)*2⁻¹ ^ 256 := by
        push_cast; ring
variable {Sd Pk Sk Rq Ms Sg Fg Ax : Type}
theorem up (bs : Scheme Sd Pk Sk Rq (Option Sg) Fg)
    (enc : Pk → List UInt8) (rq : Ax → Ms → Rq) (tm : Dg → Ms)
    (mf : Ms → Sg → Fg) (a : Ax) (D : ProbComp (List UInt8))
    (A : Pk → Sg × Dg → OracleComp RPO (Pk × (Sg × Dg)))
    (n L k K S Q : ℕ) (hlen : ∀ pk, (enc pk).length = n)
    (hinj : Function.Injective enc) (hL : n+L≤135)
    (hD : ∀ M ∈ SP D, M.length≤L) (hk : ∀ M, Pr{let x ← D}[x = M]≤2⁻¹ ^ k)
    (hK : ∀ seed, QC (bs.generateKeys seed) K)
    (hS : ∀ sk r, QC (bs.sign sk r) S)
    (hA : ∀ pk s, QC (A pk s) Q)
    (hT : K+Q+S+2≤2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (nrGame bs enc rq tm mf a D A)}[b = true]≤ ((K+S+Q : ℕ) : ℝ≥0∞)*2⁻¹ ^ k+ ((S+Q+2 : ℕ) : ℝ≥0∞)*2⁻¹ ^ 256 := by
  have hlenM : ∀ (p : Pk) M, M ∈ SP D → (enc p++M).length≤135 := by
    intro p M hM; rw [List.length_append, hlen]; have := hD M hM; omega
  have hML : ∀ M, M ∈ SP D → M.length≤135 := fun M hM => by
    have := hD M hM; omega
  refine le_trans (nr_le_hide' bs enc rq tm mf a D A n L hlen hL hD) ?_
  refine le_trans (h2 (preN bs) D (fun key M => blk (enc key.1++M))
    (postN bs rq tm a A) (xN' enc) okN tgtN k K (S+Q) hk ?_ ?_ ?_ ?_
    (nc_pre bs K hK) (nc_post bs rq tm a A S Q hS hA) (by omega)) ?_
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
      have e2 : enc c.1 = enc key.1 := by
        have h1 := congrArg (List.take n) e
        rwa [List.take_left' (hlen _), List.take_left' (hlen _)] at h1
      exact hok (hinj e2)
  · intro key c m m' hm hm' hok h
    rcases c with _ | c
    · exact hok.elim
    · have e := blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h
      exact (List.append_inj e (by rw [hlen, hlen])).2
  · rw [show K+(S+Q) = K+S+Q by omega, show S+Q+2 = S+Q+2 from rfl]
theorem pn (M : List UInt8) (d : Dg) :
    ∀ (l : List (List UInt8)) (hs : List Dg), good M d l hs → M ∉ l → pick l hs d = []
  | [], [], _, _ => rfl
  | m :: l, h :: hs, ⟨e, g⟩, hM => by
    rw [pick_cons]; have hm : m ≠ M := fun h' => hM (h' ▸ List.mem_cons_self)
    have hd : h ≠ d := fun h' => hm (e.1 h'); simp only [hd, ↓reduceIte]
    exact pn M d l hs g fun h' => hM (List.mem_cons_of_mem _ h')
theorem pick_good' (M : List UInt8) (d : Dg) (l : List (List UInt8)) (hs : List Dg)
    (g : good M d l hs) (hM : M ∈ l∨(M = []∧[] ∉ l)) : pick l hs d = M := by
  rcases hM with hM | ⟨rfl, h0⟩
  · exact pick_good M d l hs g hM
  · exact pn [] d l hs g h0
theorem nw (S : List (List UInt8)) (hS : S.Nodup) (hSL : ∀ m ∈ S, m.length≤134)
    (hT : S.length+1≤2 ^ 64) (M : List UInt8) (hM : M.length≤134)
    (hMS : M ∈ S∨(M = []∧[] ∉ S)) :
    Pr{let z ← ((simulateQ LRP (keccak256With queryPermutation (kb false++M))).run [] >>= fun a_1 =>
          (simulateQ LRP (resign S false ((), a_1.1))).run a_1.2 >>= fun a_2 =>
          (simulateQ LRP (keccak256With queryPermutation (kb a_2.1.1++M))).run a_2.2 >>= fun a =>
          pure (cdec (a_2.1.1 ≠ false∧a.1 = a_2.1.2.2) && true, a.2))}[¬ z.1 = true]≤ S.length*(2*2⁻¹ ^ 256) := by
  rw [keccak_one' _ _ (kb_len false M hM), simulateQ_map, StateT.run_map, n3_run_qp, n3_run_fwd_none rfl]
  delta resign
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_map_left, Functor.map_map, pure_bind, bind_assoc, map_bind]
  refine n3_bind_le _ _ _ fun y _ => (bind_le_bad _ _ (fun r => ¬ good M (dig y) S r.1)
    fun r hr => ?_).trans ?_
  · rw [pick_good' M (dig y) S r.1 (not_not.1 hr) hMS]
    rw [keccak_one' _ _ (kb_len _ M hM)]; simp only [simulateQ_map, StateT.run_map, n3_run_qp, bind_map_left]
    refine pe_zero _ fun b hb => ?_; rw [mem_support_bind_iff] at hb; obtain ⟨q, hq, hb⟩ := hb
    rw [n3_run_fwd_some (fwd_rec _ _ q hq), pure_bind, map_pure, support_pure, Set.mem_singleton_iff] at hb
    rw [hb, not_not, Bool.and_true, n3_cdec]; exact ⟨Bool.noConfusion, rfl⟩
  · exact tests_bad false M hM y S _ hS hSL (fl_hit _ _ _) (fun m hm hmM => by
      simp only [n3_fl_cons, blk_ne false false M m hM (hSL m hm) (Ne.symm hmM), ↓reduceIte]; rfl)
      (by simp only [List.length_cons, List.length_nil]; omega)
theorem lo (D : ProbComp (List UInt8)) (S : List (List UInt8)) (hS : S.Nodup)
    (hSL : ∀ m ∈ S, m.length≤134) (hD : ∀ M ∈ SP D, M.length≤134)
    (hT : S.length+1≤2 ^ 64) (h0 : [] ∉ S) :
    Pr{let M ← D}[M ∈ S∨M = []]≤win D (resign S)+S.length*(2*2⁻¹ ^ 256) := by
  have e1 : runWithRandomPermutation (nrGame triv kb (fun _ _ => ()) id (fun _ _ => ()) () D
      (resign S)) = Prod.fst <$> (simulateQ LRP (nrGame triv kb
        (fun _ _ => ()) id (fun _ _ => ()) () D (resign S))).run [] := rfl
  delta win; rw [e1, Functor.map_map]; delta nrGame
  simp only [triv, simulateQ_bind, StateT.run_bind, n3_run_liftM, simulateQ_pure, StateT.run_pure, pure_bind, bind_map_left, map_bind]
  rw [map_eq_bind_pure_comp]; refine n3_bind_add D _ _ _ fun M hM => ?_; by_cases hMS : M ∈ S∨M = []
  · simp only [Function.comp_apply, prEvent_pure_prop, hMS, ↓reduceIte]
    have h := nw S hS hSL hT M (hD M hM) (hMS.imp_right fun e => ⟨e, h0⟩); rw [prEvent_not_eq_one_sub] at h
    have h2 := tsub_le_iff_left.1 h
    simpa only [map_bind] using h2
  · simp only [Function.comp_apply, prEvent_pure_prop, hMS, ↓reduceIte]
    exact zero_le
theorem result :
    (∀ {Sd Pk Sk Rq Ms Sg Fg Ax : Type}
      (bs : Scheme Sd Pk Sk Rq (Option Sg) Fg)
      (enc : Pk → List UInt8) (rq : Ax → Ms → Rq) (tm : Digest256 → Ms)
      (mf : Ms → Sg → Fg) (a : Ax) (D : ProbComp (List UInt8))
      (A : Pk → Sg × Digest256 →
        OracleComp RandomPermutationOracles (Pk × (Sg × Digest256)))
      (n L k K S Q : ℕ), (∀ pk, (enc pk).length = n) → Function.Injective enc →
      n + L ≤ 135 → (∀ M ∈ support D, M.length ≤ L) →
      (∀ M, Pr{let x ← D}[x = M] ≤ Nrt.pw k) →
      (∀ sd, QueryCostAtMost (bs.generateKeys sd) permutationCallCost K) →
      (∀ sk r, QueryCostAtMost (bs.sign sk r) permutationCallCost S) →
      (∀ pk s, QueryCostAtMost (A pk s) permutationCallCost Q) →
      K + Q + S + 2 ≤ 2 ^ 64 →
      Nr.pT (runWithRandomPermutation (Nr.nrGame bs enc rq tm mf a D A)) ≤
        ((K + S + Q : ℕ) : ℝ≥0∞) * Nrt.pw k + ((S + Q + 2 : ℕ) : ℝ≥0∞) * Nrt.pw 256) ∧
    (∀ (D : ProbComp (List UInt8)) (S : List (List UInt8)), S.Nodup →
      (∀ m ∈ S, m.length ≤ 134) → [] ∉ S → (∀ M ∈ support D, M.length ≤ 134) →
      S.length + 3 ≤ 2 ^ 64 →
      ∃ (bs : Scheme Unit Bool Unit Unit (Option Unit) Unit) (enc : Bool → List UInt8)
        (A : Bool → Unit × Digest256 →
          OracleComp RandomPermutationOracles (Bool × (Unit × Digest256))),
        (∀ pk s, QueryCostAtMost (A pk s) permutationCallCost (S.length + 1)) ∧
        Pr{let M ← D}[M ∈ S ∨ M = []] ≤
          Nr.pT (runWithRandomPermutation (Nr.nrGame bs enc (fun _ _ => ()) id (fun _ _ => ()) () D A)) +
            S.length * (2 * Nrt.pw 256)) := by
  refine ⟨fun bs enc rq tm mf a D A n L k K S Q h1 h2 h3 h4 h5 h6 h7 h9 h10 =>
    up bs enc rq tm mf a D A n L k K S Q h1 h2 h3 h4 h5 h6 h7 h9 h10, ?_⟩
  intro D S hS hSL h0 hD hT
  exact ⟨Nrt.triv, Nrt.kb, Nrt.resign S, Nrt.cost S hSL,
    lo D S hS hSL hD (by omega) h0⟩
end Nr2
