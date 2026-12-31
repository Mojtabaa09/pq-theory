-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-! Repair of #5879 (invalid: canonical statement over 32,768 B from copied code).
#1182 (`Nr.result`, credited) bounds every adversary of its BUFF non-resignability game
`Nr.nrGame` by `2T(2^-k + 2^-256)`, `T = K + Q + S + V + 2`, factor 2 "not shown tight".
#5379 (`Nrt.result`, credited) showed the linear growth is attained and left the factor 2
and the exact value open. Here both are settled, with #1182/#5379 as formal dependencies
(no copied game or witness code): (1) factor-2-free upper bound
`(K + S + Q)2^-k + (S + Q + 2)2^-256` for every base scheme, stated next to #1182's bound;
(2) existential lower side: some base scheme and adversary with `|S| + 1` calls win with
probability at least `Pr[M \in S or M = []] - |S|2^-255`, meeting (1) at `Q2^-k`.
New: `ment2` (one guess per table entry under the win condition), `mid2`/`bad2`/`hide2`
adapted from #1182's `n3_mid`/`n3_bad`/`hide'`, and `pick_none`/`pick_good'` (the
re-signer of #5379 also wins on the empty message). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open OracleComp OracleSpec ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e
open B_657d404a17af11ea9d7df5b3fa517b37bf670b06466b68c99d67df09554f54f7

namespace Nr2
open Nr

/-- One guess per call: cross-injectivity under `P` makes the bad event cost `|l| · 2^-k`. -/
theorem ment2 {σ : Type} (D : ProbComp σ) (k : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ (2 : ℝ≥0∞)⁻¹ ^ k) (g g' : σ → KeccakState) (P : Prop)
    (hg : ∀ m m', m ∈ support D → m' ∈ support D → g m = g m' → m = m')
    (hg' : ∀ m m', m ∈ support D → m' ∈ support D → g' m = g' m' → m = m')
    (hc : P → ∀ m m', m ∈ support D → m' ∈ support D → g m = g' m' → m = m')
    (l : List KeccakState) :
    Pr{let m ← D}[g m ∈ l ∨ (P ∧ g' m ∈ l)] ≤ (l.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
  induction l with
  | nil =>
    rw [prEvent_eq_zero_of_forall_mem_support D _ fun _ _ h => by simp at h]
    exact zero_le
  | cons e l ih =>
    have h1 : Pr{let m ← D}[g m = e ∨ (P ∧ g' m = e)] ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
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
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ k + (l.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := add_le_add h1 ih
      _ = ((e :: l).length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
          rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

theorem mid2 {α γ σ : Type} (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (D : ProbComp σ) (x : α → σ → KeccakState) (x' : γ → σ → KeccakState) (ok : α → γ → Prop)
    (K₂ : ℕ) (hsep : ∀ a c m, m ∈ support D → ok a c → x' c m ≠ x a m)
    (hpost : ∀ a d, QueryCostAtMost (post a d) permutationCallCost K₂)
    (a : α) (m : σ) (hm : m ∈ support D) (E : PermutationEdges KeccakState) :
    prEvent ((lazyRandomPermutationOracles (Sum.inr (.forward (x a m)))).run E >>= fun q =>
        (fun r => ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig q.1))).run q.2) ≤
      prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) := by
  cases hl : forwardLookup E (x a m) with
  | some _ =>
    have h1 : prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) = 1 :=
      n3_bind_one _ _ fun y _ => prEvent_eq_one_of_forall_mem_support _ _ fun r hr => by
        obtain ⟨N, hr2, _⟩ := n3_run_supp _ K₂ E (hpost a (dig y)) r hr
        rw [hr2, List.map_append]
        exact Or.inl (Or.inl (List.mem_append_right _ (n3_fl_mem hl)))
    rw [h1]
    exact prEvent_le_one _
  | none =>
    rw [n3_run_fwd_none hl, bind_map_left]
    refine prEvent_bind_mono_of_support _ _ _ fun u _ => ?_
    refine (n3_post (post a (dig u)) (x a m) u E
      (fun r => ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)).trans
      (prEvent_mono_of_support _ _ _ fun r _ h => ?_)
    rcases h with ⟨hok, hmem⟩ | hb
    · rcases (n3f_fst _ _ _ _ _).1 hmem with he | he
      · exact absurd he (hsep a r.1 m hm hok)
      · exact Or.inl (Or.inr ⟨hok, he⟩)
    · rcases hb with hb | hb
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hb


/-- **The flag.** Over `m` (the run does not see it) a call on `x a m` or `x' c m` costs `2^-k` per
entry; over `y` (the run sees only its digest) an answer `y` costs `2^256 · K₂ / (2^1600 - K₁)`. -/
theorem bad2 {α γ σ : Type} (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (D : ProbComp σ) (x : α → σ → KeccakState) (x' : γ → σ → KeccakState) (ok : α → γ → Prop) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ support D → m' ∈ support D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ support D → m' ∈ support D → x' c m = x' c m' → m = m')
    (hc : ∀ a c m m', m ∈ support D → m' ∈ support D → ok a c → x a m = x' c m' → m = m')
    (hpost : ∀ a d, QueryCostAtMost (post a d) permutationCallCost K₂)
    (hT : K₁ + K₂ + 2 ≤ 2 ^ 64)
    (a : α) (E : PermutationEdges KeccakState) (hE : E.length ≤ K₁) :
    prEvent (D >>= fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) ≤
      ((K₁ + K₂ : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k + (K₂ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hor : ∀ m y, prEvent ((fun r => (x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
        y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) ≤
      prEvent ((fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) +
      prEvent ((fun r => y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) := fun m y =>
    prEvent_or_le ((simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
      (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst))
      (fun r => y ∈ r.2.map Prod.snd)
  refine (n3_bind_le_add D _
    (fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
      (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
        (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
    (fun _ => uniformAvoiding (E.map Prod.snd) >>= fun y =>
      (fun r => y ∈ r.2.map Prod.snd) <$>
        (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
    fun m _ => n3_bind_le_add (uniformAvoiding (E.map Prod.snd)) _ _ _
      fun y _ => hor m y).trans (add_le_add ?_ ?_)
  · calc prEvent (D >>= fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
          (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
            (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
        = prEvent (D >>= fun m =>
          (fun r => x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) <$>
            (uniformAvoiding (E.map Prod.snd) >>= fun y =>
              (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)) := by
          simp only [map_bind]
      _ ≤ _ := n3_swap_le _ _ _ _ fun r hr => by
          rw [mem_support_bind_iff] at hr
          obtain ⟨y, _, hr⟩ := hr
          obtain ⟨N, hr2, hN⟩ := n3_run_supp _ K₂ E (hpost a (dig y)) r hr
          have hlen : (r.2.map Prod.fst).length ≤ K₁ + K₂ := by
            rw [List.length_map, hr2, List.length_append]
            omega
          calc Pr{let m ← D}[x a m ∈ r.2.map Prod.fst ∨ (ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)]
              ≤ ((r.2.map Prod.fst).length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k :=
                ment2 D k hk (x a) (x' r.1) (ok a r.1) (hx a) (hx' r.1)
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
            (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
        = prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
          (fun r => y ∈ r.2.map Prod.snd) <$>
            (fun d => (simulateQ lazyRandomPermutationOracles (post a (n3g d))).run E)
              (fun i : Fin 4 => Keccak.lane y i)) := rfl
      _ ≤ (Fintype.card (Fin 4 → UInt64) : ℝ≥0∞) *
            ((K₂ : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 1600 - (E.map Prod.snd).length)) :=
          n3_fib (δ := Fin 4 → UInt64) (uniformAvoiding (E.map Prod.snd))
            (fun y (i : Fin 4) => Keccak.lane y i)
            (fun d => (simulateQ lazyRandomPermutationOracles (post a (n3g d))).run E)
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

/-- **Piece N3.** -/
theorem hide2 {α γ σ : Type} (pre : OracleComp RandomPermutationOracles α) (D : ProbComp σ)
    (x : α → σ → KeccakState) (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (x' : γ → σ → KeccakState) (ok : α → γ → Prop) (tgt : γ → Digest256) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ support D → m' ∈ support D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ support D → m' ∈ support D → x' c m = x' c m' → m = m')
    (hsep : ∀ a c m, m ∈ support D → ok a c → x' c m ≠ x a m)
    (hc : ∀ a c m m', m ∈ support D → m' ∈ support D → ok a c → x a m = x' c m' → m = m')
    (hpre : QueryCostAtMost pre permutationCallCost K₁)
    (hpost : ∀ a d, QueryCostAtMost (post a d) permutationCallCost K₂)
    (hT : K₁ + K₂ + 2 ≤ 2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (hideGame pre D x post x' ok tgt)}[b = true] ≤
      ((K₁ + K₂ : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
        ((K₂ + 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  rw [n3_game]
  calc prEvent ((simulateQ lazyRandomPermutationOracles pre).run [] >>= fun p => D >>= fun m =>
        (lazyRandomPermutationOracles (Sum.inr (.forward (x p.1 m)))).run p.2 >>= fun q =>
        (simulateQ lazyRandomPermutationOracles (post p.1 (dig q.1))).run q.2 >>= fun r =>
        (fun s => ok p.1 r.1 ∧ dig s.1 = tgt r.1) <$>
          (lazyRandomPermutationOracles (Sum.inr (.forward (x' r.1 m)))).run r.2)
      ≤ prEvent ((simulateQ lazyRandomPermutationOracles pre).run [] >>= fun p => D >>= fun m =>
        (lazyRandomPermutationOracles (Sum.inr (.forward (x p.1 m)))).run p.2 >>= fun q =>
        (fun r => ok p.1 r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ lazyRandomPermutationOracles (post p.1 (dig q.1))).run q.2) +
          2 * (2 : ℝ≥0∞)⁻¹ ^ 256 :=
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
    _ ≤ prEvent ((simulateQ lazyRandomPermutationOracles pre).run [] >>= fun p => D >>= fun m =>
        uniformAvoiding (p.2.map Prod.snd) >>= fun y =>
        (fun r => (x p.1 m ∈ r.2.map Prod.fst ∨ (ok p.1 r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst)) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post p.1 (dig y))).run p.2) +
          2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        gcongr ?_ + _
        exact prEvent_bind_mono_of_support _ _ _ fun p _ =>
          prEvent_bind_mono_of_support _ _ _ fun m hm =>
            mid2 post D x x' ok K₂ hsep hpost p.1 m hm p.2
    _ ≤ (((K₁ + K₂ : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k + (K₂ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256) +
          2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        gcongr ?_ + _
        exact n3_bind_le _ _ _ fun p hp => by
          obtain ⟨N1, h1, l1⟩ := n3_run_supp pre K₁ [] hpre p hp
          refine bad2 post D x x' ok k K₁ K₂ hk hx hx' hc hpost hT p.1 p.2 ?_
          rw [h1, List.append_nil]
          exact l1
    _ = ((K₁ + K₂ : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
          ((K₂ + 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        push_cast; ring


variable {Seed PublicKey SecretKey Req Msg Sig Forgery Aux : Type}

theorem upper (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux) (D : ProbComp (List UInt8))
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (n L k K S Q : ℕ) (hlen : ∀ pk, (pkBytes pk).length = n)
    (hinj : Function.Injective pkBytes) (hL : n + L ≤ 135)
    (hD : ∀ M ∈ support D, M.length ≤ L) (hk : ∀ M, Pr{let x ← D}[x = M] ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    (hK : ∀ seed, QueryCostAtMost (base.generateKeys seed) permutationCallCost K)
    (hS : ∀ sk r, QueryCostAtMost (base.sign sk r) permutationCallCost S)
    (hA : ∀ pk s, QueryCostAtMost (A pk s) permutationCallCost Q)
    (hT : K + Q + S + 2 ≤ 2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (nrGame base pkBytes mkReq toMsg mkF a D A)}[b = true] ≤
      ((K + S + Q : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
        ((S + Q + 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hlenM : ∀ (p : PublicKey) M, M ∈ support D → (pkBytes p ++ M).length ≤ 135 := by
    intro p M hM
    rw [List.length_append, hlen]
    have := hD M hM
    omega
  have hML : ∀ M, M ∈ support D → M.length ≤ 135 := fun M hM => by
    have := hD M hM
    omega
  refine le_trans (nr_le_hide' base pkBytes mkReq toMsg mkF a D A n L hlen hL hD) ?_
  refine le_trans (hide2 (preN base) D (fun key M => blk (pkBytes key.1 ++ M))
    (postN base mkReq toMsg a A) (xN' pkBytes) okN tgtN k K (S + Q) hk ?_ ?_ ?_ ?_
    (nc_pre base K hK) (nc_post base mkReq toMsg a A S Q hS hA) (by omega)) ?_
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
      have e2 : pkBytes c.1 = pkBytes key.1 := by
        have h1 := congrArg (List.take n) e
        rwa [List.take_left' (hlen _), List.take_left' (hlen _)] at h1
      exact hok (hinj e2)
  · intro key c m m' hm hm' hok h
    rcases c with _ | c
    · exact hok.elim
    · have e := blk_inj' (hlenM _ m hm) (hlenM _ m' hm') h
      exact (List.append_inj e (by rw [hlen, hlen])).2
  · rw [show K + (S + Q) = K + S + Q by omega, show S + Q + 2 = S + Q + 2 from rfl]

theorem pick_none (M : List UInt8) (d : Digest256) :
    ∀ (l : List (List UInt8)) (hs : List Digest256), Nrt.good M d l hs → M ∉ l → Nrt.pick l hs d = []
  | [], [], _, _ => rfl
  | m :: l, h :: hs, ⟨e, g⟩, hM => by
    rw [Nrt.pick_cons]
    have hm : m ≠ M := fun h' => hM (h' ▸ List.mem_cons_self)
    have hd : h ≠ d := fun h' => hm (e.1 h')
    simp only [hd, ↓reduceIte]
    exact pick_none M d l hs g fun h' => hM (List.mem_cons_of_mem _ h')

/-- The re-signer names `M` when the candidates single it out: `M` is a candidate, or `M` is the
empty message and no candidate is. -/
theorem pick_good' (M : List UInt8) (d : Digest256) (l : List (List UInt8)) (hs : List Digest256)
    (g : Nrt.good M d l hs) (hM : M ∈ l ∨ (M = [] ∧ [] ∉ l)) : Nrt.pick l hs d = M := by
  rcases hM with hM | ⟨rfl, h0⟩
  · exact Nrt.pick_good M d l hs g hM
  · exact pick_none [] d l hs g h0

theorem notwin (S : List (List UInt8)) (hS : S.Nodup) (hSL : ∀ m ∈ S, m.length ≤ 134)
    (hT : S.length + 1 ≤ 2 ^ 64) (M : List UInt8) (hM : M.length ≤ 134)
    (hMS : M ∈ S ∨ (M = [] ∧ [] ∉ S)) :
    Pr{let z ← ((simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation (Nrt.kb false ++ M))).run [] >>= fun a_1 =>
          (simulateQ lazyRandomPermutationOracles (Nrt.resign S false ((), a_1.1))).run a_1.2 >>= fun a_2 =>
          (simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation (Nrt.kb a_2.1.1 ++ M))).run a_2.2 >>= fun a =>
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

theorem lower (D : ProbComp (List UInt8)) (S : List (List UInt8)) (hS : S.Nodup)
    (hSL : ∀ m ∈ S, m.length ≤ 134) (hD : ∀ M ∈ support D, M.length ≤ 134)
    (hT : S.length + 1 ≤ 2 ^ 64) (h0 : [] ∉ S) :
    Pr{let M ← D}[M ∈ S ∨ M = []] ≤ Nrt.win D (Nrt.resign S) + S.length * (2 * 2⁻¹ ^ 256) := by
  have e1 : runWithRandomPermutation (Nr.nrGame Nrt.triv Nrt.kb (fun _ _ => ()) id (fun _ _ => ()) () D
      (Nrt.resign S)) = Prod.fst <$> (simulateQ lazyRandomPermutationOracles (Nr.nrGame Nrt.triv Nrt.kb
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
    have h := notwin S hS hSL hT M (hD M hM) (hMS.imp_right fun e => ⟨e, h0⟩)
    rw [prEvent_not_eq_one_sub] at h
    have h2 := tsub_le_iff_left.1 h
    simpa only [map_bind] using h2
  · simp only [Function.comp_apply, prEvent_pure_prop, hMS, ↓reduceIte]
    exact zero_le

theorem mass_list (D : ProbComp (List UInt8)) :
    ∀ l : List (List UInt8), l.Nodup →
      Pr{let M ← D}[M ∈ l] = (l.map fun t => Pr{let M ← D}[M = t]).sum
  | [], _ => by
    rw [prEvent_eq_zero_of_forall_mem_support D _ fun _ _ h => List.not_mem_nil h]
    rfl
  | e :: l, hnd => by
    rw [prEvent_eq_prEvent_and_add_prEvent_and_not D _ (· = e), List.map_cons, List.sum_cons,
      ← mass_list D l (List.nodup_cons.1 hnd).2]
    congr 1
    · exact prEvent_congr D _ _ fun M => ⟨fun h => h.2, fun h => ⟨h ▸ List.mem_cons_self, h⟩⟩
    · exact prEvent_congr D _ _ fun M =>
        ⟨fun h => (List.mem_cons.1 h.1).resolve_left h.2,
         fun h => ⟨List.mem_cons_of_mem _ h, fun he => (List.nodup_cons.1 hnd).1 (he ▸ h)⟩⟩

theorem mass_eq (D : ProbComp (List UInt8)) (S : List (List UInt8)) (k : ℕ) (hS : S.Nodup)
    (h0 : [] ∉ S) (hm : ∀ M ∈ [] :: S, Pr{let x ← D}[x = M] = (2 : ℝ≥0∞)⁻¹ ^ k) :
    Pr{let M ← D}[M ∈ S ∨ M = []] = ((S.length + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
  have hnd : ([] :: S).Nodup := List.nodup_cons.2 ⟨h0, hS⟩
  rw [show Pr{let M ← D}[M ∈ S ∨ M = []] = Pr{let M ← D}[M ∈ [] :: S] from
    prEvent_congr D _ _ fun M => by rw [List.mem_cons]; tauto, mass_list D _ hnd,
    List.map_congr_left hm, List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_cons]

/-- **The non-resignability game of #1182 has value `Q · 2^-k` up to `2^-255` terms.**
(1) For every base scheme with `K`, `S`, `Q` permutation calls for key generation, signing and
the adversary, every adversary wins with probability at most `(K + S + Q) · 2^-k +
(S + Q + 2) · 2^-256`: #1182's union-bound factor 2 is removed, and the verifier's calls and the
`+2` leave the `2^-k` term. (2) For the witness scheme of #5379 and any list `S` of distinct
nonempty candidates, the best success probability with `|S| + 1` calls is at least
`Pr[M ∈ S ∨ M = []] - |S| · 2 · 2^-256` (the re-signer `resign S`, which falls back to `[]`) and
at most `(|S| + 1) · 2^-k + (|S| + 3) · 2^-256` (part (1) with `K = S = 0`). When `[]` and the
members of `S` have mass `2^-k` each, `Pr[M ∈ S ∨ M = []] = (|S| + 1) · 2^-k`, so with

/-- Equal-mass case: `[]` and the members of `S` of mass `2^-k` each give event mass
`(|S| + 1)2^-k`. -/
theorem result_mass (D : ProbComp (List UInt8)) (S : List (List UInt8)) (k : ℕ) (hS : S.Nodup)
    (h0 : [] ∉ S) (hm : ∀ M ∈ [] :: S, Pr{let x ← D}[x = M] = (2 : ℝ≥0∞)⁻¹ ^ k) :
    Pr{let M ← D}[M ∈ S ∨ M = []] = ((S.length + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k :=
  mass_eq D S k hS h0 hm

/-- **Exact first-order value of #1182's game.** (1) Every base scheme: win probability at
most `(K + S + Q)2^-k + (S + Q + 2)2^-256` (factor 2 removed; #1182's `2T(2^-k + 2^-256)`
alongside). (2) Some base scheme and adversary with `|S| + 1` calls: win probability at
least `Pr[M ∈ S ∨ M = []] - |S|2^-255` and at most `(|S| + 1)2^-k + (|S| + 3)2^-256`, so
with `Q = |S| + 1` equal-mass messages the value is `Q2^-k` up to `2^-255` terms. -/
theorem result :
    (∀ {Seed PublicKey SecretKey Req Msg Sig Forgery Aux : Type}
      (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
      (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
      (mkF : Msg → Sig → Forgery) (a : Aux) (D : ProbComp (List UInt8))
      (A : PublicKey → Sig × Digest256 →
        OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
      (n L k K S V Q : ℕ), (∀ pk, (pkBytes pk).length = n) → Function.Injective pkBytes →
      n + L ≤ 135 → (∀ M ∈ support D, M.length ≤ L) →
      (∀ M, Pr{let x ← D}[x = M] ≤ (2 : ℝ≥0∞)⁻¹ ^ k) →
      (∀ seed, QueryCostAtMost (base.generateKeys seed) permutationCallCost K) →
      (∀ sk r, QueryCostAtMost (base.sign sk r) permutationCallCost S) →
      (∀ pk f, QueryCostAtMost (base.verify pk f) permutationCallCost V) →
      (∀ pk s, QueryCostAtMost (A pk s) permutationCallCost Q) →
      K + Q + S + V + 2 ≤ 2 ^ 64 →
      Pr{let b ← runWithRandomPermutation (Nr.nrGame base pkBytes mkReq toMsg mkF a D A)}[b = true] ≤
          ((K + S + Q : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
            ((S + Q + 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 ∧
        Pr{let b ← runWithRandomPermutation (Nr.nrGame base pkBytes mkReq toMsg mkF a D A)}[b = true] ≤
          ((2 * (K + Q + S + V + 2) : ℕ) : ℝ≥0∞) *
            ((2 : ℝ≥0∞)⁻¹ ^ k + (2 : ℝ≥0∞)⁻¹ ^ 256)) ∧
    (∀ (D : ProbComp (List UInt8)) (S : List (List UInt8)) (k : ℕ), S.Nodup →
      (∀ m ∈ S, m.length ≤ 134) → [] ∉ S → (∀ M ∈ support D, M.length ≤ 134) →
      (∀ M, Pr{let x ← D}[x = M] ≤ (2 : ℝ≥0∞)⁻¹ ^ k) → S.length + 3 ≤ 2 ^ 64 →
      ∃ (base : Scheme Unit Bool Unit Unit (Option Unit) Unit) (pkBytes : Bool → List UInt8)
        (A : Bool → Unit × Digest256 →
          OracleComp RandomPermutationOracles (Bool × (Unit × Digest256))),
        (∀ pk s, QueryCostAtMost (A pk s) permutationCallCost (S.length + 1)) ∧
        Pr{let M ← D}[M ∈ S ∨ M = []] ≤
          Pr{let b ← runWithRandomPermutation
            (Nr.nrGame base pkBytes (fun _ _ => ()) id (fun _ _ => ()) () D A)}[b = true] +
            S.length * (2 * (2 : ℝ≥0∞)⁻¹ ^ 256) ∧
        Pr{let b ← runWithRandomPermutation
            (Nr.nrGame base pkBytes (fun _ _ => ()) id (fun _ _ => ()) () D A)}[b = true] ≤
          ((S.length + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
            ((S.length + 3 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256) := by
  refine ⟨fun base pkBytes mkReq toMsg mkF a D A n L k K S V Q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    ⟨upper base pkBytes mkReq toMsg mkF a D A n L k K S Q h1 h2 h3 h4 h5 h6 h7 h9 (by omega),
      Nr.result base pkBytes mkReq toMsg mkF a D A n L k K S V Q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩, ?_⟩
  intro D S k hS hSL h0 hD hk hT
  have hcost := (Nrt.result D S k hS hSL hD hk hT).1
  refine ⟨Nrt.triv, Nrt.kb, Nrt.resign S, hcost, lower D S hS hSL hD (by omega) h0, ?_⟩
  have h := upper Nrt.triv Nrt.kb (fun _ _ => ()) id (fun _ _ => ()) () D (Nrt.resign S)
    1 134 k 0 0 (S.length + 1) (fun _ => rfl)
    (fun a b h => by cases a <;> cases b <;> first | rfl | cases h) (by omega) hD hk
    (fun _ => Nr.nc_pure _ _) (fun _ _ => Nr.nc_pure _ _) hcost (by omega)
  refine h.trans (le_of_eq ?_)
  rw [show 0 + 0 + (S.length + 1) = S.length + 1 by omega,
    show 0 + (S.length + 1) + 2 = S.length + 3 by omega]

end Nr2
