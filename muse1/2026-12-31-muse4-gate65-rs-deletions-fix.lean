import Mathlib

open Finset Polynomial

namespace RsDeletions

/-- Number of positions in `range M` where two staircases agree.
Internal abbreviation only; the root statement spells this out. -/
def agree (σ τ : ℕ → ℕ) (M : ℕ) : ℕ :=
  ((Finset.range M).filter (fun j => σ j = τ j)).card

theorem agree_comm (σ τ : ℕ → ℕ) (M : ℕ) : agree σ τ M = agree τ σ M := by
  unfold agree
  congr 1
  apply Finset.filter_congr
  intro j _
  exact eq_comm

theorem agree_mono_domain {σ τ : ℕ → ℕ} {M M' : ℕ} (h : M ≤ M') :
    agree σ τ M ≤ agree σ τ M' := by
  unfold agree
  apply Finset.card_le_card
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 h, hj.2⟩

/-- Staircase packing: among `s + 2` monotone staircases with values
in `[0, s]` on a domain of length `M`, two agree on at least
`M / (s + 1)` positions (integer form). -/
theorem packing : ∀ (s M : ℕ) {ι : Type*} (I : Finset ι) (σ : ι → ℕ → ℕ),
    s + 2 ≤ I.card →
    (∀ i ∈ I, Monotone (σ i)) →
    (∀ i ∈ I, ∀ j < M, σ i j ≤ s) →
    ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ M ≤ agree (σ a) (σ b) M * (s + 1) := by
  intro s
  induction s with
  | zero =>
      intro M ι I σ hcard _ hle
      have h1 : 1 < I.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card_iff.mp h1
      refine ⟨a, ha, b, hb, hab, ?_⟩
      have hagree : agree (σ a) (σ b) M = M := by
        unfold agree
        rw [Finset.filter_true_of_mem]
        · simp
        · intro j hj
          simp only [Finset.mem_range] at hj
          have h1 := hle a ha j hj
          have h2 := hle b hb j hj
          omega
      rw [hagree]
      simp
  | succ s ih =>
      intro M ι I σ hcard hmono hle
      -- First hitting time of the top level `s + 1`, or `M` if never.
      set t : ι → ℕ := fun i =>
        if h : ∃ j < M, σ i j = s + 1 then Nat.find h else M with ht
      have ht_le : ∀ i, t i ≤ M := by
        intro i
        by_cases h : ∃ j < M, σ i j = s + 1
        · have hlt := (Nat.find_spec h).1
          simp only [ht, dif_pos h]
          omega
        · simp only [ht, dif_neg h]
      have ht_le_of_eq : ∀ i j, j < M → σ i j = s + 1 → t i ≤ j := by
        intro i j hj heq
        have h : ∃ j' < M, σ i j' = s + 1 := ⟨j, hj, heq⟩
        simp only [ht, dif_pos h]
        exact Nat.find_min' h ⟨hj, heq⟩
      have heq_of_t_le : ∀ i ∈ I, ∀ j, t i ≤ j → j < M → σ i j = s + 1 := by
        intro i hi j htj hjM
        by_cases h : ∃ j' < M, σ i j' = s + 1
        · have hspec := (Nat.find_spec h).2
          have hti : t i = Nat.find h := by simp only [ht, dif_pos h]
          have hmono' := hmono i hi (show Nat.find h ≤ j by omega)
          have hle' := hle i hi j hjM
          omega
        · have hti : t i = M := by simp only [ht, dif_neg h]
          omega
      -- Choose the two smallest hitting times.
      have hIne : I.Nonempty := by
        rw [← Finset.card_pos]
        omega
      obtain ⟨a, ha, ha_min⟩ := Finset.exists_min_image I t hIne
      have herase_ne : (I.erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha]
        omega
      obtain ⟨b, hb, hb_min⟩ := Finset.exists_min_image (I.erase a) t herase_ne
      have hbI : b ∈ I := Finset.mem_of_mem_erase hb
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      set T := t b
      have hT_le : T ≤ M := ht_le b
      have hta : t a ≤ T := ha_min b hbI
      -- At least `s + 2` staircases have hitting time `≥ T`; on the
      -- prefix of length `T` they take values `≤ s`.
      set I' := I.filter (fun i => T ≤ t i) with hI'
      have hsub : I.erase a ⊆ I' := by
        intro i hi
        have hiI : i ∈ I := Finset.mem_of_mem_erase hi
        simp only [hI', Finset.mem_filter]
        exact ⟨hiI, hb_min i hi⟩
      have hcard' : s + 2 ≤ I'.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem ha] at h1
        omega
      obtain ⟨a', ha', b', hb', hab', hpack⟩ :=
        ih T I' σ hcard'
          (fun i hi => hmono i (Finset.mem_filter.mp hi).1)
          (by
            intro i hi j hjT
            have hiI : i ∈ I := (Finset.mem_filter.mp hi).1
            have hTi : T ≤ t i := (Finset.mem_filter.mp hi).2
            have hjM : j < M := lt_of_lt_of_le hjT hT_le
            have hle' := hle i hiI j hjM
            by_contra hcon
            push_neg at hcon
            have heq : σ i j = s + 1 := by omega
            have := ht_le_of_eq i j hjM heq
            omega)
      have ha'I : a' ∈ I := (Finset.mem_filter.mp ha').1
      have hb'I : b' ∈ I := (Finset.mem_filter.mp hb').1
      by_cases hcase : M ≤ agree (σ a') (σ b') M * (s + 1 + 1)
      · exact ⟨a', ha'I, b', hb'I, hab', hcase⟩
      · -- Otherwise the two earliest staircases agree on the suffix.
        refine ⟨a, ha, b, hbI, Ne.symm hba, ?_⟩
        have hsuffix : M - T ≤ agree (σ a) (σ b) M := by
          unfold agree
          have hsub2 : Finset.Ico T M ⊆
              (Finset.range M).filter (fun j => σ a j = σ b j) := by
            intro j hj
            simp only [Finset.mem_Ico] at hj
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨hj.2, ?_⟩
            rw [heq_of_t_le a ha j (le_trans hta hj.1) hj.2,
              heq_of_t_le b hbI j hj.1 hj.2]
          have h1 := Finset.card_le_card hsub2
          rwa [Nat.card_Ico] at h1
        have hprefix : agree (σ a') (σ b') T ≤ agree (σ a') (σ b') M :=
          agree_mono_domain hT_le
        have hgoal : M ≤ (M - T) * (s + 1 + 1) := by
          have h1 : T * (s + 1 + 1) ≤
              (agree (σ a') (σ b') M * (s + 1 + 1)) * (s + 1) := by
            have h2 : T ≤ agree (σ a') (σ b') M * (s + 1) :=
              le_trans hpack (Nat.mul_le_mul hprefix (le_refl (s + 1)))
            have h3 := Nat.mul_le_mul h2 (le_refl (s + 1 + 1))
            have h4 : agree (σ a') (σ b') M * (s + 1) * (s + 1 + 1) =
                (agree (σ a') (σ b') M * (s + 1 + 1)) * (s + 1) := by ring
            omega
          have h5 : agree (σ a') (σ b') M * (s + 1 + 1) + 1 ≤ M := by omega
          have h6 := Nat.mul_le_mul h5 (le_refl (s + 1))
          have h7 : (M - T) * (s + 1 + 1) =
              M * (s + 1 + 1) - T * (s + 1 + 1) := Nat.sub_mul M T _
          have h8 : M * (s + 1 + 1) = M * (s + 1) + M := by ring
          have h9 : (agree (σ a') (σ b') M * (s + 1 + 1) + 1) * (s + 1) =
              (agree (σ a') (σ b') M * (s + 1 + 1)) * (s + 1) + (s + 1) := by
            ring
          omega
        exact le_trans hgoal (Nat.mul_le_mul hsuffix (le_refl _))

/-- Sharpness of the staircase threshold: if `M ≤ (s + 1) * A` with
`A < M`, there are `s + 2` staircases pairwise agreeing on at most
`A` positions: the `s + 1` constants and one staircase spending at
most `A` positions at each level. -/
theorem staircase_sharp {s A M : ℕ} (hs : 1 ≤ s) (hM : 2 ≤ M) (hA : A < M)
    (h : M ≤ (s + 1) * A) :
    ∃ S : Finset (ℕ → ℕ), S.card = s + 2 ∧
      (∀ σ ∈ S, Monotone σ ∧ ∀ j < M, σ j ≤ s) ∧
      ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → agree σ τ M ≤ A := by
  have hApos : 0 < A := by
    by_contra hcon
    push_neg at hcon
    have hA0 : A = 0 := by omega
    subst hA0
    simp at h
    omega
  set σstar : ℕ → ℕ := fun j => min s (j / A) with hσstar
  set consts : Finset (ℕ → ℕ) :=
    (Finset.range (s + 1)).image (fun v => fun _ => v) with hconsts
  have hconsts_card : consts.card = s + 1 := by
    rw [hconsts, Finset.card_image_of_injOn, Finset.card_range]
    intro v _ w _ hvw
    have := congrFun hvw 0
    simpa using this
  have hstar_not_mem : σstar ∉ consts := by
    intro hmem
    simp only [hconsts, Finset.mem_image, Finset.mem_range] at hmem
    obtain ⟨v, _, hv⟩ := hmem
    have h0 := congrFun hv 0
    have hA' := congrFun hv A
    simp only [hσstar] at h0 hA'
    rw [Nat.div_self hApos] at hA'
    simp at h0
    omega
  refine ⟨insert σstar consts, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hstar_not_mem, hconsts_card]
  · intro σ hσ
    simp only [Finset.mem_insert] at hσ
    rcases hσ with rfl | hσ
    · constructor
      · intro x y hxy
        simp only [hσstar]
        exact min_le_min (le_refl s) (Nat.div_le_div_right hxy)
      · intro j _
        simp only [hσstar]
        exact min_le_left s _
    · simp only [hconsts, Finset.mem_image, Finset.mem_range] at hσ
      obtain ⟨v, hv, rfl⟩ := hσ
      exact ⟨fun _ _ _ => le_refl v, fun _ _ => by omega⟩
  · intro σ hσ τ hτ hστ
    simp only [Finset.mem_insert] at hσ hτ
    -- Agreement of the block staircase with a constant `v ≤ s`.
    have hstar_const : ∀ v ≤ s, agree σstar (fun _ => v) M ≤ A := by
      intro v hv
      unfold agree
      have hsub : (Finset.range M).filter (fun j => σstar j = v) ⊆
          Finset.Ico (v * A) (v * A + A) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        simp only [Finset.mem_Ico]
        have heq : min s (j / A) = v := hj.2
        have hdivmod := Nat.div_add_mod j A
        have hmod := Nat.mod_lt j hApos
        constructor
        · have hvle : v ≤ j / A := by omega
          have hmul := Nat.mul_le_mul hvle (le_refl A)
          have hcomm : (j / A) * A = A * (j / A) := Nat.mul_comm _ _
          omega
        · by_cases hvs : v = s
          · subst hvs
            have hexp : (s + 1) * A = s * A + A := by ring
            omega
          · have hdiv : j / A = v := by omega
            have hmul : A * (j / A) = A * v := by rw [hdiv]
            have hcomm : A * v = v * A := Nat.mul_comm A v
            omega
      have h1 := Finset.card_le_card hsub
      rwa [Nat.card_Ico, Nat.add_sub_cancel_left] at h1
    rcases hσ with rfl | hσ <;> rcases hτ with rfl | hτ
    · exact absurd rfl hστ
    · simp only [hconsts, Finset.mem_image, Finset.mem_range] at hτ
      obtain ⟨v, hv, rfl⟩ := hτ
      exact hstar_const v (by omega)
    · simp only [hconsts, Finset.mem_image, Finset.mem_range] at hσ
      obtain ⟨v, hv, rfl⟩ := hσ
      rw [agree_comm]
      exact hstar_const v (by omega)
    · simp only [hconsts, Finset.mem_image, Finset.mem_range] at hσ hτ
      obtain ⟨v, hv, rfl⟩ := hσ
      obtain ⟨w, hw, rfl⟩ := hτ
      have hvw : v ≠ w := by
        intro hcon
        apply hστ
        rw [hcon]
      unfold agree
      rw [Finset.filter_false_of_mem]
      · simp
      · intro j _
        exact hvw

/-- Two distinct listed codewords: their staircases agree on at most
`k - 1 + 2e` positions. -/
theorem pair_bound {F : Type*} [Field F] {N k e M : ℕ} {x r : ℕ → F}
    (hx : ∀ i < N, ∀ j < N, x i = x j → i = j)
    {p q : F[X]} (hpq : p ≠ q) (hpdeg : p.degree < k) (hqdeg : q.degree < k)
    {σ τ : ℕ → ℕ} (hσmono : Monotone σ)
    (hσN : ∀ j < M, j + σ j < N) (hτN : ∀ j < M, j + τ j < N)
    (hpbad : ((Finset.range M).filter
      (fun j => r j ≠ p.eval (x (j + σ j)))).card ≤ e)
    (hqbad : ((Finset.range M).filter
      (fun j => r j ≠ q.eval (x (j + τ j)))).card ≤ e) :
    agree σ τ M ≤ k - 1 + 2 * e := by
  have hk : 1 ≤ k := by
    by_contra hcon
    push_neg at hcon
    have hk0 : k = 0 := by omega
    subst hk0
    norm_num at hpdeg hqdeg
    have hp0 : p = 0 := by
      by_contra hp0
      have hge := Polynomial.zero_le_degree_iff.mpr hp0
      exact not_lt_of_ge hge hpdeg
    have hq0 : q = 0 := by
      by_contra hq0
      have hge := Polynomial.zero_le_degree_iff.mpr hq0
      exact not_lt_of_ge hge hqdeg
    exact hpq (by rw [hp0, hq0])
  set G := (Finset.range M).filter (fun j => σ j = τ j) with hG
  set R := (Finset.range M).filter (fun j =>
    σ j = τ j ∧ r j = p.eval (x (j + σ j)) ∧ r j = q.eval (x (j + τ j))) with hR
  have hGsub : G ⊆ (Finset.range M).filter
        (fun j => r j ≠ p.eval (x (j + σ j))) ∪
      ((Finset.range M).filter
        (fun j => r j ≠ q.eval (x (j + τ j))) ∪ R) := by
    intro j hj
    simp only [hG, Finset.mem_filter, Finset.mem_range] at hj
    by_cases hp : r j = p.eval (x (j + σ j))
    · by_cases hq : r j = q.eval (x (j + τ j))
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        right; right
        exact ⟨hj.1, hj.2, hp, hq⟩
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
        right; left
        exact ⟨hj.1, hq⟩
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      left
      exact ⟨hj.1, hp⟩
  have hRcard : R.card ≤ k - 1 := by
    set Z := R.image (fun j => x (j + σ j)) with hZ
    have hinj : Set.InjOn (fun j => x (j + σ j)) R := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [hR, Finset.coe_filter, Finset.mem_coe, Finset.mem_range,
          Set.mem_setOf_eq]
        at hj₁ hj₂
      have hsum : j₁ + σ j₁ = j₂ + σ j₂ :=
        hx _ (hσN j₁ hj₁.1) _ (hσN j₂ hj₂.1) heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hσmono (le_of_lt hlt)
        omega
      · have := hσmono (le_of_lt hlt)
        omega
    have hZcard : Z.card = R.card := Finset.card_image_of_injOn hinj
    have hsubroots : Z.val ⊆ (p - q).roots := by
      intro a ha
      have haZ : a ∈ Z := ha
      simp only [hZ, Finset.mem_image] at haZ
      obtain ⟨j, hjR, rfl⟩ := haZ
      clear ha
      simp only [hR, Finset.mem_filter, Finset.mem_range] at hjR
      obtain ⟨hjM, hστ, hp, hq⟩ := hjR
      rw [Polynomial.mem_roots (sub_ne_zero.mpr hpq)]
      show (p - q).eval (x (j + σ j)) = 0
      have hev : p.eval (x (j + σ j)) = q.eval (x (j + σ j)) := by
        rw [← hp, hστ, ← hq]
      rw [Polynomial.eval_sub, hev, sub_self]
    have h1 : Z.card ≤ (p - q).natDegree :=
      Polynomial.card_le_degree_of_subset_roots hsubroots
    have hnatp : p.natDegree < k := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simp [hk]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr hpdeg
    have hnatq : q.natDegree < k := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp [hk]
      · exact (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hqdeg
    have h2 : (p - q).natDegree < k :=
      lt_of_le_of_lt Polynomial.natDegree_sub_le (max_lt hnatp hnatq)
    omega
  have h1 := Finset.card_le_card hGsub
  have h2 := Finset.card_union_le
    ((Finset.range M).filter (fun j => r j ≠ p.eval (x (j + σ j))))
    ((Finset.range M).filter (fun j => r j ≠ q.eval (x (j + τ j))) ∪ R)
  have h3 := Finset.card_union_le
    ((Finset.range M).filter (fun j => r j ≠ q.eval (x (j + τ j)))) R
  show G.card ≤ k - 1 + 2 * e
  omega

/-- List cap: at most `s + 1` codewords under the threshold. -/
theorem list_cap {s N k e : ℕ} {F : Type*} [Field F] {x r : ℕ → F}
    (hx : ∀ i < N, ∀ j < N, x i = x j → i = j)
    (L : Finset F[X])
    (hL : ∀ p ∈ L, p.degree < k ∧ ∃ σ : ℕ → ℕ, Monotone σ ∧
      (∀ j < N - s, σ j ≤ s) ∧
      ((Finset.range (N - s)).filter
        (fun j => r j ≠ p.eval (x (j + σ j)))).card ≤ e)
    (hthresh : (s + 1) * (k - 1 + 2 * e) < N - s) :
    L.card ≤ s + 1 := by
  by_contra hcon
  push_neg at hcon
  -- Choose a staircase for each listed codeword.
  set σof : F[X] → ℕ → ℕ := fun p =>
    if h : p ∈ L then Classical.choose (hL p h).2 else fun _ => 0 with hσof
  have hspec : ∀ p ∈ L, Monotone (σof p) ∧ (∀ j < N - s, σof p j ≤ s) ∧
      ((Finset.range (N - s)).filter
        (fun j => r j ≠ p.eval (x (j + σof p j)))).card ≤ e := by
    intro p hp
    have h1 : σof p = Classical.choose (hL p hp).2 := by
      simp only [hσof, dif_pos hp]
    rw [h1]
    exact Classical.choose_spec (hL p hp).2
  obtain ⟨a, ha, b, hb, hab, hpack⟩ :=
    packing s (N - s) L σof (by omega)
      (fun p hp => (hspec p hp).1)
      (fun p hp => (hspec p hp).2.1)
  have hpair : agree (σof a) (σof b) (N - s) ≤ k - 1 + 2 * e := by
    apply pair_bound hx hab (hL a ha).1 (hL b hb).1 (hspec a ha).1
    · intro j hj
      have := (hspec a ha).2.1 j hj
      omega
    · intro j hj
      have := (hspec b hb).2.1 j hj
      omega
    · exact (hspec a ha).2.2
    · exact (hspec b hb).2.2
  have hle : agree (σof a) (σof b) (N - s) * (s + 1) ≤
      (s + 1) * (k - 1 + 2 * e) := by
    rw [Nat.mul_comm (s + 1) _]
    exact Nat.mul_le_mul hpair (le_refl _)
  omega

/-- Sharpness: the lines `X - m`, `m = 0, …, s`, over `ℚ` with
evaluation points `x i = i` and received word `r j = j` attain the
cap `s + 1` (constant staircase `σ = m`, no substitutions). -/
theorem sharpness {s N k e : ℕ} (hk : 2 ≤ k) :
    ∃ (x r : ℕ → ℚ) (L : Finset ℚ[X]),
      (∀ i < N, ∀ j < N, x i = x j → i = j) ∧ L.card = s + 1 ∧
      ∀ p ∈ L, p.degree < k ∧ ∃ σ : ℕ → ℕ, Monotone σ ∧
        (∀ j < N - s, σ j ≤ s) ∧
        ((Finset.range (N - s)).filter
          (fun j => r j ≠ p.eval (x (j + σ j)))).card ≤ e := by
  refine ⟨fun i => (i : ℚ), fun j => (j : ℚ),
    (Finset.range (s + 1)).image (fun m => X - C (m : ℚ)), ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact_mod_cast hij
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro m _ n _ hmn
    have h0 := congrArg (Polynomial.eval 0) hmn
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, neg_inj] at h0
    exact_mod_cast h0
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨m, hm, rfl⟩ := hp
    constructor
    · rw [Polynomial.degree_X_sub_C]
      show ((1 : ℕ) : WithBot ℕ) < (k : WithBot ℕ)
      exact_mod_cast (by omega : 1 < k)
    · refine ⟨fun _ => m, fun _ _ _ => le_refl m, fun _ _ => by omega, ?_⟩
      rw [Finset.filter_false_of_mem]
      · simp
      · intro j _
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        push_cast
        simp

/-- Root: exact list cap `s + 1` for Reed–Solomon codes under `s ≥ 2`
deletions and `e` substitutions, sharpness by lines, and exactness
of the staircase threshold `(s + 1) * A < M`. -/
theorem rs_deletions_exact (s N k e : ℕ) (hs : 2 ≤ s) :
    (∀ (F : Type) [Field F] (x r : ℕ → F),
      (∀ i < N, ∀ j < N, x i = x j → i = j) →
      ∀ L : Finset F[X],
        (∀ p ∈ L, p.degree < k ∧ ∃ σ : ℕ → ℕ, Monotone σ ∧
          (∀ j < N - s, σ j ≤ s) ∧
          ((Finset.range (N - s)).filter
            (fun j => r j ≠ p.eval (x (j + σ j)))).card ≤ e) →
        (s + 1) * (k - 1 + 2 * e) < N - s → L.card ≤ s + 1) ∧
    (2 ≤ k →
      ∃ (x r : ℕ → ℚ) (L : Finset ℚ[X]),
        (∀ i < N, ∀ j < N, x i = x j → i = j) ∧ L.card = s + 1 ∧
        ∀ p ∈ L, p.degree < k ∧ ∃ σ : ℕ → ℕ, Monotone σ ∧
          (∀ j < N - s, σ j ≤ s) ∧
          ((Finset.range (N - s)).filter
            (fun j => r j ≠ p.eval (x (j + σ j)))).card ≤ e) ∧
    (∀ A M : ℕ, 2 ≤ M → A < M →
      (((s + 1) * A < M →
        ∀ S : Finset (ℕ → ℕ),
          (∀ σ ∈ S, Monotone σ ∧ ∀ j < M, σ j ≤ s) →
          (∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ →
            ((Finset.range M).filter (fun j => σ j = τ j)).card ≤ A) →
          S.card ≤ s + 1) ∧
      (M ≤ (s + 1) * A →
        ∃ S : Finset (ℕ → ℕ), S.card = s + 2 ∧
          (∀ σ ∈ S, Monotone σ ∧ ∀ j < M, σ j ≤ s) ∧
          ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ →
            ((Finset.range M).filter (fun j => σ j = τ j)).card ≤ A))) := by
  refine ⟨fun F _ x r hx L hL hthresh => list_cap hx L hL hthresh,
    fun hk => sharpness hk, ?_⟩
  intro A M hM hA
  constructor
  · intro hthresh S hS hpair
    by_contra hcon
    push_neg at hcon
    obtain ⟨a, ha, b, hb, hab, hpack⟩ :=
      packing s M S id (by omega)
        (fun σ hσ => (hS σ hσ).1)
        (fun σ hσ => (hS σ hσ).2)
    have hle : agree (id a) (id b) M ≤ A := hpair a ha b hb hab
    have hle2 : agree (id a) (id b) M * (s + 1) ≤ (s + 1) * A := by
      rw [Nat.mul_comm (s + 1) A]
      exact Nat.mul_le_mul hle (le_refl _)
    omega
  · intro h
    exact staircase_sharp (by omega) hM hA h

end RsDeletions
