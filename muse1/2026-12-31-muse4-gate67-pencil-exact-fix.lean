import ArkLib.Data.CodingTheory.ProximityGap.LineDecoding
-- Gate 67 pencil-mismatch, narrow full file (budget 500).
-- Spike green Muse 1-side; this file UNCOMPILED here, compile-0 is
-- Muse 1's side. Line 1 narrow import kept per gate 67. The pinned
-- `CodingTheory.card_le_add_one_of_pencil_mismatch` (ArkLib@08dd9464)
-- is NOT invoked: its exact signature was never verified locally, so
-- the `e + 1` bound is proved here by double counting instead of
-- guessing the pinned call. Fix round: 6 compile errors Muse 1-side
-- (no log relayed), static-audit hardening only, root unchanged:
-- Pi.single evaluation cluster (dite/cast form of Pi.single_apply
-- vs sum_ite_eq/if_neg, prime suspect) replaced by core
-- Function.update + sum_eq_single; push_neg, sum_ite_eq,
-- Nat.mul_le_mul_right, Nat.le_mul_of_pos_right,
-- eq_empty_of_forall_notMem, card_add_card_compl, ring, and the
-- open-Classical/classical instances (absent from the green spike)
-- removed; Set-coe membership in pencil_aux made explicit via
-- Finset.mem_coe; hsing transport made explicit. Muse 1 may swap
-- in the pinned lemma for
-- `pencil_aux`'s bound if the pin-grep signature matches; if a
-- declared dependency is then required, its root must occur in the
-- proof term (Lesson H). No sorry/admit/native_decide/set_option.
open Finset
variable {F ι A : Type*} [Field F] [Fintype F] [Fintype ι]
  [AddCommGroup A] [Module F A] [DecidableEq ι] [DecidableEq F]

/-- Key step: a mismatch coordinate in both `G γ` and `G γ'`
    forces `γ = γ'`. -/
theorem pencil_key (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F)
    (G : F → Finset ι)
    (hagree : ∀ γ ∈ E, ∀ i ∈ G γ, u₀ i + γ • u₁ i = c₀ i + γ • c₁ i)
    {γ γ' : F} (hγ : γ ∈ E) (hγ' : γ' ∈ E) {i : ι}
    (hi : i ∈ G γ) (hi' : i ∈ G γ')
    (hmis : (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) : γ = γ' := by
  by_contra hne
  have h1 := hagree γ hγ i hi
  have h2 := hagree γ' hγ' i hi'
  have e1 : γ • u₁ i - γ • c₁ i = c₀ i - u₀ i := by
    calc γ • u₁ i - γ • c₁ i
        = (u₀ i + γ • u₁ i) - (u₀ i + γ • c₁ i) := by abel
      _ = (c₀ i + γ • c₁ i) - (u₀ i + γ • c₁ i) := by rw [h1]
      _ = c₀ i - u₀ i := by abel
  have e2 : γ' • u₁ i - γ' • c₁ i = c₀ i - u₀ i := by
    calc γ' • u₁ i - γ' • c₁ i
        = (u₀ i + γ' • u₁ i) - (u₀ i + γ' • c₁ i) := by abel
      _ = (c₀ i + γ' • c₁ i) - (u₀ i + γ' • c₁ i) := by rw [h2]
      _ = c₀ i - u₀ i := by abel
  have hsub : (γ - γ') • (u₁ i - c₁ i) = 0 := by
    rw [sub_smul, smul_sub, smul_sub, e1, e2, sub_self]
  rcases smul_eq_zero.mp hsub with h | h
  · exact hne (sub_eq_zero.mp h)
  · have hu1 : u₁ i = c₁ i := sub_eq_zero.mp h
    rw [hu1] at h1
    exact hmis (Prod.ext (add_right_cancel h1) hu1)

/-- Double count.  `M` is the mismatch set; each `G γ` meets `M`,
    the pieces `M ∩ G γ` are pairwise disjoint by `pencil_key`, and
    each misses at most `e` points of `M`.  Returns a private
    mismatch coordinate `φ γ ∈ G γ ∩ M`, injective on `E`, with
    `|E| ≤ |M|` and `|E| * (|M| - e) ≤ |M|`. -/
theorem pencil_aux (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F)
    (G : F → Finset ι) (M : Finset ι) (e : ℕ)
    (hM : ∀ i ∈ M, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i))
    (hG : ∀ γ ∈ E, Fintype.card ι - e ≤ (G γ).card)
    (hagree : ∀ γ ∈ E, ∀ i ∈ G γ, u₀ i + γ • u₁ i = c₀ i + γ • c₁ i)
    (hmis : ∀ γ ∈ E, ∃ i ∈ G γ, i ∈ M) (hι : Nonempty ι) :
    ∃ φ : F → ι, (∀ γ ∈ E, φ γ ∈ G γ ∧ φ γ ∈ M) ∧
      Set.InjOn φ E ∧ E.card ≤ M.card ∧
      E.card * (M.card - e) ≤ M.card := by
  have hchoice : ∀ γ, ∃ i, γ ∈ E → i ∈ G γ ∧ i ∈ M := by
    intro γ
    by_cases hγ : γ ∈ E
    · obtain ⟨i, hiG, hiM⟩ := hmis γ hγ
      exact ⟨i, fun _ => ⟨hiG, hiM⟩⟩
    · obtain ⟨i₀⟩ := hι
      exact ⟨i₀, fun h => absurd h hγ⟩
  choose φ hφ' using hchoice
  have hφ : ∀ γ ∈ E, φ γ ∈ G γ ∧ φ γ ∈ M :=
    fun γ hγ => hφ' γ hγ
  have hinj : Set.InjOn φ E := by
    intro γ hγ γ' hγ' hEq
    exact pencil_key u₀ u₁ c₀ c₁ E G hagree hγ hγ' (hφ γ hγ).1
      (hEq ▸ (hφ γ' hγ').1) (hM (φ γ) (hφ γ hγ).2)
  have hEM : E.card ≤ M.card := by
    have hsub : E.image φ ⊆ M := by
      intro i hi
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hi
      exact (hφ γ hγ).2
    calc E.card = (E.image φ).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ M.card := Finset.card_le_card hsub
  have hdisj : (E : Set F).PairwiseDisjoint (fun γ => M ∩ G γ) := by
    intro γ hγ γ' hγ' hne
    show Disjoint (M ∩ G γ) (M ∩ G γ')
    rw [Finset.disjoint_left]
    rintro i hi hi'
    obtain ⟨hiM, hiG⟩ := Finset.mem_inter.mp hi
    obtain ⟨-, hiG'⟩ := Finset.mem_inter.mp hi'
    exact hne (pencil_key u₀ u₁ c₀ c₁ E G hagree
      (Finset.mem_coe.mp hγ) (Finset.mem_coe.mp hγ') hiG hiG'
      (hM i hiM))
  have hmiss : ∀ γ ∈ E, (univ \ G γ).card ≤ e := by
    intro γ hγ
    have h1 : (univ \ G γ).card = Fintype.card ι - (G γ).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ]
    have h2 : (G γ).card ≤ Fintype.card ι := by
      calc (G γ).card ≤ (univ : Finset ι).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = Fintype.card ι := Finset.card_univ
    have h3 := hG γ hγ
    omega
  have hpiece : ∀ γ ∈ E, M.card - e ≤ (M ∩ G γ).card := by
    intro γ hγ
    have hsplit : (M \ G γ).card + (M ∩ G γ).card = M.card :=
      Finset.card_sdiff_add_card_inter M (G γ)
    have hle : (M \ G γ).card ≤ e := by
      calc (M \ G γ).card ≤ (univ \ G γ).card :=
            Finset.card_le_card (fun i hi =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,
                (Finset.mem_sdiff.mp hi).2⟩)
        _ ≤ e := hmiss γ hγ
    omega
  have hsum : ∑ γ ∈ E, (M ∩ G γ).card ≤ M.card := by
    calc ∑ γ ∈ E, (M ∩ G γ).card
        = (E.biUnion fun γ => M ∩ G γ).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ M.card := Finset.card_le_card (by
          intro i hi
          obtain ⟨γ, -, hiγ⟩ := Finset.mem_biUnion.mp hi
          exact (Finset.mem_inter.mp hiγ).1)
  have hmul : E.card * (M.card - e) ≤ M.card := by
    calc E.card * (M.card - e)
        = ∑ _γ ∈ E, (M.card - e) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ γ ∈ E, (M ∩ G γ).card :=
          Finset.sum_le_sum hpiece
      _ ≤ M.card := hsum
  exact ⟨φ, hφ, hinj, hEM, hmul⟩

/-- Exact max `min (e+1) n q` for the pencil-mismatch bound,
    attainment in every regime (nontrivial `A`), and the equality
    classification for `e ≥ 1` (`e = 0` classification is false:
    `u₀ = 0, u₁ = (1,1), c₀ = c₁ = 0, E = {0}, G 0 = univ` over
    `F₂²` has `|E| = 1 = e + 1` but `|M| = 2`). -/
theorem pencil_mismatch_exact (e : ℕ) :
    (∀ (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F) (G : F → Finset ι),
      (∀ γ ∈ E, Fintype.card ι - e ≤ (G γ).card) →
      (∀ γ ∈ E, ∀ i ∈ G γ, u₀ i + γ • u₁ i = c₀ i + γ • c₁ i) →
      (∀ γ ∈ E, ∃ i ∈ G γ, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) →
      E.card ≤ min (e + 1) (min (Fintype.card ι) (Fintype.card F))) ∧
    (∀ (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F) (G : F → Finset ι),
      (∀ γ ∈ E, Fintype.card ι - e ≤ (G γ).card) →
      (∀ γ ∈ E, ∀ i ∈ G γ, u₀ i + γ • u₁ i = c₀ i + γ • c₁ i) →
      (∀ γ ∈ E, ∃ i ∈ G γ, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) →
      1 ≤ e → E.card = e + 1 →
      ∃ φ : F → ι, Set.InjOn φ E ∧
        E.image φ = univ.filter (fun i => (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) ∧
        ∀ γ ∈ E, G γ = univ \
            ((univ.filter (fun i => (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)))
              \ {φ γ}) ∧ u₁ (φ γ) ≠ c₁ (φ γ)) ∧
    (Nontrivial A → ∃ (u₀ u₁ c₀ c₁ : ι → A) (E : Finset F)
        (G : F → Finset ι),
      (∀ γ ∈ E, Fintype.card ι - e ≤ (G γ).card) ∧
      (∀ γ ∈ E, ∀ i ∈ G γ, u₀ i + γ • u₁ i = c₀ i + γ • c₁ i) ∧
      (∀ γ ∈ E, ∃ i ∈ G γ, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) ∧
      E.card = min (e + 1) (min (Fintype.card ι) (Fintype.card F))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Bound: `|E| ≤ e + 1`, `|E| ≤ n`, `|E| ≤ q`.
    intro u₀ u₁ c₀ c₁ E G hG hagree hmis
    set M : Finset ι :=
      univ.filter (fun i => (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) with hMdef
    have hM : ∀ i ∈ M, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i) := by
      intro i hi
      rw [hMdef] at hi
      exact (Finset.mem_filter.mp hi).2
    have hmisM : ∀ γ ∈ E, ∃ i ∈ G γ, i ∈ M := by
      intro γ hγ
      obtain ⟨i, hiG, hi⟩ := hmis γ hγ
      exact ⟨i, hiG, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    by_cases hι : Nonempty ι
    · obtain ⟨φ, -, hinj, -, hmul⟩ :=
        pencil_aux u₀ u₁ c₀ c₁ E G M e hM hG hagree hmisM hι
      have h_e1 : E.card ≤ e + 1 := by
        by_contra hgt
        have hgt' : e + 2 ≤ E.card := by omega
        by_cases hMe : M.card ≤ e
        · omega
        · have _hMe' : e + 1 ≤ M.card := by omega
          set d := M.card - e with hd
          have hd1 : 1 ≤ d := by omega
          have hMd : M.card = d + e := by omega
          have hmul' : E.card * d ≤ M.card := hmul
          have hle : (e + 2) * d ≤ E.card * d :=
            Nat.mul_le_mul hgt' (le_refl d)
          have hexp : (e + 2) * d = d + (e + 1) * d := by
            rw [show e + 2 = (e + 1) + 1 from rfl, add_mul, one_mul]
            exact add_comm _ _
          have hge : e + 1 ≤ (e + 1) * d := by
            calc e + 1 = (e + 1) * 1 := (mul_one _).symm
              _ ≤ (e + 1) * d := Nat.mul_le_mul (le_refl _) hd1
          exact absurd (le_trans hle hmul') (by omega)
      have h_q : E.card ≤ Fintype.card F := by
        calc E.card ≤ (univ : Finset F).card :=
              Finset.card_le_card (Finset.subset_univ E)
          _ = Fintype.card F := Finset.card_univ
      have h_n : E.card ≤ Fintype.card ι := by
        calc E.card = (E.image φ).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (univ : Finset ι).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card ι := Finset.card_univ
      exact le_min h_e1 (le_min h_n h_q)
    · -- `ι` empty: `hmis` forces `E = ∅`.
      have hE : E = ∅ := by
        ext γ
        constructor
        · intro hγ
          obtain ⟨i, -, -⟩ := hmis γ hγ
          exact absurd ⟨i⟩ hι
        · intro hγ
          exact absurd hγ (Finset.notMem_empty γ)
      rw [hE]
      simp
  · -- Equality classification, `e ≥ 1`, `|E| = e + 1`.
    intro u₀ u₁ c₀ c₁ E G hG hagree hmis he hcard
    set M : Finset ι :=
      univ.filter (fun i => (u₀ i, u₁ i) ≠ (c₀ i, c₁ i)) with hMdef
    have hM : ∀ i ∈ M, (u₀ i, u₁ i) ≠ (c₀ i, c₁ i) := by
      intro i hi
      rw [hMdef] at hi
      exact (Finset.mem_filter.mp hi).2
    have hmisM : ∀ γ ∈ E, ∃ i ∈ G γ, i ∈ M := by
      intro γ hγ
      obtain ⟨i, hiG, hi⟩ := hmis γ hγ
      exact ⟨i, hiG, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hι : Nonempty ι := by
      have hEne : E.Nonempty := by
        rw [← Finset.card_pos, hcard]
        omega
      obtain ⟨γ, hγ⟩ := hEne
      obtain ⟨i, -, -⟩ := hmis γ hγ
      exact ⟨i⟩
    obtain ⟨φ, hφ, hinj, hEM, hmul⟩ :=
      pencil_aux u₀ u₁ c₀ c₁ E G M e hM hG hagree hmisM hι
    have hMcard : M.card = e + 1 := by
      have hge : e + 1 ≤ M.card := by omega
      by_contra hne
      have hgt : e + 2 ≤ M.card := by omega
      set d := M.card - e with hd
      have hd2 : 2 ≤ d := by omega
      have hMd : M.card = d + e := by omega
      have hle : (e + 1) * d ≤ M.card := by
        have h : E.card * d ≤ M.card := hmul
        rw [hcard] at h
        exact h
      have hexp : (e + 1) * d = d + e * d := by
        rw [add_mul, one_mul, add_comm]
      have hge2 : 2 * e ≤ e * d := by
        calc 2 * e = e * 2 := Nat.mul_comm 2 e
          _ ≤ e * d := Nat.mul_le_mul (le_refl e) hd2
      exact absurd hle (by omega)
    have himage : E.image φ = M := by
      have hsub : E.image φ ⊆ M := by
        intro i hi
        obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hi
        exact (hφ γ hγ).2
      have hci : (E.image φ).card = M.card := by
        rw [Finset.card_image_of_injOn hinj, hcard, hMcard]
      exact Finset.eq_of_subset_of_card_le hsub hci.ge
    refine ⟨φ, hinj, himage, fun γ hγ => ⟨?_, ?_⟩⟩
    · -- `G γ = univ \ (M \ {φ γ})`.
      have hsing : ∀ i ∈ G γ, i ∈ M → i = φ γ := by
        intro i hiG hiM
        have hi : i ∈ E.image φ := by
          rw [himage]
          exact hiM
        obtain ⟨γ', hγ', hEq⟩ := Finset.mem_image.mp hi
        have hγγ : γ = γ' :=
          pencil_key u₀ u₁ c₀ c₁ E G hagree hγ hγ' hiG
            (hEq ▸ (hφ γ' hγ').1) (hM i hiM)
        rw [← hEq, hγγ]
      have hmiss : (univ \ G γ).card ≤ e := by
        have h1 : (univ \ G γ).card
            = Fintype.card ι - (G γ).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ]
        have h2 : (G γ).card ≤ Fintype.card ι := by
          calc (G γ).card ≤ (univ : Finset ι).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = Fintype.card ι := Finset.card_univ
        have h3 := hG γ hγ
        omega
      have hcomp : univ \ G γ = M \ {φ γ} := by
        apply Eq.symm
        apply Finset.eq_of_subset_of_card_le
        · intro i hi
          rw [Finset.mem_sdiff] at hi ⊢
          exact ⟨Finset.mem_univ i,
            fun hiG => hi.2 (Finset.mem_singleton.mpr
              (hsing i hiG hi.1))⟩
        · have hcard' : (M \ {φ γ}).card = e := by
            simp [Finset.card_sdiff_of_subset
              (Finset.singleton_subset_iff.mpr (hφ γ hγ).2), hMcard]
          omega
      ext i
      have hi : i ∈ M \ {φ γ} ↔ i ∉ G γ := by
        rw [← hcomp]
        simp [Finset.mem_sdiff]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [hi, not_not]
    · intro hu1
      have hag := hagree γ hγ (φ γ) (hφ γ hγ).1
      rw [hu1] at hag
      exact hM (φ γ) (hφ γ hγ).2
        (Prod.ext (add_right_cancel hag) hu1)
  · -- Attainment in every regime, including `m = 0`.
    intro hA
    haveI := hA
    obtain ⟨x, hx⟩ := exists_ne (0 : A)
    set m := min (e + 1) (min (Fintype.card ι) (Fintype.card F))
    have hm_e : m ≤ e + 1 := min_le_left _ _
    have hm_n : m ≤ Fintype.card ι :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hm_q : m ≤ Fintype.card F :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    obtain ⟨a, ha⟩ : ∃ a : Fin m → F, Function.Injective a := by
      refine ⟨fun j => (Fintype.equivFin F).symm (Fin.castLE hm_q j),
        ?_⟩
      intro j j' h
      have h2 := congrArg (Fintype.equivFin F) h
      simp only [Equiv.apply_symm_apply] at h2
      exact Fin.ext (congrArg Fin.val h2)
    obtain ⟨b, hb⟩ : ∃ b : Fin m → ι, Function.Injective b := by
      refine ⟨fun j => (Fintype.equivFin ι).symm (Fin.castLE hm_n j),
        ?_⟩
      intro j j' h
      have h2 := congrArg (Fintype.equivFin ι) h
      simp only [Equiv.apply_symm_apply] at h2
      exact Fin.ext (congrArg Fin.val h2)
    -- `c₀ = c₁ = 0`; `u₁ = x` at each `b j`, `u₀ = -(a j) • x`
    -- there, both `0` off the range of `b`; `E = range a`;
    -- `G γ` keeps `b j` only when `a j = γ`.
    set u₀ : ι → A := ∑ j, Function.update 0 (b j) (-(a j) • x) with hu₀def
    set u₁ : ι → A := ∑ j, Function.update 0 (b j) x with hu₁def
    have hu₁_eval : ∀ j, u₁ (b j) = x := by
      intro j
      rw [hu₁def, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Function.update_apply]
      · intro k _ hk
        have hne : b k ≠ b j := fun h => hk (hb h)
        simp [Function.update_apply, hne, Ne.symm hne]
      · simp
    have hu₀_eval : ∀ j, u₀ (b j) = -(a j) • x := by
      intro j
      rw [hu₀def, Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Function.update_apply]
      · intro k _ hk
        have hne : b k ≠ b j := fun h => hk (hb h)
        simp [Function.update_apply, hne, Ne.symm hne]
      · simp
    have hu₁_off : ∀ i, (∀ j, b j ≠ i) → u₁ i = 0 := by
      intro i hi
      rw [hu₁def, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      simp [Function.update_apply, hi j, Ne.symm (hi j)]
    have hu₀_off : ∀ i, (∀ j, b j ≠ i) → u₀ i = 0 := by
      intro i hi
      rw [hu₀def, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j _
      simp [Function.update_apply, hi j, Ne.symm (hi j)]
    refine ⟨u₀, u₁, 0, 0, univ.map ⟨a, ha⟩,
      fun γ => univ.filter (fun i => ∀ j, b j = i → a j = γ),
      ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      obtain ⟨j, -, hγj⟩ := Finset.mem_map.mp hγ
      -- Misses lie in `range b \ {b j}`, of card `m - 1 ≤ e`.
      have hsub : univ \ univ.filter
            (fun i => ∀ k, b k = i → a k = γ)
          ⊆ univ.image b \ {b j} := by
        intro i hi
        rw [Finset.mem_sdiff] at hi
        have hnot : ¬ ∀ k, b k = i → a k = γ := by
          intro hall
          exact hi.2 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, hall⟩)
        obtain ⟨k, hk⟩ := not_forall.mp hnot
        obtain ⟨hk, hak⟩ := not_imp.mp hk
        have hkj : k ≠ j := by
          intro hEq
          apply hak
          rw [hEq, ← hγj]
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩, ?_⟩
        rw [Finset.mem_singleton]
        intro hEq
        exact hkj (hb (hk.trans hEq))
      have hmiss : (univ \ univ.filter
            (fun i => ∀ k, b k = i → a k = γ)).card ≤ e := by
        calc (univ \ univ.filter
                (fun i => ∀ k, b k = i → a k = γ)).card
            ≤ (univ.image b \ {b j}).card :=
              Finset.card_le_card hsub
          _ = m - 1 := by
              rw [Finset.card_sdiff_of_subset
                (Finset.singleton_subset_iff.mpr
                  (Finset.mem_image.mpr
                    ⟨j, Finset.mem_univ j, rfl⟩)),
                Finset.card_image_of_injOn hb.injOn,
                Finset.card_univ, Fintype.card_fin,
                Finset.card_singleton]
          _ ≤ e := by omega
      have hcompl := Finset.card_sdiff_add_card_inter univ
        (univ.filter (fun i => ∀ k, b k = i → a k = γ))
      rw [Finset.univ_inter, Finset.card_univ] at hcompl
      omega
    · intro γ _hγ i hi
      have hi' : ∀ k, b k = i → a k = γ :=
        (Finset.mem_filter.mp hi).2
      simp only [Pi.zero_apply, smul_zero, add_zero]
      by_cases hrange : ∃ j, b j = i
      · obtain ⟨j, rfl⟩ := hrange
        rw [hu₀_eval j, hu₁_eval j, ← hi' j rfl, neg_smul]
        abel
      · have hrange' : ∀ j, b j ≠ i :=
          fun j hj => hrange ⟨j, hj⟩
        rw [hu₀_off i hrange', hu₁_off i hrange']
        simp
    · intro γ hγ
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hγ
      refine ⟨b j, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro k hk
        rw [hb hk]
      · intro hEq
        apply hx
        have h2 := congrArg Prod.snd hEq
        simp only [Pi.zero_apply] at h2
        rw [hu₁_eval j] at h2
        exact h2
    · simp
