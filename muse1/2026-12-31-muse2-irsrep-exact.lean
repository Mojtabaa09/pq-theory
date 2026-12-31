import ArkLib.Data.CodingTheory.ReedSolomon.Interleaved
import ArkLib.Data.CodingTheory.ListDecodability
import Mathlib.Tactic

namespace IrsRepExact

variable {ι F : Type} [Fintype ι] [Nonempty ι] [Field F] [Fintype F] [DecidableEq F]

omit [Fintype ι] [Nonempty ι] [Fintype F] [DecidableEq F] in
/-- A row of the degree-one Reed–Solomon code is constant. -/
lemma row_const {domain : ι ↪ F} {w : ι → F} (hw : w ∈ ReedSolomon.code domain 1) :
    ∃ a : F, w = fun _ => a := by
  obtain ⟨p, hp, hev⟩ := ReedSolomon.mem_code_iff_eval.mp hw
  refine ⟨p.coeff 0, funext fun i => ?_⟩
  rw [← hev i]
  have hpeq : p = Polynomial.C (p.coeff 0) := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1n : ((1 : ℕ) : WithBot ℕ) ≤ (n : WithBot ℕ) :=
        WithBot.coe_le_coe.mpr hn
      have hdeg : p.degree < (n : WithBot ℕ) := hp.trans_le h1n
      rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg]
      simp only [Polynomial.coeff_C, ite_eq_right hn.ne']
  rw [hpeq]
  simp

omit [Fintype ι] [Nonempty ι] [Fintype F] [DecidableEq F] in
/-- A constant row lies in the degree-one Reed–Solomon code. -/
lemma const_mem_code {domain : ι ↪ F} (a : F) :
    (fun _ => a) ∈ ReedSolomon.code domain 1 := by
  refine ReedSolomon.mem_code_iff_eval.mpr ⟨Polynomial.C a, ?_, fun _ => by simp⟩
  exact lt_of_le_of_lt Polynomial.degree_C_le (by norm_num)

omit [Fintype ι] [Nonempty ι] [Fintype F] [DecidableEq F] in
/-- Codewords of `irsCode domain s s` are exactly the constant columns. -/
lemma mem_irs_iff {domain : ι ↪ F} {s : ℕ} (hs : 1 ≤ s) {c : ι → Fin s → F} :
    c ∈ ReedSolomon.Interleaved.irsCode domain s s ↔ ∃ v : Fin s → F, c = fun _ => v := by
  have hdiv : s / s = 1 := Nat.div_self hs
  constructor
  · intro hc
    have hrows : ∀ k : Fin s, (fun i => c i k) ∈ ReedSolomon.code domain 1 := by
      intro k
      have hc2 : c ∈ Code.CodeInterleavable.interleaveCode
          (ReedSolomon.code domain 1) (Fin s) := by
        simpa [ReedSolomon.Interleaved.irsCode, hdiv] using hc
      have hc' : c ∈ Code.ModuleCode.moduleInterleavedCode F F (Fin s) ι
          (ReedSolomon.code domain 1) := hc2
      have hrow := (Code.mem_moduleInterleavedCode_iff F F (Fin s) ι
        (ReedSolomon.code domain 1) c).mp hc' k
      show Code.InterleavedWord.getRowWord c k ∈ ReedSolomon.code domain 1
      exact hrow
    choose a ha using fun k => row_const (hrows k)
    refine ⟨a, funext fun i => funext fun k => ?_⟩
    have := congr_fun (ha k) i
    simpa using this
  · rintro ⟨v, rfl⟩
    have hc' : (fun _ => v) ∈ Code.ModuleCode.moduleInterleavedCode F F (Fin s) ι
        (ReedSolomon.code domain 1) := by
      refine (Code.mem_moduleInterleavedCode_iff F F (Fin s) ι
        (ReedSolomon.code domain 1) (fun _ => v)).mpr fun k => ?_
      show (fun _ : ι => v k) ∈ ReedSolomon.code domain 1
      exact const_mem_code (v k)
    have hc2 : (fun _ => v) ∈ Code.CodeInterleavable.interleaveCode
        (ReedSolomon.code domain 1) (Fin s) := hc'
    simpa [ReedSolomon.Interleaved.irsCode, hdiv] using hc2


omit [Fintype ι] [Field F] [Fintype F] [DecidableEq F] in
/-- Constant columns are distinct when the domain is nonempty. -/
lemma const_injective (s : ℕ) :
    Function.Injective (fun v : Fin s → F => fun _ : ι => v) := by
  intro v w h
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact congr_fun h i

/-- An injection exists between finite types when the cardinalities allow it. -/
lemma exists_inj_of_card_le {α β : Type} [Fintype α] [Fintype β]
    (h : Fintype.card α ≤ Fintype.card β) : ∃ f : α → β, Function.Injective f :=
  ⟨fun a => (Fintype.equivFin β).symm (Fin.castLE h (Fintype.equivFin α a)),
    (Fintype.equivFin β).symm.injective.comp
      ((Fin.castLE_injective h).comp (Fintype.equivFin α).injective)⟩

variable {domain : ι ↪ F} {s e : ℕ}

omit [Fintype F] in
/-- Membership in the point list at radius `e / n`, in Hamming terms. -/
lemma mem_close_iff (hs : 1 ≤ s) {y c : ι → Fin s → F} :
    c ∈ Code.closeCodewordsRel
        ((ReedSolomon.Interleaved.irsCode domain s s :
          Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
        y ((e : ℝ) / Fintype.card ι) ↔
      (∃ v : Fin s → F, c = fun _ => v) ∧ hammingDist y c ≤ e := by
  rw [Code.mem_closeCodewordsRel_iff, Code.relHammingDist_coe]
  have hn : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos
  constructor
  · rintro ⟨hc, hd⟩
    refine ⟨(mem_irs_iff hs).mp hc, ?_⟩
    have hd' : (hammingDist y c : ℝ) ≤ e := by
      have := (div_le_div_iff_of_pos_right hn).mp hd
      exact_mod_cast this
    exact_mod_cast hd'
  · rintro ⟨hc, hd⟩
    refine ⟨(mem_irs_iff hs).mpr hc, ?_⟩
    rw [div_le_div_iff_of_pos_right hn]
    exact_mod_cast hd

omit [Nonempty ι] [Field F] [Fintype F] in
/-- The agreement set of a centre with a word has `n - dist` elements. -/
lemma agreement_card (y c : ι → Fin s → F) :
    (Finset.univ.filter (fun i => y i = c i)).card
      = Fintype.card ι - hammingDist y c := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun i => y i = c i)
  simp only [Finset.card_univ] at h
  have hdist : hammingDist y c
      = (Finset.univ.filter (fun i => ¬ y i = c i)).card := rfl
  omega

omit [Fintype F] in
/-- The point list is contained in the constant columns. -/
lemma close_subset_range (hs : 1 ≤ s) (y : ι → Fin s → F) :
    Code.closeCodewordsRel
        ((ReedSolomon.Interleaved.irsCode domain s s :
          Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
        y ((e : ℝ) / Fintype.card ι)
      ⊆ Set.range (fun v : Fin s → F => fun _ : ι => v) := by
  intro c hc
  obtain ⟨⟨v, rfl⟩, -⟩ := (mem_close_iff hs).mp hc
  exact ⟨v, rfl⟩

/-- Alphabet cap: every point list has at most `q ^ s` elements. -/
lemma encard_close_le_pow (hs : 1 ≤ s) (y : ι → Fin s → F) :
    (Code.closeCodewordsRel
        ((ReedSolomon.Interleaved.irsCode domain s s :
          Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
        y ((e : ℝ) / Fintype.card ι)).encard
      ≤ ((Fintype.card F ^ s : ℕ) : ℕ∞) := by
  calc _ ≤ (Set.range (fun v : Fin s → F => fun _ : ι => v)).encard :=
        Set.encard_le_encard (close_subset_range hs y)
    _ = ((Fintype.card F ^ s : ℕ) : ℕ∞) := by
        rw [(const_injective s).encard_range, ENat.card_eq_coe_fintype_card]
        simp

/-- Packing cap: below saturation every point list has at most
`n / (n - e)` elements, since agreement sets are disjoint. -/
lemma encard_close_le_pack (hs : 1 ≤ s) (he : e < Fintype.card ι)
    (y : ι → Fin s → F) :
    (Code.closeCodewordsRel
        ((ReedSolomon.Interleaved.irsCode domain s s :
          Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
        y ((e : ℝ) / Fintype.card ι)).encard
      ≤ ((Fintype.card ι / (Fintype.card ι - e) : ℕ) : ℕ∞) := by
  classical
  set L := Code.closeCodewordsRel
    ((ReedSolomon.Interleaved.irsCode domain s s :
      Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
    y ((e : ℝ) / Fintype.card ι) with hL
  have hfin : L.Finite :=
    (Set.finite_range _).subset (close_subset_range hs y)
  rw [hfin.encard_eq_coe_toFinset_card]
  apply Nat.cast_le.mpr
  rw [Nat.le_div_iff_mul_le (by omega : 0 < Fintype.card ι - e)]
  -- agreement sets
  set A : (ι → Fin s → F) → Finset ι :=
    fun c => Finset.univ.filter (fun i => y i = c i) with hA
  have hAcard : ∀ c ∈ hfin.toFinset, Fintype.card ι - e ≤ (A c).card := by
    intro c hc
    rw [Set.Finite.mem_toFinset] at hc
    obtain ⟨-, hd⟩ := (mem_close_iff hs).mp hc
    rw [hA]
    simp only []
    rw [agreement_card]
    omega
  have hdisj : (hfin.toFinset : Set (ι → Fin s → F)).PairwiseDisjoint A := by
    intro c hc d hd hcd
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset] at hc hd
    obtain ⟨⟨v, rfl⟩, -⟩ := (mem_close_iff hs).mp hc
    obtain ⟨⟨w, rfl⟩, -⟩ := (mem_close_iff hs).mp hd
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    intro hdi
    apply hcd
    have hvw : v = w := hi.symm.trans hdi
    rw [hvw]
  calc hfin.toFinset.card * (Fintype.card ι - e)
      = ∑ _c ∈ hfin.toFinset, (Fintype.card ι - e) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ c ∈ hfin.toFinset, (A c).card :=
        Finset.sum_le_sum hAcard
    _ = (hfin.toFinset.biUnion A).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card ι := by
        calc (hfin.toFinset.biUnion A).card ≤ Finset.univ.card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = Fintype.card ι := Finset.card_univ

/-- Attainment below saturation: block the domain into agreement blocks. -/
lemma min_le_lambda (hs : 1 ≤ s) (he : e < Fintype.card ι) :
    ((min (Fintype.card F ^ s) (Fintype.card ι / (Fintype.card ι - e)) : ℕ) : ℕ∞)
      ≤ Code.Lambda
          ((ReedSolomon.Interleaved.irsCode domain s s :
            Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
          ((e : ℝ) / Fintype.card ι) := by
  classical
  set r := min (Fintype.card F ^ s) (Fintype.card ι / (Fintype.card ι - e)) with hr
  have hrQ : r ≤ Fintype.card F ^ s := min_le_left _ _
  have hrpack : r ≤ Fintype.card ι / (Fintype.card ι - e) := min_le_right _ _
  have hrmul : r * (Fintype.card ι - e) ≤ Fintype.card ι :=
    (Nat.le_div_iff_mul_le (by omega : 0 < Fintype.card ι - e)).mp hrpack
  obtain ⟨emb, hemb⟩ := exists_inj_of_card_le
    (α := Fin r × Fin (Fintype.card ι - e)) (β := ι) (by
      simp [Fintype.card_prod]
      exact hrmul)
  obtain ⟨vv, hvv⟩ := exists_inj_of_card_le
    (α := Fin r) (β := Fin s → F) (by simp; exact hrQ)
  -- centre: on block `j` it is the constant `vv j`
  set y : ι → Fin s → F := fun i =>
    if h : ∃ p : Fin r × Fin (Fintype.card ι - e), emb p = i
    then vv (Classical.choose h).1 else 0 with hy
  have hyemb : ∀ (j : Fin r) (t : Fin (Fintype.card ι - e)),
      y (emb (j, t)) = vv j := by
    intro j t
    rw [hy]
    simp only []
    rw [dite_eq_left ⟨(j, t), rfl⟩]
    have hchoose := Classical.choose_spec
      (show ∃ p : Fin r × Fin (Fintype.card ι - e), emb p = emb (j, t)
        from ⟨(j, t), rfl⟩)
    have : Classical.choose
        (show ∃ p : Fin r × Fin (Fintype.card ι - e), emb p = emb (j, t)
          from ⟨(j, t), rfl⟩) = (j, t) := hemb hchoose
    rw [this]
  set S : Set (ι → Fin s → F) :=
    (fun j : Fin r => fun _ : ι => vv j) '' Set.univ with hS
  have hSencard : S.encard = (r : ℕ∞) := by
    have hinj : Function.Injective (fun j : Fin r => fun _ : ι => vv j) :=
      fun j₁ j₂ h => hvv ((const_injective s) h)
    rw [hS, hinj.encard_image, Set.encard_univ,
      ENat.card_eq_coe_fintype_card]
    simp
  have hSsub : S ⊆ Code.closeCodewordsRel
      ((ReedSolomon.Interleaved.irsCode domain s s :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      y ((e : ℝ) / Fintype.card ι) := by
    rintro c ⟨j, -, rfl⟩
    rw [mem_close_iff hs]
    refine ⟨⟨vv j, rfl⟩, ?_⟩
    -- agreement contains the `j`-th block
    have hagree : Fintype.card ι - e
        ≤ (Finset.univ.filter (fun i => y i = (fun _ : ι => vv j) i)).card := by
      calc Fintype.card ι - e
          = (Finset.univ.image (fun t : Fin (Fintype.card ι - e) =>
              emb (j, t))).card := by
            rw [Finset.card_image_of_injective _ (fun t₁ t₂ h =>
              by
                have := hemb h
                exact (Prod.mk.injEq .. |>.mp this).2)]
            simp
        _ ≤ (Finset.univ.filter (fun i => y i = (fun _ : ι => vv j) i)).card := by
            apply Finset.card_le_card
            intro i hi
            simp only [Finset.mem_image, Finset.mem_univ, true_and] at hi
            obtain ⟨t, rfl⟩ := hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hyemb j t
    rw [agreement_card] at hagree
    have hdistle : hammingDist y (fun _ : ι => vv j) ≤ Fintype.card ι := by
      calc hammingDist y (fun _ : ι => vv j)
          = (Finset.univ.filter
              (fun i => y i ≠ (fun _ : ι => vv j) i)).card := rfl
        _ ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = Fintype.card ι := Finset.card_univ
    show hammingDist y (fun _ : ι => vv j) ≤ e
    omega
  calc ((r : ℕ) : ℕ∞) = S.encard := hSencard.symm
    _ ≤ Code.Lambda _ _ := Code.encard_le_Lambda_of_subset_closeCodewordsRel hSsub

/-- Attainment at saturation: the whole alphabet is in one point list. -/
lemma pow_le_lambda (hs : 1 ≤ s) (he : Fintype.card ι ≤ e) :
    ((Fintype.card F ^ s : ℕ) : ℕ∞)
      ≤ Code.Lambda
          ((ReedSolomon.Interleaved.irsCode domain s s :
            Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
          ((e : ℝ) / Fintype.card ι) := by
  classical
  set S : Set (ι → Fin s → F) :=
    Set.range (fun v : Fin s → F => fun _ : ι => v) with hS
  have hSencard : S.encard = ((Fintype.card F ^ s : ℕ) : ℕ∞) := by
    rw [hS, (const_injective s).encard_range, ENat.card_eq_coe_fintype_card]
    simp
  have hSsub : S ⊆ Code.closeCodewordsRel
      ((ReedSolomon.Interleaved.irsCode domain s s :
        Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
      0 ((e : ℝ) / Fintype.card ι) := by
    rintro c ⟨v, rfl⟩
    rw [mem_close_iff hs]
    refine ⟨⟨v, rfl⟩, ?_⟩
    calc hammingDist (0 : ι → Fin s → F) (fun _ : ι => v)
        = (Finset.univ.filter
            (fun i => (0 : ι → Fin s → F) i ≠ (fun _ : ι => v) i)).card := rfl
      _ ≤ Finset.univ.card := Finset.card_filter_le _ _
      _ = Fintype.card ι := Finset.card_univ
      _ ≤ e := he
  calc ((Fintype.card F ^ s : ℕ) : ℕ∞) = S.encard := hSencard.symm
    _ ≤ Code.Lambda _ _ := Code.encard_le_Lambda_of_subset_closeCodewordsRel hSsub

/-- Exact list size of the interleaved repetition code `irsCode domain s s`
at every radius `e / n`: the alphabet cap `q ^ s` and the packing cap
`n / (n - e)` compete below saturation, and the whole alphabet is attained
at saturation. -/
theorem result (hs : 1 ≤ s) :
    (e < Fintype.card ι →
      Code.Lambda
          ((ReedSolomon.Interleaved.irsCode domain s s :
            Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
          ((e : ℝ) / Fintype.card ι)
        = ((min (Fintype.card F ^ s)
            (Fintype.card ι / (Fintype.card ι - e)) : ℕ) : ℕ∞)) ∧
    (Fintype.card ι ≤ e →
      Code.Lambda
          ((ReedSolomon.Interleaved.irsCode domain s s :
            Submodule F (ι → Fin s → F)) : Set (ι → Fin s → F))
          ((e : ℝ) / Fintype.card ι)
        = ((Fintype.card F ^ s : ℕ) : ℕ∞)) := by
  constructor
  · intro he
    apply le_antisymm _ (min_le_lambda hs he)
    rw [Code.Lambda_le_iff_forall_encard_le]
    intro y
    rcases le_total (Fintype.card F ^ s)
        (Fintype.card ι / (Fintype.card ι - e)) with h | h
    · rw [min_eq_left h]
      exact encard_close_le_pow hs y
    · rw [min_eq_right h]
      exact encard_close_le_pack hs he y
  · intro he
    apply le_antisymm _ (pow_le_lambda hs he)
    rw [Code.Lambda_le_iff_forall_encard_le]
    intro y
    exact encard_close_le_pow hs y

end IrsRepExact

