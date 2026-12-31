import VCVio.CryptoFoundations.MerkleTree.Salted.Instability

/- Gate100: exact sup of salted Merkle overlap instability, with attainment.
   Novelty, plainly: the upper side is #4770's argument (present-labels cap
   `2^(d+1)-1` plus the pinned `2s+1` bound), cited as prior art. The new
   content is exact attainment for every `s`, `d`, `|Y|`: with the fully
   overlapping encoding `Msg = Salt = Y`, `X = Y × Y`, `leaf = node = id`, one
   database of `⌈(m-1)/2⌉ ≤ s` cells makes exactly the
   `m = min(|Y|, 2s+1, 2^(d+1)-1)` heap labels present, and the least fresh
   point `(min Y, min Y)` changes extraction exactly at those `m` answers
   (internal children or leaf payload, by position). This closes #4770's
   quoted attainment limitation and #4549's open general value.
   Rule 7: the object is not a classical degenerate code because the label is
   the pinned quantum compressed-oracle online extraction over overlapping
   leaf/node encodings; the non-elementary step is the both-roles heap table,
   where one cell supplies a node's children and a leaf's payload, so one
   fresh answer at the least pair rewires both roles at once. -/

open Quantum OracleSpec BinaryTree MerkleTreeExtractor MerkleTreeHashing SaltedMerkle

namespace Gate100

theorem get_mem_presentLabels {Y : Type} {s : Skeleton} (t : FullData (Option Y) s)
    (idx : SkeletonNodeIndex s) {ℓ : Y} (h : t.get idx = some ℓ) :
    ℓ ∈ presentLabels t := by
  induction s with
  | leaf =>
      cases t with
      | leaf v =>
          cases idx
          simp [presentLabels] at h ⊢
          exact h
  | internal l r ihl ihr =>
      cases t with
      | internal v lt rt =>
          cases idx with
          | ofInternal =>
              simp only [FullData.get_internal] at h
              simp [presentLabels, h]
          | ofLeft i =>
              simp only [presentLabels, List.mem_append]
              exact Or.inr (Or.inl (ihl lt i h))
          | ofRight i =>
              simp only [presentLabels, List.mem_append]
              exact Or.inr (Or.inr (ihr rt i h))

theorem treeWith_eq_of_not_mem {Y : Type} {r r' : Y → Option (Y × Y)} {y : Y} :
    ∀ {s : Skeleton} {rt : Y}, y ∉ targetsWith (fun _ => r) s (fun _ => ()) rt →
      (∀ u, u ≠ y → r' u = r u) →
      treeWith (fun _ => r') s (fun _ => ()) rt = treeWith (fun _ => r) s (fun _ => ()) rt := by
  intro s
  induction s with
  | leaf => intro rt _ _; rfl
  | internal l rr ihl ihr =>
      intro rt hy hagree
      have hrt : rt ≠ y := by
        intro h
        apply hy
        simp [targetsWith, h]
      have hr' : r' rt = r rt := hagree rt hrt
      cases hr : r rt with
      | none =>
          simp only [treeWith, hr, hr']
      | some c =>
          obtain ⟨a, b⟩ := c
          have ha : y ∉ targetsWith (fun _ => r) l (fun _ => ()) a := by
            intro hmem
            apply hy
            simp only [targetsWith, hr, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inl hmem)
          have hb : y ∉ targetsWith (fun _ => r) rr (fun _ => ()) b := by
            intro hmem
            apply hy
            simp only [targetsWith, hr, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inr hmem)
          simp only [treeWith, hr, hr', ihl ha hagree, ihr hb hagree]

def genExtract {Y P : Type} (s : Skeleton) (rN : Y → Option (Y × Y)) (rL : Y → Option P)
    (rt : Y) : FullData (Option Y) s × (SkeletonLeafIndex s → Option P) :=
  (treeWith (fun _ => rN) s (fun _ => ()) rt,
    fun i => recoverLeaf rL (treeWith (fun _ => rN) s (fun _ => ()) rt) i)

theorem genExtract_eq_of_not_mem {Y P : Type} {s : Skeleton} {rN rN' : Y → Option (Y × Y)}
    {rL rL' : Y → Option P} {rt y : Y}
    (hy : y ∉ targetsWith (fun _ => rN) s (fun _ => ()) rt)
    (hN : ∀ u, u ≠ y → rN' u = rN u) (hL : ∀ u, u ≠ y → rL' u = rL u) :
    genExtract s rN' rL' rt = genExtract s rN rL rt := by
  have htree := treeWith_eq_of_not_mem hy hN
  simp only [genExtract]
  refine Prod.ext htree (funext fun i => ?_)
  simp only [recoverLeaf, htree]
  cases hget : (treeWith (fun _ => rN) s (fun _ => ()) rt).get i.toNodeIndex with
  | none => rfl
  | some ℓ =>
      have hℓ : ℓ ∈ targetsWith (fun _ => rN) s (fun _ => ()) rt := by
        rw [targetsWith_eq_presentLabels]
        exact get_mem_presentLabels _ _ hget
      have hℓy : ℓ ≠ y := fun h => hy (h ▸ hℓ)
      simp [hL ℓ hℓy]

theorem treeWith_ne_of_root_ne {Y : Type} {l rr : Skeleton} {rN rN' : Y → Option (Y × Y)}
    {rt : Y} (hne : rN' rt ≠ rN rt) :
    treeWith (fun _ => rN') (Skeleton.internal l rr) (fun _ => ()) rt ≠
      treeWith (fun _ => rN) (Skeleton.internal l rr) (fun _ => ()) rt := by
  cases hr : rN rt with
  | none =>
      cases hr' : rN' rt with
      | none => exact absurd (hr'.trans hr.symm) hne
      | some c =>
          intro h
          have hroot := congrArg (fun t => t.leftSubtree.getRootValue) h
          simp [treeWith, hr, hr'] at hroot
  | some c =>
      cases hr' : rN' rt with
      | none =>
          intro h
          have hroot := congrArg (fun t => t.leftSubtree.getRootValue) h
          simp [treeWith, hr, hr'] at hroot
      | some c' =>
          obtain ⟨a, b⟩ := c
          obtain ⟨a', b'⟩ := c'
          have hcc : (a, b) ≠ (a', b') := by
            intro h
            apply hne
            rw [hr', hr, h]
          by_cases ha : a = a'
          · have hb : b ≠ b' := fun h => hcc (Prod.ext ha h)
            intro h
            have hroot := congrArg (fun t => t.rightSubtree.getRootValue) h
            simp [treeWith, hr, hr'] at hroot
            exact hb hroot.symm
          · intro h
            have hroot := congrArg (fun t => t.leftSubtree.getRootValue) h
            simp [treeWith, hr, hr'] at hroot
            exact ha hroot.symm

/-- Generalised extraction changes when both resolvers change at a present
label and agree at every other label: at an internal position the children
change, at a leaf position the recovered payload changes. -/
theorem genExtract_ne_of_mem {Y P : Type} {rN rN' : Y → Option (Y × Y)}
    {rL rL' : Y → Option P} {y : Y}
    (hNne : rN' y ≠ rN y) (hNagree : ∀ u, u ≠ y → rN' u = rN u)
    (hLne : rL' y ≠ rL y) :
    ∀ {s : Skeleton} {rt : Y}, y ∈ targetsWith (fun _ => rN) s (fun _ => ()) rt →
      genExtract s rN' rL' rt ≠ genExtract s rN rL rt := by
  intro s
  induction s with
  | leaf =>
      intro rt hy hgen
      simp only [targetsWith, List.mem_singleton] at hy
      subst hy
      have hpay := congrFun (congrArg Prod.snd hgen) SkeletonLeafIndex.ofLeaf
      simp only [genExtract, recoverLeaf, treeWith] at hpay
      exact hLne hpay
  | internal l rr ihl ihr =>
      intro rt hy hgen
      by_cases hyrt : y = rt
      · subst hyrt
        exact treeWith_ne_of_root_ne hNne (congrArg Prod.fst hgen)
      · have hrt : rt ≠ y := Ne.symm hyrt
        have hr' : rN' rt = rN rt := hNagree rt hrt
        cases hr : rN rt with
        | none =>
            simp only [targetsWith, hr, List.mem_cons, List.not_mem_nil, or_false] at hy
            exact hyrt hy
        | some c =>
            obtain ⟨a, b⟩ := c
            simp only [targetsWith, hr, List.mem_cons, List.mem_append] at hy
            rcases hy with rfl | hleft | hright
            · exact hyrt rfl
            · apply ihl hleft
              refine Prod.ext ?_ (funext fun i => ?_)
              · have htree := congrArg FullData.leftSubtree (congrArg Prod.fst hgen)
                simpa only [genExtract, treeWith, hr, hr', FullData.leftSubtree_internal,
                  FullData.rightSubtree_internal] using htree
              · have hpay := congrFun (congrArg Prod.snd hgen)
                  (SkeletonLeafIndex.ofLeft i)
                simpa only [genExtract, recoverLeaf, treeWith, hr, hr',
                  SkeletonLeafIndex.toNodeIndex, FullData.get_internal_ofLeft] using hpay
            · apply ihr hright
              refine Prod.ext ?_ (funext fun i => ?_)
              · have htree := congrArg FullData.rightSubtree (congrArg Prod.fst hgen)
                simpa only [genExtract, treeWith, hr, hr', FullData.leftSubtree_internal,
                  FullData.rightSubtree_internal] using htree
              · have hpay := congrFun (congrArg Prod.snd hgen)
                  (SkeletonLeafIndex.ofRight i)
                simpa only [genExtract, recoverLeaf, treeWith, hr, hr',
                  SkeletonLeafIndex.toNodeIndex, FullData.get_internal_ofRight] using hpay

section Bridge

variable {X Y Msg Salt : Type} [DecidableEq X] [LinearOrder Y] [Fintype Y]
  [Fintype Msg] [LinearOrder Msg] [Fintype Salt] [LinearOrder Salt]
  (enc : QueryEncoding X Unit Unit (Msg × Salt) Y)

omit [DecidableEq X] in
theorem extract_eq_iff_genExtract_eq (d : ℕ) (rt : Y) (D D' : Database X Y) :
    extract enc d rt D' = extract enc d rt D ↔
      genExtract (Skeleton.perfect d) (resolvePair (enc.node ()) D')
          (resolvePair (enc.leaf ()) D') rt =
        genExtract (Skeleton.perfect d) (resolvePair (enc.node ()) D)
          (resolvePair (enc.leaf ()) D) rt := by
  constructor
  · intro h
    refine Prod.ext ?_ (funext fun idx => ?_)
    · have htree := congrArg (fun p => p.2.2) h
      simpa only [genExtract, extract] using htree
    · set i := (SkeletonLeafIndex.perfectEquiv d).symm idx with hi
      have hmsg := congrFun (congrArg Prod.fst h) i
      have hsalt := congrFun (congrArg (fun p => p.2.1) h) i
      simp only [extract] at hmsg hsalt
      have hleaf : extLeaf enc d rt D' i = extLeaf enc d rt D i := by
        cases h' : extLeaf enc d rt D' i with
        | none =>
            cases h'' : extLeaf enc d rt D i with
            | none => rfl
            | some q => simp [h', h''] at hmsg
        | some q =>
            cases h'' : extLeaf enc d rt D i with
            | none => simp [h', h''] at hmsg
            | some q' =>
                simp only [h', h'', Option.map_some, Option.some.injEq] at hmsg hsalt
                exact congrArg some (Prod.ext hmsg hsalt)
      have hidx : SkeletonLeafIndex.perfectEquiv d i = idx :=
        Equiv.apply_symm_apply _ idx
      simpa only [genExtract, extLeaf, hidx] using hleaf
  · intro h
    have htree : treeWith (fun _ => resolvePair (enc.node ()) D') (Skeleton.perfect d)
        (fun _ => ()) rt =
        treeWith (fun _ => resolvePair (enc.node ()) D) (Skeleton.perfect d)
          (fun _ => ()) rt :=
      congrArg Prod.fst h
    have hpay : ∀ i : Fin (2 ^ d), extLeaf enc d rt D' i = extLeaf enc d rt D i := by
      intro i
      have h' := congrFun (congrArg Prod.snd h) (SkeletonLeafIndex.perfectEquiv d i)
      simpa only [genExtract, extLeaf] using h'
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_)
    · simp only [extract, hpay i]
    · simp only [extract, hpay i]
    · simpa only [extract] using htree

/-- Fresh insertion at an answer that is not a present label does not change
extraction. This is the present-labels step of #4770's cap argument. -/
theorem extract_eq_of_not_mem {d : ℕ} {rt y : Y} {D : Database X Y} {x : X}
    (hx : D x = none)
    (hy : y ∉ targetsWith (fun _ => resolvePair (enc.node ()) D) (Skeleton.perfect d)
      (fun _ => ()) rt) :
    extract enc d rt (Function.update D x (some y)) = extract enc d rt D := by
  rw [extract_eq_iff_genExtract_eq]
  exact genExtract_eq_of_not_mem hy
    (fun u hu => resolvePair_update (enc.node ()) hx hu)
    (fun u hu => resolvePair_update (enc.leaf ()) hx hu)

omit [DecidableEq X] in
theorem extract_ne_of_mem {d : ℕ} {rt y : Y} {D D' : Database X Y}
    (hy : y ∈ targetsWith (fun _ => resolvePair (enc.node ()) D) (Skeleton.perfect d)
      (fun _ => ()) rt)
    (hNne : resolvePair (enc.node ()) D' y ≠ resolvePair (enc.node ()) D y)
    (hNagree : ∀ u, u ≠ y → resolvePair (enc.node ()) D' u = resolvePair (enc.node ()) D u)
    (hLne : resolvePair (enc.leaf ()) D' y ≠ resolvePair (enc.leaf ()) D y) :
    extract enc d rt D' ≠ extract enc d rt D := by
  intro h
  exact genExtract_ne_of_mem hNne hNagree hLne hy
    ((extract_eq_iff_genExtract_eq enc d rt D D').mp h)

end Bridge

section Upper

variable {X Y Msg Salt : Type} [Fintype X] [DecidableEq X] [LinearOrder Y] [Fintype Y]
  [Nonempty Y] [Fintype Msg] [LinearOrder Msg] [Fintype Salt] [LinearOrder Salt]
  [UniformAnswerMeasure ((X →ₒ Y))]
  (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) {k : ℕ} (dvec : Fin k → ℕ)
  (tic : TpIC k Y) (Dfix : Fin k → Database X Y) (j : Fin k) (s d : ℕ)

/-- Upper side, following #4770's argument: changing answers are contained
in the present labels of the extracted depth-`d` tree (at most
`2^(d+1)-1` of them), and the pinned bound caps them at `2s+1`. -/
theorem instability_le (i : Fin tic.1.len) (hi : (tic.2 i).1 = j)
    (hd : dvec (Fin.castLE tic.1.len_le i) = d) :
    Database.instability (onlineLabel (multiExtract enc dvec) ![tic] Dfix j) (s + 1) ≤
      min 1 ((min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) / Fintype.card Y) := by
  classical
  rw [Database.instability_eq_iSup]
  refine iSup_le fun lab => iSup_le fun D => iSup_le fun hlab => iSup_le fun hsize =>
    iSup_le fun x => iSup_le fun hx => ?_
  subst lab
  set C := Finset.univ.filter fun y : Y =>
    onlineLabel (multiExtract enc dvec) ![tic] Dfix j (Function.update D x (some y)) ≠
      onlineLabel (multiExtract enc dvec) ![tic] Dfix j D with hC
  have hcard1 : C.card ≤ 2 * s + 1 := by
    rw [hC]
    have h := card_onlineLabel_changes_le enc dvec tic Dfix j D x hx
    omega
  have hcard2 : C.card ≤ 2 ^ (d + 1) - 1 := by
    have hsub : C ⊆ (targetsWith (fun _ => resolvePair (enc.node ()) D)
        (Skeleton.perfect d) (fun _ => ()) (tic.2 i).2).toFinset := by
      intro y hy
      rw [hC, Finset.mem_filter] at hy
      rw [List.mem_toFinset]
      by_contra hynot
      apply hy.2
      funext a
      obtain rfl : a = 0 := Fin.ext (by have h := a.isLt; simp only [Fin.val_zero]; omega)
      funext p
      simp only [onlineLabel, multiExtract, Matrix.cons_val_zero]
      split_ifs with hinj
      · by_cases hpj : (tic.2 p).1 = j
        · have hpi : p = i := hinj (by simp [TpIC.idx, hpj, hi])
          subst hpi
          simp only [hi, Function.update_self]
          have hynot' : y ∉ targetsWith (fun _ => resolvePair (enc.node ()) D)
              (Skeleton.perfect (dvec (Fin.castLE tic.1.len_le p))) (fun _ => ())
              (tic.2 p).2 := by
            rw [hd]
            exact hynot
          exact extract_eq_of_not_mem enc hx hynot'
        · simp only [Function.update_of_ne hpj]
      · rfl
    calc C.card ≤ (targetsWith (fun _ => resolvePair (enc.node ()) D)
            (Skeleton.perfect d) (fun _ => ()) (tic.2 i).2).toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ (targetsWith (fun _ => resolvePair (enc.node ()) D)
            (Skeleton.perfect d) (fun _ => ()) (tic.2 i).2).length :=
          List.toFinset_card_le _
      _ ≤ 2 * (Skeleton.perfect d).leafCount - 1 := targetsWith_length_le _ _ _ _
      _ = 2 ^ (d + 1) - 1 := by
          rw [Skeleton.leafCount_perfect, pow_succ]
          omega
  have hcardY : C.card ≤ Fintype.card Y := by
    calc C.card ≤ Finset.univ.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card Y := Finset.card_univ
  have hcardmin : C.card ≤ min (2 * s + 1) (2 ^ (d + 1) - 1) := le_min hcard1 hcard2
  have hYpos : 0 < Fintype.card Y := Fintype.card_pos
  refine le_min ?_ ?_
  · calc (C.card : ENNReal) / Fintype.card Y
        ≤ (Fintype.card Y : ENNReal) / Fintype.card Y := by gcongr
      _ = 1 := ENNReal.div_self (by exact_mod_cast hYpos.ne') (ENNReal.natCast_ne_top _)
  · gcongr
    exact le_min (by exact_mod_cast hcard1) (by exact_mod_cast hcard2)

end Upper

section Heap

variable {Y : Type}

noncomputable def enumY (Y : Type) [Fintype Y] [LinearOrder Y] :
    Fin (Fintype.card Y) ↪o Y :=
  Finset.univ.orderEmbOfFin Finset.card_univ

theorem enumY_bijective (Y : Type) [Fintype Y] [LinearOrder Y] :
    Function.Bijective (enumY Y) := by
  refine ⟨(enumY Y).injective, fun y => ?_⟩
  have hcard : (Finset.univ.image (enumY Y)).card = Fintype.card Y := by
    rw [Finset.card_image_of_injective _ (enumY Y).injective, Finset.card_univ,
      Fintype.card_fin]
  have huniv : Finset.univ.image (enumY Y) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hy : y ∈ Finset.univ.image (enumY Y) := by rw [huniv]; exact Finset.mem_univ y
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy
  exact ⟨i, hi⟩

/-- Heap labels: the `v`-th element of `Y` in increasing order (wrapping to
the least element outside the range, which never occurs below `mVal`). -/
noncomputable def gY (Y : Type) [Fintype Y] [LinearOrder Y] [Nonempty Y] (v : ℕ) : Y :=
  if h : v < Fintype.card Y then enumY Y ⟨v, h⟩ else enumY Y ⟨0, Fintype.card_pos⟩

noncomputable def idxY (Y : Type) [Fintype Y] [LinearOrder Y] (y : Y) : ℕ :=
  ((Equiv.ofBijective (enumY Y) (enumY_bijective Y)).symm y).val

def mVal (Y : Type) [Fintype Y] (s d : ℕ) : ℕ :=
  min (Fintype.card Y) (min (2 * s + 1) (2 ^ (d + 1) - 1))

/-- The both-roles heap table: the cell for heap node `v` (present when
`2v+1 < m`) stores its children pair, with the least label as fallback right
child when `2v+2 = m`, and outputs `gY v`. The same cell is read in the node
role and in the leaf role. -/
noncomputable def heapD (Y : Type) [Fintype Y] [LinearOrder Y] [Nonempty Y] (s d : ℕ) :
    Database (Y × Y) Y :=
  fun p => if idxY Y p.1 < mVal Y s d ∧ idxY Y p.1 % 2 = 1 ∧
      idxY Y p.2 = (if idxY Y p.1 + 1 < mVal Y s d then idxY Y p.1 + 1 else 0) then
    some (gY Y ((idxY Y p.1 - 1) / 2)) else none

noncomputable def cellY (Y : Type) [Fintype Y] [LinearOrder Y] [Nonempty Y] (s d v : ℕ) :
    Y × Y :=
  (gY Y (2 * v + 1), gY Y (if 2 * v + 2 < mVal Y s d then 2 * v + 2 else 0))

def overlapEnc (Y : Type) : QueryEncoding (Y × Y) Unit Unit (Y × Y) Y where
  leaf := fun _ => id
  node := fun _ => id
  leaf_injective := fun _ => Function.injective_id
  node_injective := fun _ => Function.injective_id

noncomputable def heapTic (Y : Type) [Fintype Y] [LinearOrder Y] [Nonempty Y] : TpIC 1 Y :=
  ⟨TupleLen.ofNat 1 (by norm_num) le_rfl, fun _ => (0, gY Y 0)⟩

theorem gY_of_lt [Fintype Y] [LinearOrder Y] [Nonempty Y] {v : ℕ} (h : v < Fintype.card Y) :
    gY Y v = enumY Y ⟨v, h⟩ := by
  simp [gY, h]

theorem idxY_gY [Fintype Y] [LinearOrder Y] [Nonempty Y] {v : ℕ} (h : v < Fintype.card Y) : idxY Y (gY Y v) = v := by
  simp [idxY, gY_of_lt h]

theorem idxY_lt [Fintype Y] [LinearOrder Y] (y : Y) : idxY Y y < Fintype.card Y :=
  ((Equiv.ofBijective (enumY Y) (enumY_bijective Y)).symm y).isLt

theorem gY_idxY [Fintype Y] [LinearOrder Y] [Nonempty Y] (y : Y) : gY Y (idxY Y y) = y := by
  have hfin : (⟨idxY Y y, idxY_lt y⟩ : Fin (Fintype.card Y)) =
      (Equiv.ofBijective (enumY Y) (enumY_bijective Y)).symm y := Fin.ext rfl
  rw [gY_of_lt (idxY_lt y), hfin]
  have h := Equiv.apply_symm_apply (Equiv.ofBijective (enumY Y) (enumY_bijective Y)) y
  exact h

theorem gY_inj [Fintype Y] [LinearOrder Y] [Nonempty Y] {a b : ℕ} (ha : a < Fintype.card Y) (hb : b < Fintype.card Y)
    (h : gY Y a = gY Y b) : a = b := by
  have h' := congrArg (idxY Y) h
  rwa [idxY_gY ha, idxY_gY hb] at h'

theorem gY_zero_le [Fintype Y] [LinearOrder Y] [Nonempty Y] (y : Y) : gY Y 0 ≤ y := by
  conv_rhs => rw [← gY_idxY (Y := Y) y]
  rw [gY_of_lt Fintype.card_pos, gY_of_lt (idxY_lt y)]
  exact (enumY Y).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))

theorem mVal_le_card [Fintype Y] (s d : ℕ) : mVal Y s d ≤ Fintype.card Y :=
  min_le_left _ _

theorem mVal_le_two_s [Fintype Y] (s d : ℕ) : mVal Y s d ≤ 2 * s + 1 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

theorem mVal_le_cap [Fintype Y] (s d : ℕ) : mVal Y s d ≤ 2 ^ (d + 1) - 1 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

theorem mVal_pos [Fintype Y] [Nonempty Y] (s d : ℕ) : 0 < mVal Y s d := by
  have hpow : 2 ≤ 2 ^ (d + 1) := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_min Fintype.card_pos (lt_min (by omega) (by omega))

theorem heapD_eq_some [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d : ℕ} {p : Y × Y} {u : Y} (h : heapD Y s d p = some u) :
    idxY Y p.1 < mVal Y s d ∧ idxY Y p.1 % 2 = 1 ∧
      idxY Y p.2 = (if idxY Y p.1 + 1 < mVal Y s d then idxY Y p.1 + 1 else 0) ∧
      u = gY Y ((idxY Y p.1 - 1) / 2) := by
  unfold heapD at h
  by_cases hcond : idxY Y p.1 < mVal Y s d ∧ idxY Y p.1 % 2 = 1 ∧
      idxY Y p.2 = (if idxY Y p.1 + 1 < mVal Y s d then idxY Y p.1 + 1 else 0)
  · rw [ite_eq_left hcond] at h
    exact ⟨hcond.1, hcond.2.1, hcond.2.2, Option.some.inj h.symm⟩
  · rw [ite_eq_right hcond] at h
    simp at h

theorem heapD_cell [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d v : ℕ} (h : 2 * v + 1 < mVal Y s d) :
    heapD Y s d (cellY Y s d v) = some (gY Y v) := by
  have h1 : idxY Y (gY Y (2 * v + 1)) = 2 * v + 1 :=
    idxY_gY (lt_of_lt_of_le h (mVal_le_card s d))
  have h2 : idxY Y (gY Y (if 2 * v + 2 < mVal Y s d then 2 * v + 2 else 0)) =
      (if 2 * v + 2 < mVal Y s d then 2 * v + 2 else 0) := by
    apply idxY_gY
    by_cases hc : 2 * v + 2 < mVal Y s d <;> simp only [hc, ↓reduceIte]
    · exact lt_of_lt_of_le hc (mVal_le_card s d)
    · exact Fintype.card_pos
  have h3 : (2 * v + 1 - 1) / 2 = v := by omega
  simp only [heapD, cellY, h1, h2, h3]
  rw [ite_eq_left ⟨h, by omega, trivial⟩]

theorem heapD_fresh [Fintype Y] [LinearOrder Y] [Nonempty Y] (s d : ℕ) : heapD Y s d (gY Y 0, gY Y 0) = none := by
  simp [heapD, idxY_gY Fintype.card_pos]

theorem heapD_size_le [Fintype Y] [LinearOrder Y] [Nonempty Y] (s d : ℕ) :
    (heapD Y s d).size ≤ s := by
  rw [Database.size]
  calc (Finset.univ.filter fun x => (heapD Y s d x).isSome).card
      ≤ (Finset.image (cellY Y s d) (Finset.range s)).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter] at hp
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hp.2
        obtain ⟨h1, h2, h3, -⟩ := heapD_eq_some hu
        set v := (idxY Y p.1 - 1) / 2 with hv
        have hidx1 : idxY Y p.1 = 2 * v + 1 := by omega
        have hvs : v < s := by
          have hm := mVal_le_two_s (Y := Y) s d
          omega
        refine Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hvs, ?_⟩
        apply Prod.ext
        · show gY Y (2 * v + 1) = p.1
          rw [← hidx1, gY_idxY]
        · show gY Y (if 2 * v + 2 < mVal Y s d then 2 * v + 2 else 0) = p.2
          rw [← gY_idxY (Y := Y) p.2, h3, hidx1,
            show 2 * v + 1 + 1 = 2 * v + 2 from by ring]
      _ ≤ (Finset.range s).card := Finset.card_image_le
      _ = s := Finset.card_range s

theorem resolve_heap_cell [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d v : ℕ}
    (hv : v < mVal Y s d) (h : 2 * v + 1 < mVal Y s d) :
    resolvePair id (heapD Y s d) (gY Y v) = some (cellY Y s d v) := by
  refine resolvePair_eq_some (heapD_cell h) fun q hq => ?_
  have hq' : heapD Y s d q = some (gY Y v) := hq
  obtain ⟨h1, h2, h3, hu⟩ := heapD_eq_some hq'
  have hveq : v = (idxY Y q.1 - 1) / 2 :=
    gY_inj (lt_of_lt_of_le hv (mVal_le_card s d))
      (lt_of_le_of_lt (by omega) (lt_of_lt_of_le h1 (mVal_le_card s d))) hu
  have hidx1 : idxY Y q.1 = 2 * v + 1 := by omega
  apply Prod.ext
  · show q.1 = gY Y (2 * v + 1)
    rw [← gY_idxY (Y := Y) q.1, hidx1]
  · show q.2 = gY Y (if 2 * v + 2 < mVal Y s d then 2 * v + 2 else 0)
    rw [← gY_idxY (Y := Y) q.2, h3, hidx1, show 2 * v + 1 + 1 = 2 * v + 2 from by ring]

theorem resolve_heap_none [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d v : ℕ}
    (hv : v < mVal Y s d) (h : ¬ 2 * v + 1 < mVal Y s d) :
    resolvePair id (heapD Y s d) (gY Y v) = none := by
  cases hr : resolvePair id (heapD Y s d) (gY Y v) with
  | none => rfl
  | some q =>
      have hspec : heapD Y s d q = some (gY Y v) := resolvePair_spec hr
      obtain ⟨h1, h2, -, hu⟩ := heapD_eq_some hspec
      have hveq : v = (idxY Y q.1 - 1) / 2 :=
        gY_inj (lt_of_lt_of_le hv (mVal_le_card s d))
          (lt_of_le_of_lt (by omega) (lt_of_lt_of_le h1 (mVal_le_card s d))) hu
      have hidx1 : idxY Y q.1 = 2 * v + 1 := by omega
      omega

/-- After inserting the least pair with answer `gY v`, both-role resolution
at `gY v` is that least pair. -/
theorem resolve_heap_update [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d v : ℕ} :
    resolvePair id (Function.update (heapD Y s d) (gY Y 0, gY Y 0) (some (gY Y v)))
        (gY Y v) =
      some (gY Y 0, gY Y 0) := by
  have hmin : (Finset.univ.filter fun a : Lex (Y × Y) =>
        Function.update (heapD Y s d) (gY Y 0, gY Y 0) (some (gY Y v))
          (ofLex a) = some (gY Y v)).min = ↑(toLex (gY Y 0, gY Y 0)) := by
    apply le_antisymm
    · apply Finset.min_le
      simp [Function.update_self]
    · apply Finset.le_min
      intro b hb
      rw [WithTop.coe_le_coe]
      obtain ⟨p1, p2, rfl⟩ : ∃ p1 p2 : Y, b = toLex (p1, p2) :=
        ⟨(ofLex b).1, (ofLex b).2, by simp⟩
      rcases lt_or_eq_of_le (gY_zero_le (Y := Y) p1) with hlt | heq
      · exact Prod.Lex.left _ _ hlt
      · subst heq
        exact Prod.Lex.right _ (gY_zero_le (Y := Y) p2)
  simp only [resolvePair, leastPre, leastOf, id_eq, hmin]
  rfl

theorem targets_heap_subset [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d : ℕ} :
    ∀ {h t : ℕ}, t < mVal Y s d →
      ∀ y ∈ targetsWith (fun _ => resolvePair id (heapD Y s d)) (Skeleton.perfect h)
        (fun _ => ()) (gY Y t), ∃ v < mVal Y s d, y = gY Y v := by
  intro h
  induction h with
  | zero =>
      intro t ht y hy
      simp only [Skeleton.perfect_zero, targetsWith, List.mem_singleton] at hy
      exact ⟨t, ht, hy⟩
  | succ h ih =>
      intro t ht y hy
      cases hr : resolvePair id (heapD Y s d) (gY Y t) with
      | none =>
          simp only [Skeleton.perfect_succ, targetsWith, hr, List.mem_cons,
            List.not_mem_nil, or_false] at hy
          exact ⟨t, ht, hy⟩
      | some c =>
          have hcell : 2 * t + 1 < mVal Y s d := by
            by_contra hc
            rw [resolve_heap_none ht hc] at hr
            simp at hr
          have hc : c = cellY Y s d t := by
            rw [resolve_heap_cell ht hcell] at hr
            exact Option.some.inj hr.symm
          simp only [Skeleton.perfect_succ, targetsWith, hr, hc, cellY, List.mem_cons,
            List.mem_append] at hy
          rcases hy with rfl | hleft | hright
          · exact ⟨t, ht, rfl⟩
          · exact ih hcell y hleft
          · refine ih (t := if 2 * t + 2 < mVal Y s d then 2 * t + 2 else 0) ?_ y hright
            by_cases hc2 : 2 * t + 2 < mVal Y s d
            · rw [ite_eq_left hc2]; exact hc2
            · rw [ite_eq_right hc2]; exact mVal_pos s d

/-- Heap descendant presence: if `v` is a heap descendant of `t` within `k`
levels (the interval condition) and `v < m`, then `gY v` is present in the
depth-`h` extraction rooted at `gY t`, for `k ≤ h`. -/
theorem mem_targets_heap_desc [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d : ℕ} :
    ∀ {h t v k : ℕ}, v < mVal Y s d → k ≤ h →
      (t + 1) * 2 ^ k ≤ v + 1 → v + 1 < (t + 2) * 2 ^ k →
      gY Y v ∈ targetsWith (fun _ => resolvePair id (heapD Y s d)) (Skeleton.perfect h)
        (fun _ => ()) (gY Y t) := by
  intro h
  induction h with
  | zero =>
      intro t v k hv hk h1 h2
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [pow_zero, mul_one] at h1 h2
      have hvt : v = t := by omega
      subst hvt
      simp [targetsWith]
  | succ h ih =>
      intro t v k hv hk h1 h2
      by_cases hk0 : k = 0
      · subst hk0
        simp only [pow_zero, mul_one] at h1 h2
        have hvt : v = t := by omega
        subst hvt
        simp only [Skeleton.perfect_succ, targetsWith, List.mem_cons]
        exact Or.inl trivial
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hk' : k' ≤ h := by omega
        have hpow : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
        by_cases hside : v + 1 < (2 * t + 3) * 2 ^ k'
        · have hc : 2 * t + 1 < mVal Y s d := by
            have hle : 2 * t + 2 ≤ (t + 1) * 2 ^ (k' + 1) := by
              rw [pow_succ]
              nlinarith [hpow]
            have h1' : (t + 1) * 2 ^ (k' + 1) ≤ v + 1 := h1
            omega
          have ht : t < mVal Y s d := by omega
          rw [Skeleton.perfect_succ]
          simp only [targetsWith, resolve_heap_cell ht hc, cellY, List.mem_cons,
            List.mem_append]
          refine Or.inr (Or.inl (ih hv hk' ?_ ?_))
          · rw [pow_succ] at h1
            nlinarith [h1]
          · nlinarith [hside]
        · have hc : 2 * t + 2 < mVal Y s d := by
            have hle : 2 * t + 3 ≤ (2 * t + 3) * 2 ^ k' :=
              Nat.le_mul_of_pos_right _ (by positivity)
            omega
          have ht : t < mVal Y s d := by omega
          rw [Skeleton.perfect_succ]
          simp only [targetsWith, resolve_heap_cell ht (by omega), cellY,
            ite_eq_left hc, List.mem_cons, List.mem_append]
          refine Or.inr (Or.inr (ih hv hk' ?_ ?_))
          · nlinarith [hside]
          · rw [pow_succ] at h2
            nlinarith [h2]

theorem mem_targets_heap [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d v : ℕ}
    (hv : v < mVal Y s d) :
    gY Y v ∈ targetsWith (fun _ => resolvePair id (heapD Y s d)) (Skeleton.perfect d)
      (fun _ => ()) (gY Y 0) := by
  set k := Nat.log2 (v + 1) with hk
  have hcap : v + 1 < 2 ^ (d + 1) := by
    have h1 := mVal_le_cap (Y := Y) s d
    have hpow : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
    omega
  have hk_le : k ≤ d := by
    by_contra hc
    have h1 : 2 ^ (d + 1) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ k ≤ v + 1 := by
      rw [hk, Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self 2 (by omega)
    omega
  refine mem_targets_heap_desc hv hk_le ?_ ?_
  · simp only [zero_add, one_mul]
    rw [hk, Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 (by omega)
  · have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (v + 1)
    rw [← Nat.log2_eq_log_two, ← hk, pow_succ] at h
    omega

theorem onlineLabel_heap_apply [Fintype Y] [LinearOrder Y] [Nonempty Y] (d : ℕ)
    (D : Database (Y × Y) Y) (a : Fin 1) (i : Fin (![heapTic Y] a).1.len) :
    onlineLabel (multiExtract (overlapEnc Y) (fun _ => d)) ![heapTic Y]
        (fun _ _ => none) 0 D a i =
      extract (overlapEnc Y) d (gY Y 0) D := by
  have hinj : Function.Injective (heapTic Y).idx := by
    intro p q _
    apply Fin.ext
    have hp := p.isLt
    have hq := q.isLt
    have hlen : (heapTic Y).1.len = 1 := rfl
    omega
  fin_cases a
  simp only [onlineLabel, multiExtract, heapTic]
  split_ifs with h
  · rfl
  · exact absurd hinj h

theorem heap_change_iff [Fintype Y] [LinearOrder Y] [Nonempty Y] {s d : ℕ} {y : Y} :
    onlineLabel (multiExtract (overlapEnc Y) (fun _ => d)) ![heapTic Y]
        (fun _ _ => none) 0
        (Function.update (heapD Y s d) (gY Y 0, gY Y 0) (some y)) ≠
      onlineLabel (multiExtract (overlapEnc Y) (fun _ => d)) ![heapTic Y]
        (fun _ _ => none) 0 (heapD Y s d) ↔
    ∃ v < mVal Y s d, y = gY Y v := by
  constructor
  · intro hne
    by_contra hnot
    apply hne
    funext a i
    rw [onlineLabel_heap_apply, onlineLabel_heap_apply]
    refine extract_eq_of_not_mem (overlapEnc Y) (heapD_fresh s d) fun hymem => ?_
    obtain ⟨v, hv, hy⟩ := targets_heap_subset (mVal_pos (Y := Y) s d) y hymem
    exact hnot ⟨v, hv, hy⟩
  · rintro ⟨v, hv, rfl⟩ heq
    have hNne : resolvePair ((overlapEnc Y).node ())
        (Function.update (heapD Y s d) (gY Y 0, gY Y 0) (some (gY Y v))) (gY Y v) ≠
        resolvePair ((overlapEnc Y).node ()) (heapD Y s d) (gY Y v) := by
      show resolvePair id (Function.update (heapD Y s d) (gY Y 0, gY Y 0)
          (some (gY Y v))) (gY Y v) ≠ resolvePair id (heapD Y s d) (gY Y v)
      rw [resolve_heap_update]
      intro hcontra
      have hspec : heapD Y s d (gY Y 0, gY Y 0) = some (gY Y v) :=
        resolvePair_spec hcontra.symm
      rw [heapD_fresh] at hspec
      simp at hspec
    have hLne : resolvePair ((overlapEnc Y).leaf ())
        (Function.update (heapD Y s d) (gY Y 0, gY Y 0) (some (gY Y v))) (gY Y v) ≠
        resolvePair ((overlapEnc Y).leaf ()) (heapD Y s d) (gY Y v) := hNne
    have hNagree : ∀ u, u ≠ gY Y v →
        resolvePair ((overlapEnc Y).node ())
            (Function.update (heapD Y s d) (gY Y 0, gY Y 0) (some (gY Y v))) u =
          resolvePair ((overlapEnc Y).node ()) (heapD Y s d) u :=
      fun u hu => resolvePair_update id (heapD_fresh s d) hu
    refine extract_ne_of_mem (overlapEnc Y) (mem_targets_heap hv) hNne hNagree hLne ?_
    have h' := congrFun (congrFun heq 0)
      (⟨0, by simp [heapTic]⟩ : Fin (![heapTic Y] 0).1.len)
    rwa [onlineLabel_heap_apply, onlineLabel_heap_apply] at h'

end Heap

/-- Attainment: the fully overlapping heap instance has instability exactly
`min(1, min(2s+1, 2^(d+1)-1)/|Y|)`. -/
theorem heap_instability_eq {Y : Type} [Fintype Y] [LinearOrder Y] [Nonempty Y]
    [UniformAnswerMeasure (((Y × Y) →ₒ Y))] (s d : ℕ) :
    Database.instability
        (onlineLabel (multiExtract (overlapEnc Y) (fun _ => d)) ![heapTic Y]
          (fun _ _ => none) 0) (s + 1) =
      min 1 ((min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) / Fintype.card Y) := by
  apply le_antisymm
  · exact instability_le (overlapEnc Y) (fun _ => d) (heapTic Y) (fun _ _ => none) 0 s d
      ⟨0, by simp [heapTic]⟩ rfl rfl
  · classical
    have hcastmin : ((min (2 * s + 1) (2 ^ (d + 1) - 1) : ℕ) : ENNReal) =
        (min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) := by
      rcases le_total (2 * s + 1) (2 ^ (d + 1) - 1) with h | h
      · rw [min_eq_left h, min_eq_left (by exact_mod_cast h)]
        push_cast
        ring
      · rw [min_eq_right h, min_eq_right (by exact_mod_cast h)]
        exact_mod_cast rfl
    have hformula : min 1 ((min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) /
          Fintype.card Y) =
        (mVal Y s d : ENNReal) / Fintype.card Y := by
      by_cases hcase : min (2 * s + 1) (2 ^ (d + 1) - 1) ≤ Fintype.card Y
      · have hm : mVal Y s d = min (2 * s + 1) (2 ^ (d + 1) - 1) := min_eq_right hcase
        rw [hm, hcastmin]
        apply min_eq_right
        calc (min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) / Fintype.card Y
            ≤ (Fintype.card Y : ENNReal) / Fintype.card Y := by
              gcongr
              rw [← hcastmin]
              exact_mod_cast hcase
          _ = 1 := ENNReal.div_self
              (by exact_mod_cast Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)
      · have hm : mVal Y s d = Fintype.card Y := min_eq_left (le_of_not_ge hcase)
        rw [hm, ENNReal.div_self (by exact_mod_cast Fintype.card_pos.ne')
          (ENNReal.natCast_ne_top _)]
        apply min_eq_left
        calc (1 : ENNReal) = (Fintype.card Y : ENNReal) / Fintype.card Y :=
              (ENNReal.div_self (by exact_mod_cast Fintype.card_pos.ne')
                (ENNReal.natCast_ne_top _)).symm
          _ ≤ (min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) / Fintype.card Y := by
              gcongr
              rw [← hcastmin]
              exact_mod_cast le_of_not_ge hcase
    rw [hformula, Database.instability_eq_iSup]
    refine le_iSup_of_le _ (le_iSup_of_le (heapD Y s d) (le_iSup_of_le rfl
      (le_iSup_of_le (Nat.lt_succ_of_le (heapD_size_le s d))
        (le_iSup_of_le (gY Y 0, gY Y 0) (le_iSup_of_le (heapD_fresh s d) ?_)))))
    have hfilter : (Finset.univ.filter fun y : Y =>
          onlineLabel (multiExtract (overlapEnc Y) (fun _ => d)) ![heapTic Y]
              (fun _ _ => none) 0
              (Function.update (heapD Y s d) (gY Y 0, gY Y 0) (some y)) ≠
            onlineLabel (multiExtract (overlapEnc Y) (fun _ => d)) ![heapTic Y]
              (fun _ _ => none) 0 (heapD Y s d)) =
        Finset.image (gY Y) (Finset.range (mVal Y s d)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_range, heap_change_iff]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
    rw [hfilter, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact gY_inj (lt_of_lt_of_le ha (mVal_le_card s d))
      (lt_of_lt_of_le hb (mVal_le_card s d)) hab

/-- **Exact sup with attainment.** For every `s`, `d` and finite nonempty
linearly ordered `Y`, the instability of a singleton online extraction whose
selected position has depth `d` is at most
`min(1, min(2s+1, 2^(d+1)-1)/|Y|)` for every query encoding (ranges may
overlap), and this value is attained, by the fully overlapping heap
instance. The upper side is #4770's present-labels cap argument combined
with the pinned `2s+1` bound; attainment is the new both-roles heap table. -/
theorem result (Y : Type) [Fintype Y] [LinearOrder Y] [Nonempty Y] (s d : ℕ) :
    (∀ {X Msg Salt : Type} [Fintype X] [DecidableEq X] [Fintype Msg] [LinearOrder Msg]
        [Fintype Salt] [LinearOrder Salt] [UniformAnswerMeasure ((X →ₒ Y))]
        (enc : QueryEncoding X Unit Unit (Msg × Salt) Y) {k : ℕ} (dvec : Fin k → ℕ)
        (tic : TpIC k Y) (Dfix : Fin k → Database X Y) (j : Fin k)
        (i : Fin tic.1.len), (tic.2 i).1 = j →
        dvec (Fin.castLE tic.1.len_le i) = d →
        Database.instability (onlineLabel (multiExtract enc dvec) ![tic] Dfix j) (s + 1) ≤
          min 1 ((min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) / Fintype.card Y)) ∧
    ∃ (enc : QueryEncoding (Y × Y) Unit Unit (Y × Y) Y) (tic : TpIC 1 Y)
        (Dfix : Fin 1 → Database (Y × Y) Y),
      @Database.instability (Y × Y) Y _ inferInstance
          (UniformAnswerMeasure.ofFiniteNonempty ((Y × Y) →ₒ Y)).toAnswerMeasure
          (onlineLabel (multiExtract enc (fun _ => d)) ![tic] Dfix 0) (s + 1) =
        min 1 ((min (2 * s + 1) (2 ^ (d + 1) - 1) : ENNReal) / Fintype.card Y) := by
  constructor
  · intro X Msg Salt _ _ _ _ _ _ _ enc k dvec tic Dfix j i hi hd
    exact instability_le enc dvec tic Dfix j s d i hi hd
  · refine ⟨overlapEnc Y, heapTic Y, fun _ _ => none, ?_⟩
    exact @heap_instability_eq Y _ _ _
      (UniformAnswerMeasure.ofFiniteNonempty ((Y × Y) →ₒ Y)) s d

end Gate100
