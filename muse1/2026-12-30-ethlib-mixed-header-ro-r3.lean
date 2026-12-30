import EthLib.Consensus.Proofs.LightClient.ExecutionRandomOracle

open EthLib.Base EthLib.Consensus EthLib.Serialization.Ssz
  EthLib.Serialization.Ssz.RandomOracle
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Merkle.RandomOracle (Collision experimentWith
  experimentWith_queryBound)

namespace MixedHeaderRo

/-- The all-zero digest, as a value of the oracle's answer type. -/
private def zeroDigest : Hash32 :=
  ⟨zeroChunk.data, by
    have h := zeroChunk_size
    simpa [bytesPerChunk] using h⟩

/-- A fresh answer fires the bad event only by matching an old answer or by
being the all-zero digest at the all-zero pair input. -/
private theorem prEvent_bad_cacheQuery_le {Q : Nat}
    {c : HashOracle.QueryCache} {t : ByteArray}
    (hc : ¬ (Collision c ∨ c (zeroChunk ++ zeroChunk) = some zeroDigest) ∨
      ¬ QueryCache.enncard c ≤ Q)
    (ht : c t = none) :
    Pr{let u ← $ᵗ Hash32}[(Collision (c.cacheQuery t u) ∨
        (c.cacheQuery t u) (zeroChunk ++ zeroChunk) = some zeroDigest) ∧
      QueryCache.enncard (c.cacheQuery t u) ≤ Q] ≤ (Q : ℝ≥0∞) / Nat.card Hash32 := by
  classical
  by_cases hsize : QueryCache.enncard c ≤ Q
  · have hbad : ¬ Collision c ∧ c (zeroChunk ++ zeroChunk) ≠ some zeroDigest := by
      rcases hc with h | h
      · exact ⟨fun hcol => h (Or.inl hcol), fun hz => h (Or.inr hz)⟩
      · exact absurd hsize h
    by_cases hlt : QueryCache.enncard c < Q
    · have hsub : ∀ u : Hash32,
          (Collision (c.cacheQuery t u) ∨
              (c.cacheQuery t u) (zeroChunk ++ zeroChunk) = some zeroDigest) ∧
            QueryCache.enncard (c.cacheQuery t u) ≤ Q →
          u ∈ insert zeroDigest (Sigma.snd '' c.toSet) := by
        rintro u ⟨hbad', -⟩
        rcases hbad' with hcol | hz
        · exact Or.inr (EthLib.Cryptography.Merkle.RandomOracle.collision_cacheQuery
            hbad.1 ht hcol)
        · by_cases ht0 : t = zeroChunk ++ zeroChunk
          · subst ht0
            simp [QueryCache.cacheQuery] at hz
            exact Or.inl hz
          · rw [QueryCache.cacheQuery_of_ne _ _ (Ne.symm ht0)] at hz
            exact absurd hz hbad.2
      refine (prEvent_mono _ _ _ hsub).trans ?_
      let : MeasurableSpace Hash32 := ⊤
      rw [prEvent_eq_evalDist_of_discrete]
      refine (SampleableType.evalDist_uniformSample_le_encard_div
        (insert zeroDigest (Sigma.snd '' c.toSet))).trans ?_
      have henc : (insert zeroDigest (Sigma.snd '' c.toSet)).encard ≤
          c.toSet.encard + 1 :=
        (Set.encard_insert_le _ _).trans
          (add_le_add_right (Set.encard_image_le _ _) 1)
      have hQ : (c.toSet.encard : ℝ≥0∞) + 1 ≤ Q := by
        have henn : QueryCache.enncard c = (c.toSet.encard : ℝ≥0∞) := by
          rw [QueryCache.enncard]
        rw [henn] at hlt
        have hlt' : c.toSet.encard < Q := by exact_mod_cast hlt
        have hle : c.toSet.encard + 1 ≤ Q := by omega
        exact_mod_cast hle
      calc ((insert zeroDigest (Sigma.snd '' c.toSet)).encard : ℝ≥0∞) / Nat.card Hash32
          ≤ ((c.toSet.encard : ℝ≥0∞) + 1) / Nat.card Hash32 := by
            gcongr
            exact_mod_cast henc
        _ ≤ (Q : ℝ≥0∞) / Nat.card Hash32 := by gcongr
    · -- The cache is already full, so a fresh entry breaks the size bound.
      have heq : QueryCache.enncard c = Q := le_antisymm hsize (le_of_not_gt hlt)
      have hfalse : ∀ u : Hash32, ¬ ((Collision (c.cacheQuery t u) ∨
            (c.cacheQuery t u) (zeroChunk ++ zeroChunk) = some zeroDigest) ∧
          QueryCache.enncard (c.cacheQuery t u) ≤ Q) := by
        intro u hu
        rw [QueryCache.enncard_cacheQuery c t u ht, heq] at hu
        have hlt' : (Q : ℝ≥0∞) < Q + 1 :=
          ENNReal.lt_add_right (by simp) one_ne_zero
        exact absurd hu.2 (not_le_of_gt hlt')
      simp only [hfalse, prEvent_false]
      exact zero_le
  · -- The cache is already over the size bound, and it only grows.
    have hfalse : ∀ u : Hash32, ¬ ((Collision (c.cacheQuery t u) ∨
          (c.cacheQuery t u) (zeroChunk ++ zeroChunk) = some zeroDigest) ∧
        QueryCache.enncard (c.cacheQuery t u) ≤ Q) := by
      intro u hu
      exact hsize ((QueryCache.enncard_mono
        (QueryCache.le_cacheQuery c ht)).trans hu.2)
    simp only [hfalse, prEvent_false]
    exact zero_le

/-- The birthday bound, with the all-zero pair answering zero as a second
bad event of the same cost. -/
private theorem prEvent_experimentWith_bad_le {γ β : Type}
    (extraction : γ → OracleComp HashOracle β) (wins : β → Prop)
    (bad : ∀ {cache : HashOracle.QueryCache} {claim : γ} {outcome : β},
      simulateQ cache.toPartialImpl (extraction claim) = some outcome → wins outcome →
        Collision cache ∨ cache (zeroChunk ++ zeroChunk) = some zeroDigest)
    (adversary : OracleComp (unifSpec + HashOracle) γ) {Q : Nat}
    (hQ : IsQueryBoundP (experimentWith extraction adversary)
      (fun t => t.isRight = true) Q) :
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith extraction adversary)).run ∅}[wins z.1] ≤
      Q * ((Q : ℝ≥0∞) / Nat.card Hash32) := by
  classical
  let P := fun c : HashOracle.QueryCache =>
    (Collision c ∨ c (zeroChunk ++ zeroChunk) = some zeroDigest) ∧
      QueryCache.enncard c ≤ Q
  have hfresh : ∀ (t : ByteArray) (c : HashOracle.QueryCache), ¬ P c → c t = none →
      Pr{let u ← $ᵗ Hash32}[P (c.cacheQuery t u)] ≤ (Q : ℝ≥0∞) / Nat.card Hash32 := by
    intro t c hc ht
    refine prEvent_bad_cacheQuery_le ?_ ht
    by_cases hsize : QueryCache.enncard c ≤ Q
    · exact Or.inl (fun hbad => hc ⟨hbad, hsize⟩)
    · exact Or.inr hsize
  have h := prEvent_run_le_of_fresh_bound_of_isQueryBoundP P
    (by simp [P, Collision]) ((Q : ℝ≥0∞) / Nat.card Hash32)
    (ENNReal.div_ne_top (by simp) (by exact_mod_cast (Nat.card_pos.ne' : Nat.card Hash32 ≠ 0)))
    hfresh (experimentWith extraction adversary) hQ
  refine (prEvent_mono_of_support _ _ _ ?_).trans h
  intro z hz0 hwins
  have hz := hz0
  simp only [experimentWith, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨claim, cache⟩, -, hz⟩ := hz
  rw [QueryImpl.simulateQ_add_liftComp_right] at hz
  exact ⟨bad (QueryImpl.simulateQ_toPartialImpl_snd_of_mem_support_run_simulateQ_withCaching
      _ (extraction claim) hz) hwins,
    enncard_le_of_mem_support_run_unifFwdImpl_add_randomOracle hQ hz0⟩

/-- The last leaf of a shallower perfect tree, against the last pair of a
deeper one, under no collision: the all-zero pair hashes to zero. -/
private theorem perfect_last_zero {hash : ByteArray → ByteArray}
    (width : ∀ x, (hash x).size = 32) :
    ∀ (depth : Nat) (a b : Nat → CommitmentTree),
      CommitmentTree.NoCollision (CommitmentTree.perfectTrees depth a)
        (CommitmentTree.perfectTrees (depth + 1) b) hash →
      (CommitmentTree.perfectTrees depth a).Complete →
      (CommitmentTree.perfectTrees (depth + 1) b).Complete →
      (CommitmentTree.perfectTrees depth a).root hash =
        (CommitmentTree.perfectTrees (depth + 1) b).root hash →
      a (2 ^ depth - 1) = .leaf zeroChunk →
      b (2 ^ (depth + 1) - 2) = .leaf zeroChunk →
      b (2 ^ (depth + 1) - 1) = .leaf zeroChunk →
      hash (zeroChunk ++ zeroChunk) = zeroChunk
  | 0, a, b, _clean, _compA, _compB, same, ha, hb0, hb1 => by
    simp only [CommitmentTree.perfectTrees] at same
    norm_num at ha hb0 hb1
    rw [ha, hb0, hb1] at same
    simp only [CommitmentTree.root, combineM] at same
    exact same.symm
  | depth + 1, a, b, clean, compA, compB, same, ha, hb0, hb1 => by
    have hpow : 0 < 2 ^ depth := Nat.pos_of_neZero _
    simp only [CommitmentTree.perfectTrees] at clean compA compB same
    obtain ⟨-, hright⟩ := clean.fork_roots compA compB same width
    have cleanRight := clean.restrict (CommitmentTree.Included.fork_right _ _ hash)
      (CommitmentTree.Included.fork_right _ _ hash)
    refine perfect_last_zero width depth (fun i => a (i + 2 ^ depth))
      (fun i => b (i + 2 ^ (depth + 1))) cleanRight compA.2 compB.2 hright ?_ ?_ ?_
    · have hidx : 2 ^ depth - 1 + 2 ^ depth = 2 ^ (depth + 1) - 1 := by
        rw [pow_succ]; omega
      simpa [hidx] using ha
    · have hidx : 2 ^ (depth + 1) - 2 + 2 ^ (depth + 1) = 2 ^ (depth + 1 + 1) - 2 := by
        rw [pow_succ]; omega
      simpa [hidx] using hb0
    · have hidx : 2 ^ (depth + 1) - 1 + 2 ^ (depth + 1) = 2 ^ (depth + 1 + 1) - 1 := by
        rw [pow_succ]; omega
      simpa [hidx] using hb1

/-- The last pair of a deeper perfect tree occurs inside it. -/
private theorem perfect_lastPair_included :
    ∀ (depth : Nat) (b : Nat → CommitmentTree) (hash : ByteArray → ByteArray),
      b (2 ^ (depth + 1) - 2) = .leaf zeroChunk →
      b (2 ^ (depth + 1) - 1) = .leaf zeroChunk →
      CommitmentTree.Included (.fork (.leaf zeroChunk) (.leaf zeroChunk))
        (CommitmentTree.perfectTrees (depth + 1) b) hash
  | 0, b, hash, hb0, hb1 => by
    simp only [CommitmentTree.perfectTrees] at ⊢
    norm_num at hb0 hb1
    rw [hb0, hb1]
    exact CommitmentTree.Included.refl _ hash
  | depth + 1, b, hash, hb0, hb1 => by
    have hpow : 0 < 2 ^ (depth + 1) := Nat.pos_of_neZero _
    simp only [CommitmentTree.perfectTrees]
    refine (perfect_lastPair_included depth (fun i => b (i + 2 ^ (depth + 1))) hash ?_ ?_).trans
      (CommitmentTree.Included.fork_right _ _ hash)
    · have hidx : 2 ^ (depth + 1) - 2 + 2 ^ (depth + 1) = 2 ^ (depth + 1 + 1) - 2 := by
        rw [pow_succ]; omega
      simpa [hidx] using hb0
    · have hidx : 2 ^ (depth + 1) - 1 + 2 ^ (depth + 1) = 2 ^ (depth + 1 + 1) - 1 := by
        rw [pow_succ]; omega
      simpa [hidx] using hb1

/-- An execution header's expanded computation is a bounded tree over its
fields: 15 at Capella, 17 from Deneb to Fulu. -/
private theorem headerTree_shape {preset : Preset} {fork : Fork}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (hfork : fork = .shapella ∨ (.dencun ≤ fork ∧ fork < .glamsterdam))
    {header : ExecutionPayloadHeader preset fork} {tree : CommitmentTree}
    (htree : valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
      (SszType.toValue header) = .ok tree) :
    ∃ trees : Array CommitmentTree,
      tree = CommitmentTree.bounded trees (if fork = .shapella then 15 else 17) ∧
      trees.size ≤ (if fork = .shapella then 15 else 17) := by
  obtain ⟨fields, hdesc⟩ : ∃ fields,
      SszType.desc (ExecutionPayloadHeader preset fork) =
        .container (ExecutionPayloadHeader.names fork) fields := ⟨_, rfl⟩
  obtain ⟨values, hvalue⟩ : ∃ values,
      SszType.toValue header = .seq values := ⟨_, rfl⟩
  have hnames : (ExecutionPayloadHeader.names fork).length =
      (if fork = .shapella then 15 else 17) := by
    rcases hfork with rfl | ⟨hdeneb, hbefore⟩
    · simp only [ExecutionPayloadHeader.names, sinceNames,
        if_pos (by decide : Fork.shapella ≤ Fork.shapella),
        if_neg (by decide : ¬ Fork.dencun ≤ Fork.shapella)]
      rfl
    · have hshapella : Fork.shapella ≤ fork :=
        Nat.le_trans (by decide : Fork.shapella.ctorIdx ≤ Fork.dencun.ctorIdx) hdeneb
      have hforkNe : fork ≠ Fork.shapella := by
        intro h; subst h; exact absurd hdeneb (by decide)
      simp only [ExecutionPayloadHeader.names, sinceNames, if_pos hshapella,
        if_pos hdeneb, hforkNe, if_false]
      rfl
  have hfields : fields.length = (if fork = .shapella then 15 else 17) := by
    have hsound := LawfulSszType.wellFormed (α := ExecutionPayloadHeader preset fork)
    rw [hdesc] at hsound
    exact (wellFormed_container_names hsound).1.symm.trans hnames
  have hnest : 0 < (SszType.desc (ExecutionPayloadHeader preset fork)).nesting := by
    rw [hdesc]; simp [Desc.nesting]
  have htree' : valueTreeAt ((SszType.desc (ExecutionPayloadHeader preset fork)).nesting - 1 + 1)
      (SszType.desc (ExecutionPayloadHeader preset fork)) (SszType.toValue header) =
      .ok tree := by
    rwa [Nat.sub_add_cancel hnest]
  obtain ⟨layout, trees, laid, _materialized, hsize, htreeEq⟩ := valueTreeAt_view htree'
  rw [hdesc, hvalue] at laid
  have hlen : fields.length = values.length := by
    by_contra hne
    simp [merkleLayout, hne] at laid
  simp only [merkleLayout, hlen, bne_self_eq_false, Bool.false_eq_true, ite_false,
    Pure.pure, Except.pure, Except.ok.injEq] at laid
  have hlimit : layout.limit = some fields.length := by
    rw [← laid]; rfl
  have hmixin : layout.mixin = none := by
    rw [← laid]; rfl
  refine ⟨trees, ?_, ?_⟩
  · rw [htreeEq, hlimit, hmixin, hfields]
    rfl
  · have hle := hsize _ hlimit
    rwa [hfields] at hle

/-- What the mixed extraction reports. -/
private abbrev MixedOutcome (preset : Preset) (fork : Fork) :=
  (LightClientHeader preset fork × LightClientHeader preset fork) × Outcome ×
    Option BranchOutcome

/-- The extraction for a mixed pair: the first header cut to Capella, the
second whole, both rehashed, then both branches climbed at node 25. -/
private def mixedExtract {preset : Preset} {fork : Fork}
    (capella : .shapella ≤ fork) (beforeGloas : fork < .glamsterdam)
    (pair : LightClientHeader preset fork × LightClientHeader preset fork) :
    OracleComp HashOracle (MixedOutcome preset fork) := do
  let cut := (pair.1.execution ⟨capella, beforeGloas⟩).toCapella capella
  let whole := pair.2.execution ⟨capella, beforeGloas⟩
  let firstRoot ← (hashTreeRootM oracleHasher
    (SszType.desc (ExecutionPayloadHeader preset .shapella)) (SszType.toValue cut)).run
  let secondRoot ← (hashTreeRootM oracleHasher
    (SszType.desc (ExecutionPayloadHeader preset fork)) (SszType.toValue whole)).run
  match valueTree (SszType.desc (ExecutionPayloadHeader preset .shapella))
      (SszType.toValue cut),
      valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
      (SszType.toValue whole) with
  | .ok firstTree, .ok secondTree => do
    let _ ← rehash firstTree
    let _ ← rehash secondTree
  | _, _ => pure ()
  let climbs ← (match firstRoot >>= toChunk, secondRoot >>= toChunk with
    | .ok firstLeaf, .ok secondLeaf => do
      let climbs ← extractBranches queryHash (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
        { index := EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX
          firstLeaf
          firstBranch := (pair.1.executionBranch capella).toList
          secondLeaf
          secondBranch := (pair.2.executionBranch capella).toList }
      pure (some climbs)
    | _, _ => pure none)
  return (pair, Outcome.mk (SszType.toValue cut) (SszType.toValue whole)
    firstRoot secondRoot, climbs)

/-- The adversary wins: the first header is early, the second is from Deneb,
they share a body root, their execution headers differ, and both branches
climb to that root. -/
private def mixedWins {preset : Preset} {fork : Fork} {config : Config}
    (capella : .shapella ≤ fork) (beforeGloas : fork < .glamsterdam)
    (outcome : MixedOutcome preset fork) : Prop :=
  config.CAPELLA_FORK_EPOCH ≤ computeEpochAtSlot preset outcome.1.1.beacon.slot ∧
    computeEpochAtSlot preset outcome.1.1.beacon.slot < config.DENEB_FORK_EPOCH ∧
    config.DENEB_FORK_EPOCH ≤ computeEpochAtSlot preset outcome.1.2.beacon.slot ∧
    outcome.1.1.beacon.bodyRoot = outcome.1.2.beacon.bodyRoot ∧
    outcome.1.1.execution ⟨capella, beforeGloas⟩ ≠
      outcome.1.2.execution ⟨capella, beforeGloas⟩ ∧
    (outcome.1.1.executionBranch capella).toList.length =
      Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
    (outcome.1.2.executionBranch capella).toList.length =
      Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
    ∃ climbs, outcome.2.2 = some climbs ∧
      climbs.firstRoot = .ok outcome.1.1.beacon.bodyRoot ∧
      climbs.secondRoot = .ok outcome.1.1.beacon.bodyRoot

/-- A replayed winning mixed extraction exposes a cache collision, or the
all-zero pair answers zero. -/
private theorem bad_of_mixedExtract {preset : Preset} {fork : Fork} {config : Config}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (capella : .shapella ≤ fork) (deneb : .dencun ≤ fork)
    (beforeGloas : fork < .glamsterdam)
    {cache : HashOracle.QueryCache}
    {pair : LightClientHeader preset fork × LightClientHeader preset fork}
    {outcome : MixedOutcome preset fork}
    (hrun : simulateQ cache.toPartialImpl (mixedExtract capella beforeGloas pair) =
      some outcome)
    (hwins : mixedWins (config := config) capella beforeGloas outcome) :
    Collision cache ∨ cache (zeroChunk ++ zeroChunk) = some zeroDigest := by
  obtain ⟨f, hf⟩ := cache.exists_agreesWithFn
  obtain ⟨-, -, -, -, -, firstLong, secondLong, climbed, present, firstClimbed,
    secondClimbed⟩ := hwins
  -- Decompose the replay.
  simp only [mixedExtract, simulateQ_bind] at hrun
  obtain ⟨firstRoot, hfirstRoot, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨secondRoot, hsecondRoot, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨_, hrehash, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨climbsOpt, hclimbs, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  simp only [simulateQ_pure] at hrun
  cases hrun
  dsimp only at present firstClimbed secondClimbed firstLong secondLong
  subst present
  split at hclimbs
  · rename_i firstLeaf secondLeaf hfirstLeaf hsecondLeaf
    simp only [simulateQ_bind, simulateQ_pure] at hclimbs
    obtain ⟨_, hbranches, hclimbs⟩ := Option.bind_eq_some_iff.mp hclimbs
    cases hclimbs
    by_cases sameLeaf : firstLeaf = secondLeaf
    · -- One leaf: the Capella-cut root equals the whole-header root.
      subst sameLeaf
      have hroot₁ : firstRoot = .ok ⟨firstLeaf.toArray⟩ :=
        eq_ok_of_bind_toChunk hfirstLeaf
      have hroot₂ : secondRoot = .ok ⟨firstLeaf.toArray⟩ :=
        eq_ok_of_bind_toChunk hsecondLeaf
      -- The roots under the table are the same roots.
      have hfirstTable : (hashTreeRootM (Hasher.ofHash (m := Id) (tableHash f))
          (SszType.desc (ExecutionPayloadHeader preset .shapella))
          (SszType.toValue ((pair.1.execution ⟨capella, beforeGloas⟩).toCapella
            capella))).run = .ok ⟨firstLeaf.toArray⟩ := by
        have h := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hfirstRoot
        rw [evalWithAnswerFn_hashTreeRootM] at h
        rw [← h]; exact hroot₁
      have hsecondTable : (hashTreeRootM (Hasher.ofHash (m := Id) (tableHash f))
          (SszType.desc (ExecutionPayloadHeader preset fork))
          (SszType.toValue (pair.2.execution ⟨capella, beforeGloas⟩))).run =
          .ok ⟨firstLeaf.toArray⟩ := by
        have h := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hsecondRoot
        rw [evalWithAnswerFn_hashTreeRootM] at h
        rw [← h]; exact hroot₂
      obtain ⟨treeA, htreeA, hrootA, hcompA⟩ :=
        valueTree_of_hashTreeRootM (tableHash f) _ _ _ hfirstTable
      obtain ⟨treeB, htreeB, hrootB, hcompB⟩ :=
        valueTree_of_hashTreeRootM (tableHash f) _ _ _ hsecondTable
      -- Both computations were rehashed, so their messages are cached.
      have hcached : ∀ {tree : CommitmentTree} {result : Bytes × List Bytes},
          simulateQ cache.toPartialImpl (rehash tree) = some result →
          ∀ x ∈ tree.messages (tableHash f), cache x = some (f x) := by
        intro tree result hreplay x hx
        have heval := cache.evalWithAnswerFn_eq_of_agreesWithFn hf _ hreplay
        rw [evalWithAnswerFn_rehash] at heval
        subst heval
        obtain ⟨digest, hdigest⟩ := cached_of_rehash hreplay x hx
        rw [hdigest, hf hdigest]
      have hreplayA : ∃ result, simulateQ cache.toPartialImpl (rehash treeA) =
          some result := by
        rw [htreeA, htreeB] at hrehash
        simp only [simulateQ_bind] at hrehash
        obtain ⟨result, hresult, -⟩ := Option.bind_eq_some_iff.mp hrehash
        exact ⟨result, hresult⟩
      have hreplayB : ∃ result, simulateQ cache.toPartialImpl (rehash treeB) =
          some result := by
        rw [htreeA, htreeB] at hrehash
        simp only [simulateQ_bind] at hrehash
        obtain ⟨_, -, hrehash⟩ := Option.bind_eq_some_iff.mp hrehash
        obtain ⟨result, hresult, -⟩ := Option.bind_eq_some_iff.mp hrehash
        exact ⟨result, hresult⟩
      obtain ⟨resultA, hreplayA⟩ := hreplayA
      obtain ⟨resultB, hreplayB⟩ := hreplayB
      cases hsearch : findMessageCollision (treeA.messages (tableHash f))
          (treeB.messages (tableHash f)) (tableHash f) with
      | some found =>
        obtain ⟨hmemA, hmemB, -, -, hdistinct, hequal⟩ :=
          findMessageCollision_valid hsearch
        exact Or.inl (collision_of_cached hdistinct hequal
          (hcached hreplayA _ hmemA) (hcached hreplayB _ hmemB))
      | none =>
        -- No collision: the shapes force the all-zero pair to answer zero.
        have hclean : CommitmentTree.NoCollision treeA treeB (tableHash f) := by
          rintro ⟨a, ha, b, hb, hab, hequal⟩
          exact findMessageCollision_eq_none_iff.mp hsearch a ha b hb
            ⟨CommitmentTree.messages_size_of_width _ (tableHash_size f) _ hcompA a ha,
              CommitmentTree.messages_size_of_width _ (tableHash_size f) _ hcompB b hb,
              hab, hequal⟩
        obtain ⟨treesA, hshapeA, hsizeA⟩ :=
          headerTree_shape (fork := .shapella) (Or.inl rfl) htreeA
        obtain ⟨treesB, hshapeB, hsizeB⟩ :=
          headerTree_shape (Or.inr ⟨deneb, beforeGloas⟩) htreeB
        simp only [ite_true] at hshapeA hsizeA
        have hforkNe : fork ≠ .shapella := by
          intro h; subst h; exact absurd deneb (by decide)
        simp only [hforkNe, ite_false] at hshapeB hsizeB
        have hzero : tableHash f (zeroChunk ++ zeroChunk) = zeroChunk := by
          have hA : treeA = CommitmentTree.perfectTrees 4
              (CommitmentTree.paddedTrees treesA) := by
            rw [hshapeA]; rfl
          have hB : treeB = CommitmentTree.perfectTrees 5
              (CommitmentTree.paddedTrees treesB) := by
            rw [hshapeB]; rfl
          have hpadA : CommitmentTree.paddedTrees treesA (2 ^ 4 - 1) =
              .leaf zeroChunk := by
            simp [CommitmentTree.paddedTrees, Array.getElem?_eq_none_iff]
            omega
          have hpadB0 : CommitmentTree.paddedTrees treesB (2 ^ 5 - 2) =
              .leaf zeroChunk := by
            simp [CommitmentTree.paddedTrees, Array.getElem?_eq_none_iff]
            omega
          have hpadB1 : CommitmentTree.paddedTrees treesB (2 ^ 5 - 1) =
              .leaf zeroChunk := by
            simp [CommitmentTree.paddedTrees, Array.getElem?_eq_none_iff]
            omega
          exact perfect_last_zero (tableHash_size f) 4 _ _
            (hA ▸ hB ▸ hclean) (hA ▸ hcompA) (hB ▸ hcompB)
            (by rw [← hrootA, ← hrootB, hA, hB]) hpadA hpadB0 hpadB1
        -- The all-zero pair is a message of the deeper tree, hence cached.
        have hmem : zeroChunk ++ zeroChunk ∈ treeB.messages (tableHash f) := by
          have hB : treeB = CommitmentTree.perfectTrees 5
              (CommitmentTree.paddedTrees treesB) := by
            rw [hshapeB]; rfl
          have hpadB0 : CommitmentTree.paddedTrees treesB (2 ^ 5 - 2) =
              .leaf zeroChunk := by
            simp [CommitmentTree.paddedTrees, Array.getElem?_eq_none_iff]
            omega
          have hpadB1 : CommitmentTree.paddedTrees treesB (2 ^ 5 - 1) =
              .leaf zeroChunk := by
            simp [CommitmentTree.paddedTrees, Array.getElem?_eq_none_iff]
            omega
          have hinc := perfect_lastPair_included 4
            (CommitmentTree.paddedTrees treesB) (tableHash f) hpadB0 hpadB1
          rw [hB]
          exact hinc _ (by simp [CommitmentTree.messages])
        have hcache := hcached hreplayB _ hmem
        refine Or.inr ?_
        rw [hcache]
        congr 1
        -- Equal bytes of digests are equal digests.
        have hbytes : (⟨(f (zeroChunk ++ zeroChunk)).toArray⟩ : Bytes) =
            ⟨zeroDigest.toArray⟩ := by
          simpa [tableHash, zeroDigest] using hzero
        exact Vector.toArray_inj.mp (ByteArray.mk.inj hbytes)
    · -- Two different leaves climb to one body root, so the climbs collide.
      exact Or.inl (collision_of_extractBranches hbranches
        ⟨sameLeaf, firstLong, secondLong, _, firstClimbed, secondClimbed⟩)
  · simp only [simulateQ_pure] at hclimbs
    cases hclimbs

/-- The mixed extraction makes at most twice the two header counts, plus 8. -/
private theorem mixedExtract_queryBound {preset : Preset} {fork : Fork}
    (capella : .shapella ≤ fork) (beforeGloas : fork < .glamsterdam)
    (pair : LightClientHeader preset fork × LightClientHeader preset fork) :
    IsQueryBoundP (mixedExtract capella beforeGloas pair) (fun _ => True)
      (2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8) := by
  unfold mixedExtract
  dsimp only
  have countedA := hashBound_executionPayloadHeader (preset := preset) (fork := .shapella)
  have countedB := hashBound_executionPayloadHeader (preset := preset) (fork := fork)
  generalize hshapeA : SszType.desc (ExecutionPayloadHeader preset .shapella) = shapeA
  generalize hshapeB : SszType.desc (ExecutionPayloadHeader preset fork) = shapeB
  generalize SszType.toValue
    ((pair.1.execution ⟨capella, beforeGloas⟩).toCapella capella) = valueA
  generalize SszType.toValue (pair.2.execution ⟨capella, beforeGloas⟩) = valueB
  rw [hshapeA] at countedA
  rw [hshapeB] at countedB
  refine (isQueryBoundP_bind
    (hashTreeRootAtM_queryBound _ shapeA valueA countedA) fun _ _ =>
    isQueryBoundP_bind
    (hashTreeRootAtM_queryBound _ shapeB valueB countedB) fun _ _ =>
    isQueryBoundP_bind (n := headerHashBound preset .shapella +
      headerHashBound preset fork) ?_ fun _ _ =>
    isQueryBoundP_bind (n := 2 * Nat.log2 EXECUTION_PAYLOAD_GINDEX) ?_
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by
      have hlog : Nat.log2 EXECUTION_PAYLOAD_GINDEX = 4 := by
        norm_num [EXECUTION_PAYLOAD_GINDEX]
      omega)
  · split
    · rename_i firstTree secondTree hfirstTree hsecondTree
      exact (isQueryBoundP_bind
        ((rehash_queryBound firstTree).mono
          (valueTreeAt_messages_length _ shapeA valueA countedA
            hfirstTree)) fun _ _ =>
        isQueryBoundP_bind
        ((rehash_queryBound secondTree).mono
          (valueTreeAt_messages_length _ shapeB valueB countedB
            hsecondTree)) fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
    · exact isQueryBoundP_pure _ _ _
  · split
    · exact (isQueryBoundP_bind (extractBranches_queryBound _ _) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)
    · exact isQueryBoundP_pure _ _ _

/-- The ordered bound: an adversary outputting an early header first and a
Deneb-or-later header second wins with probability at most the square. -/
private theorem prEvent_mixedWins_le {preset : Preset} {fork : Fork} {config : Config}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (capella : .shapella ≤ fork) (deneb : .dencun ≤ fork)
    (beforeGloas : fork < .glamsterdam)
    (adversary : OracleComp (unifSpec + HashOracle)
      (LightClientHeader preset fork × LightClientHeader preset fork)) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith (mixedExtract capella beforeGloas) adversary)).run ∅}[
      mixedWins (config := config) capella beforeGloas z.1] ≤
      (q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 : Nat) *
        (((q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 :
          Nat) : ℝ≥0∞) / 2 ^ 256) := by
  have bound := prEvent_experimentWith_bad_le (mixedExtract capella beforeGloas)
    (mixedWins (config := config) capella beforeGloas)
    (fun hrun hwins => bad_of_mixedExtract capella deneb beforeGloas hrun hwins)
    adversary (Q := q + 2 * (headerHashBound preset .shapella +
      headerHashBound preset fork) + 8)
    ((experimentWith_queryBound hq (mixedExtract_queryBound capella beforeGloas)).mono
      (by omega))
  rw [EthLib.Cryptography.Merkle.RandomOracle.card_bytes32, Nat.cast_pow,
    Nat.cast_ofNat] at bound
  exact bound

/-- The mixed Capella/Deneb bound, in both orders.  At mainnet the counts
23 and 39 give `(q + 132)^2 / 2^256` in each conjunct. -/
theorem result {preset : Preset} {fork : Fork} {config : Config}
    [NeZero preset.BYTES_PER_LOGS_BLOOM.toNat]
    (capella : .shapella ≤ fork) (deneb : .dencun ≤ fork)
    (beforeGloas : fork < .glamsterdam)
    (adversary : OracleComp (unifSpec + HashOracle)
      (LightClientHeader preset fork × LightClientHeader preset fork)) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    (Pr{let z ← (simulateQ HashOracle.romImpl
        (experimentWith (fun pair : LightClientHeader preset fork ×
            LightClientHeader preset fork => do
          let cut := (pair.1.execution ⟨capella, beforeGloas⟩).toCapella capella
          let whole := pair.2.execution ⟨capella, beforeGloas⟩
          let firstRoot ← (hashTreeRootM oracleHasher
            (SszType.desc (ExecutionPayloadHeader preset .shapella))
            (SszType.toValue cut)).run
          let secondRoot ← (hashTreeRootM oracleHasher
            (SszType.desc (ExecutionPayloadHeader preset fork))
            (SszType.toValue whole)).run
          match valueTree (SszType.desc (ExecutionPayloadHeader preset .shapella))
              (SszType.toValue cut),
              valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
              (SszType.toValue whole) with
          | .ok firstTree, .ok secondTree => do
            let _ ← rehash firstTree
            let _ ← rehash secondTree
          | _, _ => pure ()
          let climbs ← (match firstRoot >>= toChunk, secondRoot >>= toChunk with
            | .ok firstLeaf, .ok secondLeaf => do
              let climbs ← extractBranches queryHash
                (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
                { index :=
                    EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX
                  firstLeaf
                  firstBranch := (pair.1.executionBranch capella).toList
                  secondLeaf
                  secondBranch := (pair.2.executionBranch capella).toList }
              pure (some climbs)
            | _, _ => pure none)
          return (pair, Outcome.mk (SszType.toValue cut) (SszType.toValue whole)
            firstRoot secondRoot, climbs))
        adversary)).run ∅}[
        (config.CAPELLA_FORK_EPOCH ≤
            computeEpochAtSlot preset z.1.1.1.beacon.slot ∧
          computeEpochAtSlot preset z.1.1.1.beacon.slot <
            config.DENEB_FORK_EPOCH ∧
          config.DENEB_FORK_EPOCH ≤
            computeEpochAtSlot preset z.1.1.2.beacon.slot ∧
          z.1.1.1.beacon.bodyRoot = z.1.1.2.beacon.bodyRoot ∧
          z.1.1.1.execution ⟨capella, beforeGloas⟩ ≠
            z.1.1.2.execution ⟨capella, beforeGloas⟩ ∧
          (z.1.1.1.executionBranch capella).toList.length =
            Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
          (z.1.1.2.executionBranch capella).toList.length =
            Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
          ∃ climbs, z.1.2.2 = some climbs ∧
            climbs.firstRoot = .ok z.1.1.1.beacon.bodyRoot ∧
            climbs.secondRoot = .ok z.1.1.1.beacon.bodyRoot)] ≤
      (q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 :
        Nat) *
        (((q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 :
          Nat) : ℝ≥0∞) / 2 ^ 256)) ∧
    (Pr{let z ← (simulateQ HashOracle.romImpl
        (experimentWith (fun pair : LightClientHeader preset fork ×
            LightClientHeader preset fork => do
          let cut := (pair.1.execution ⟨capella, beforeGloas⟩).toCapella capella
          let whole := pair.2.execution ⟨capella, beforeGloas⟩
          let firstRoot ← (hashTreeRootM oracleHasher
            (SszType.desc (ExecutionPayloadHeader preset .shapella))
            (SszType.toValue cut)).run
          let secondRoot ← (hashTreeRootM oracleHasher
            (SszType.desc (ExecutionPayloadHeader preset fork))
            (SszType.toValue whole)).run
          match valueTree (SszType.desc (ExecutionPayloadHeader preset .shapella))
              (SszType.toValue cut),
              valueTree (SszType.desc (ExecutionPayloadHeader preset fork))
              (SszType.toValue whole) with
          | .ok firstTree, .ok secondTree => do
            let _ ← rehash firstTree
            let _ ← rehash secondTree
          | _, _ => pure ()
          let climbs ← (match firstRoot >>= toChunk, secondRoot >>= toChunk with
            | .ok firstLeaf, .ok secondLeaf => do
              let climbs ← extractBranches queryHash
                (Nat.log2 EXECUTION_PAYLOAD_GINDEX)
                { index :=
                    EXECUTION_PAYLOAD_GINDEX % 2 ^ Nat.log2 EXECUTION_PAYLOAD_GINDEX
                  firstLeaf
                  firstBranch := (pair.1.executionBranch capella).toList
                  secondLeaf
                  secondBranch := (pair.2.executionBranch capella).toList }
              pure (some climbs)
            | _, _ => pure none)
          return (pair, Outcome.mk (SszType.toValue cut) (SszType.toValue whole)
            firstRoot secondRoot, climbs))
        (Prod.swap <$> adversary)).run ∅}[
        (config.CAPELLA_FORK_EPOCH ≤
            computeEpochAtSlot preset z.1.1.1.beacon.slot ∧
          computeEpochAtSlot preset z.1.1.1.beacon.slot <
            config.DENEB_FORK_EPOCH ∧
          config.DENEB_FORK_EPOCH ≤
            computeEpochAtSlot preset z.1.1.2.beacon.slot ∧
          z.1.1.1.beacon.bodyRoot = z.1.1.2.beacon.bodyRoot ∧
          z.1.1.1.execution ⟨capella, beforeGloas⟩ ≠
            z.1.1.2.execution ⟨capella, beforeGloas⟩ ∧
          (z.1.1.1.executionBranch capella).toList.length =
            Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
          (z.1.1.2.executionBranch capella).toList.length =
            Nat.log2 EXECUTION_PAYLOAD_GINDEX ∧
          ∃ climbs, z.1.2.2 = some climbs ∧
            climbs.firstRoot = .ok z.1.1.1.beacon.bodyRoot ∧
            climbs.secondRoot = .ok z.1.1.1.beacon.bodyRoot)] ≤
      (q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 :
        Nat) *
        (((q + 2 * (headerHashBound preset .shapella + headerHashBound preset fork) + 8 :
          Nat) : ℝ≥0∞) / 2 ^ 256)) := by
  constructor
  · exact prEvent_mixedWins_le capella deneb beforeGloas adversary hq
  · have hswap : IsQueryBoundP (Prod.swap <$> adversary)
        (fun t => t.isRight = true) q := by
      rw [map_eq_bind_pure_comp]
      exact (isQueryBoundP_bind hq fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
    have bound := prEvent_mixedWins_le capella deneb beforeGloas (Prod.swap <$> adversary)
      hswap
    exact bound

end MixedHeaderRo
