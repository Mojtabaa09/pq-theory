module

public import EthLib.Serialization.Proofs.Ssz.MultiproofRandomOracle

/-!
# Proofs: two multiproof requests sharing an index, in the random oracle model

Two requests that share a generalized index but claim different values there
cannot both rebuild one root, except with birthday probability in the number
of oracle calls.  This closes the gap SOUNDNESS.md leaves at the multiproof
overlap binding: that theorem is deterministic and SHA-256-specific, with no
probability bound for two requests that share an index.

The adversary outputs two requests; each is rebuilt as the multiproof check
rebuilds it, and the adversary wins when the requests disagree at a shared
index, each claim holds one leaf per index, and both first multiproofs
rebuild one root.  The bound is `(q + 4 * (size - 1))^2 / 2^256`: each
request is rebuilt by the pinned extraction, which also rebuilds its second
multiproof, so the query term is looser than the same-request bound and no
tightness is claimed.
-/

@[expose] public section

namespace EthLib.Serialization.Ssz.RandomOracle

open EthLib.Base
open OracleComp OracleSpec ENNReal
open EthLib.Cryptography.Merkle.RandomOracle (Collision experimentWith experimentWith_queryBound
  prEvent_experimentWith_le)

/-- The facts a claim gives at a shared index, in a tree at least as deep as its own.

No count of proof nodes is needed: extra helper nodes are dropped by the
zip, and missing ones only shorten the node list. -/
private theorem claim_facts {indices helpers : List Nat} {leaves proof : List Bytes}
    {height index : Nat} {value : Bytes}
    (built : getHelperIndices indices = .ok helpers)
    (leafCount : leaves.length = indices.length)
    (tall : gindexHeight indices ≤ height)
    (member : (index, value) ∈ indices.zip leaves) :
    (multiproofNodes height indices helpers leaves proof).lookup
        (gindexPosition height index) = some value ∧
      (∀ e ∈ multiproofNodes height indices helpers leaves proof,
        e.1.IsAncestor (gindexPosition height index) → e.1 = gindexPosition height index) ∧
      InTree height (gindexPosition height index) := by
  have bounds := getHelperIndices_valid built
  have deep : ∀ g ∈ indices ++ helpers, 1 ≤ g ∧ Nat.log2 g ≤ height :=
    fun g hg => ⟨(bounds g hg).1, Nat.le_trans (bounds g hg).2 tall⟩
  have claimedIndex := List.mem_append_left helpers (List.of_mem_zip member).1
  have claimed := deep index claimedIndex
  have injective : ∀ a b, 1 ≤ a → Nat.log2 a ≤ height → 1 ≤ b → Nat.log2 b ≤ height →
      gindexPosition height a = gindexPosition height b → a = b := by
    intro a b na da nb db same
    have := congrArg (positionGindex height) same
    rwa [positionGindex_gindexPosition na da, positionGindex_gindexPosition nb db] at this
  refine ⟨?_, ?_, gindexPosition_inTree claimed.1 claimed.2⟩
  · apply Cryptography.Merkle.lookup_of_mem_nodup
    · -- The given positions are distinct, since the indices and helpers are.
      rw [multiproofNodes, List.zip_map_left, List.map_map]
      refine List.pairwise_map.mpr ?_
      refine (pairwise_zip_of_pairwise
        ((getHelperIndices_all_nodup built).imp_of_mem fun ha hb distinct same =>
          distinct (injective _ _ (deep _ ha).1 (deep _ ha).2 (deep _ hb).1 (deep _ hb).2 same))
        (leaves ++ proof)).imp fun {a b} same => same
    · rw [multiproofNodes, List.zip_map_left]
      refine List.mem_map.mpr ⟨(index, value), ?_, rfl⟩
      rw [List.zip_append (by simp [leafCount])]
      exact List.mem_append_left _ member
  · intro e he above
    rw [multiproofNodes, List.zip_map_left] at he
    obtain ⟨⟨g, v⟩, pair, rfl⟩ := List.mem_map.mp he
    have gMember := (List.of_mem_zip pair).1
    obtain ⟨steps, hsteps⟩ := above
    simp only [Prod.map_fst] at hsteps ⊢
    have levels := congrArg Cryptography.Merkle.Position.level hsteps
    simp only [gindexPosition, Cryptography.Merkle.Position.ancestor_level] at levels
    have short : steps ≤ Nat.log2 index := by
      have := (deep g gMember).2
      omega
    rw [gindexPosition_ancestor claimed.1 claimed.2 short] at hsteps
    have positive : 1 ≤ index >>> steps := by
      have := Nat.shiftRight_le (index >>> steps) (Nat.log2 index - steps)
      rwa [← Nat.shiftRight_add, Nat.add_sub_cancel' short, shiftRight_depth claimed.1] at this
    have shallow : Nat.log2 (index >>> steps) ≤ height :=
      Nat.le_trans (gindexDepthOf_mono positive (Nat.shiftRight_le index steps)) claimed.2
    have same := injective _ _ (deep g gMember).1 (deep g gMember).2 positive shallow hsteps
    rw [getHelperIndices_antichain built index claimedIndex g gMember steps same.symm]

/-- One side of a replayed winning extraction, read at a common height.

The first multiproof rebuilds `root` under the table at `height`, every
message it hashes is cached, and the claim at `index` is read back. -/
private theorem side_facts {size : Nat} {cache : HashOracle.QueryCache}
    {f : QueryImpl HashOracle Id} (hf : cache.AgreesWithFn f)
    {claim : MultiproofClaim} {outcome : MultiproofOutcome} {root : Bytes}
    {height index : Nat} {value : Vector UInt8 32}
    (hrun : simulateQ cache.toPartialImpl (extractMultiproofs queryHash size claim) =
      some outcome)
    (hroot : outcome.firstRoot = some root)
    (tall : gindexHeight claim.indices ≤ height)
    (leafCount : claim.firstLeaves.length = claim.indices.length)
    (member : (index, value) ∈ claim.indices.zip claim.firstLeaves) :
    ∃ helpers,
      getHelperIndices claim.indices = .ok helpers ∧
      (Cryptography.Merkle.rebuild.go (fun _ => combineM (m := Id) (tableHash f))
        (multiproofNodes height claim.indices helpers
          (claim.firstLeaves.map fun node => ⟨node.toArray⟩)
          (claim.firstProof.map fun node => ⟨node.toArray⟩)) height 0).run = some root ∧
      (∀ x ∈ (((Cryptography.Merkle.rebuild.go (Cryptography.Merkle.recordingHash
          (fun _ => combineM (m := Id) (tableHash f)) fun _ a b => a ++ b)
          (multiproofNodes height claim.indices helpers
            (claim.firstLeaves.map fun node => ⟨node.toArray⟩)
            (claim.firstProof.map fun node => ⟨node.toArray⟩)) height 0).run []).run).2,
        cache x = some (f x)) ∧
      (multiproofNodes height claim.indices helpers
          (claim.firstLeaves.map fun node => ⟨node.toArray⟩)
          (claim.firstProof.map fun node => ⟨node.toArray⟩)).lookup
          (gindexPosition height index) = some ⟨value.toArray⟩ ∧
      (∀ e ∈ multiproofNodes height claim.indices helpers
          (claim.firstLeaves.map fun node => ⟨node.toArray⟩)
          (claim.firstProof.map fun node => ⟨node.toArray⟩),
        e.1.IsAncestor (gindexPosition height index) → e.1 = gindexPosition height index) ∧
      InTree height (gindexPosition height index) ∧
      (∀ e ∈ multiproofNodes height claim.indices helpers
          (claim.firstLeaves.map fun node => ⟨node.toArray⟩)
          (claim.firstProof.map fun node => ⟨node.toArray⟩), e.2.size = 32) := by
  unfold extractMultiproofs at hrun
  split at hrun
  · rename_i ownHeight opened claimed
    -- The request passed the checks, so its height and positions are the pinned ones.
    have accepted : rejectRelated claim.indices = .ok () := by
      cases checked : rejectRelated claim.indices with
      | error fault => simp [claimPositions, checked, Bind.bind, Except.bind] at claimed
      | ok checked => rfl
    rw [claimPositions_ok accepted, Except.ok.injEq, Prod.mk.injEq] at claimed
    obtain ⟨rfl, rfl⟩ := claimed
    obtain ⟨helpers, built⟩ : ∃ helpers, getHelperIndices claim.indices = .ok helpers :=
      ⟨_, getHelperIndices_of_rejectRelated accepted⟩
    split at hrun
    swap
    · simp only [simulateQ_pure] at hrun
      cases hrun
      simp at hroot
    simp only [simulateQ_bind, simulateQ_pure] at hrun
    obtain ⟨firstRoot, hrun₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    obtain ⟨secondRoot, -, hrun⟩ := Option.bind_eq_some_iff.mp hrun
    cases hrun
    dsimp only at hroot
    subst hroot
    -- The replayed first rebuild is the table rebuild, caching what it hashes.
    obtain ⟨rebuilt, cached⟩ := rebuild_go_of_replay_queryHash hf hrun₁
    -- Read it through the multiproof nodes at the request's own height.
    rw [← multiproofNodes_eq built (by simpa using leafCount)] at rebuilt cached
    -- Lift both to the common height; the table and recording hashes ignore positions.
    have valid := getHelperIndices_valid built
    have lift := multiproofNodes_lift (height := gindexHeight claim.indices)
      (indices := claim.indices) (helpers := helpers)
      (leaves := claim.firstLeaves.map fun node => ⟨node.toArray⟩)
      (proof := claim.firstProof.map fun node => ⟨node.toArray⟩)
      (fun g member => (valid g member).2) (height - gindexHeight claim.indices)
    rw [Nat.add_sub_cancel' tall] at lift
    refine ⟨helpers, built, ?_, ?_, ?_⟩
    · rw [lift]
      have := Cryptography.Merkle.rebuild_go_lift
        (fun _ => combineM (m := Id) (tableHash f)) (height - gindexHeight claim.indices)
        (fun _ => rfl) (multiproofNodes (gindexHeight claim.indices) claim.indices helpers
          (claim.firstLeaves.map fun node => ⟨node.toArray⟩)
          (claim.firstProof.map fun node => ⟨node.toArray⟩)) (gindexHeight claim.indices) 0
      rw [Nat.add_sub_cancel' tall] at this
      exact this.trans rebuilt.symm
    · intro x hx
      rw [lift] at hx
      have := Cryptography.Merkle.rebuild_go_lift_monad
        (Cryptography.Merkle.recordingHash (fun _ => combineM (m := Id) (tableHash f))
          fun _ a b => a ++ b) (height - gindexHeight claim.indices) (fun _ => rfl)
        (gindexHeight claim.indices) 0 (multiproofNodes (gindexHeight claim.indices) claim.indices helpers
          (claim.firstLeaves.map fun node => ⟨node.toArray⟩)
          (claim.firstProof.map fun node => ⟨node.toArray⟩))
      rw [Nat.add_sub_cancel' tall] at this
      rw [this] at hx
      exact cached x hx
    · have member' : (index, (⟨value.toArray⟩ : Bytes)) ∈ claim.indices.zip
          (claim.firstLeaves.map fun node => ⟨node.toArray⟩) := by
        rw [List.zip_map_right]
        exact List.mem_map.mpr ⟨(index, value), member, rfl⟩
      obtain ⟨foundAt, below, inside⟩ := claim_facts built (by simpa using leafCount) tall member'
      refine ⟨foundAt, below, inside, fun e he => ?_⟩
      have given := (List.of_mem_zip (by simpa [multiproofNodes] using he)).2
      rcases List.mem_append.mp given with leaf | node <;>
        obtain ⟨vector, -, equal⟩ := List.mem_map.mp (by assumption)
      · rw [← equal]; exact vector.size_toArray
      · rw [← equal]; exact vector.size_toArray
  · simp only [simulateQ_pure] at hrun
    cases hrun
    simp at hroot

/-- A replayed extraction of two disagreeing requests exposes a collision of the cache. -/
private theorem collision_of_overlap {size : Nat} {cache : HashOracle.QueryCache}
    {pair : MultiproofClaim × MultiproofClaim}
    {outcome : (MultiproofClaim × MultiproofClaim) × Option Bytes × Option Bytes}
    (hrun : simulateQ cache.toPartialImpl
      (do
        let left ← extractMultiproofs queryHash size pair.1
        let right ← extractMultiproofs queryHash size pair.2
        return (pair, left.firstRoot, right.firstRoot)) = some outcome)
    (hwins : ∃ index first second,
      first ≠ second ∧
      (index, first) ∈ outcome.1.1.indices.zip outcome.1.1.firstLeaves ∧
      (index, second) ∈ outcome.1.2.indices.zip outcome.1.2.firstLeaves ∧
      outcome.1.1.firstLeaves.length = outcome.1.1.indices.length ∧
      outcome.1.2.firstLeaves.length = outcome.1.2.indices.length ∧
      ∃ root, outcome.2.1 = some root ∧ outcome.2.2 = some root) :
    Collision cache := by
  obtain ⟨f, hf⟩ := cache.exists_agreesWithFn
  obtain ⟨index, first, second, differ, member₁, member₂, count₁, count₂, root, hroot₁, hroot₂⟩ :=
    hwins
  simp only [simulateQ_bind, simulateQ_pure] at hrun
  obtain ⟨left, hrun₁, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  obtain ⟨right, hrun₂, hrun⟩ := Option.bind_eq_some_iff.mp hrun
  cases hrun
  dsimp only at member₁ member₂ count₁ count₂ hroot₁ hroot₂
  -- Compare both rebuilds in the tree as deep as the deeper request.
  set height := max (gindexHeight pair.1.indices) (gindexHeight pair.2.indices) with heightDef
  obtain ⟨helpers₁, -, rebuilt₁, cached₁, at₁, below₁, inside, widths₁⟩ :=
    side_facts hf hrun₁ hroot₁ (Nat.le_max_left _ _) count₁ member₁
  obtain ⟨helpers₂, -, rebuilt₂, cached₂, at₂, below₂, -, widths₂⟩ :=
    side_facts hf hrun₂ hroot₂ (Nat.le_max_right _ _) count₂ member₂
  rcases Cryptography.Merkle.rebuild_go_binding
      (fun _ => combineM (m := Id) (tableHash f)) at₁ at₂ below₁ below₂ height 0 root
      (by simpa [heightDef] using inside) rebuilt₁ rebuilt₂ with same | found
  · exact absurd (Vector.toArray_inj.mp (ByteArray.mk.inj same)) differ
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨⟨different, joined⟩, -⟩ :=
      Cryptography.Merkle.findMultiproofCollision_valid _ hc
    obtain ⟨x1, x2, y1, y2⟩ := Cryptography.Merkle.findMultiproofCollision_children _
      (fun node => node.size = 32) (fun _ x y => tableHash_size f (x ++ y)) widths₁ widths₂ hc
    have distinct : c.x.1 ++ c.x.2 ≠ c.y.1 ++ c.y.2 := fun equal => different (by
      have joinedData := congrArg ByteArray.data equal
      rw [ByteArray.data_append, ByteArray.data_append] at joinedData
      obtain ⟨h1, h2⟩ := Array.append_inj joinedData (by simp_all)
      exact Prod.ext (ByteArray.ext h1) (ByteArray.ext h2))
    have recorded₁ := Cryptography.Merkle.findMultiproofCollision_recorded _
      (fun _ a b => a ++ b) height 0 _ [] hc
    have recorded₂ := Cryptography.Merkle.findMultiproofCollision_recorded _
      (fun _ a b => a ++ b) height 0 _ [] (c := ⟨c.position, c.y, c.x⟩)
      (by rw [Cryptography.Merkle.findMultiproofCollision_swap, hc]; rfl)
    exact collision_of_cached distinct joined (cached₁ _ recorded₁) (cached₂ _ recorded₂)

/-- Two requests that share an index disagree there and rebuild one root, with
probability at most `(q + 4 * (size - 1))^2 / 2^256`. -/
theorem prEvent_multiproofOverlapWins_le_of_adversary (size : Nat)
    (adversary : OracleComp (unifSpec + HashOracle)
      (MultiproofClaim × MultiproofClaim)) {q : Nat}
    (hq : IsQueryBoundP adversary (fun t => t.isRight = true) q) :
    Pr{let z ← (simulateQ HashOracle.romImpl
      (experimentWith
        (fun pair => do
          let left ← extractMultiproofs queryHash size pair.1
          let right ← extractMultiproofs queryHash size pair.2
          return (pair, left.firstRoot, right.firstRoot))
        adversary)).run ∅}[
      ∃ index first second,
        first ≠ second ∧
        (index, first) ∈ z.1.1.1.indices.zip z.1.1.1.firstLeaves ∧
        (index, second) ∈ z.1.1.2.indices.zip z.1.1.2.firstLeaves ∧
        z.1.1.1.firstLeaves.length = z.1.1.1.indices.length ∧
        z.1.1.2.firstLeaves.length = z.1.1.2.indices.length ∧
        ∃ root, z.1.2.1 = some root ∧ z.1.2.2 = some root] ≤
      (q + 4 * (size - 1) : Nat) *
        (((q + 4 * (size - 1) : Nat) : ℝ≥0∞) / 2 ^ 256) := by
  have extractionBound : ∀ pair : MultiproofClaim × MultiproofClaim,
      IsQueryBoundP
        (do
          let left ← extractMultiproofs queryHash size pair.1
          let right ← extractMultiproofs queryHash size pair.2
          return (pair, left.firstRoot, right.firstRoot))
        (fun _ => True) (4 * (size - 1)) := by
    intro pair
    exact (isQueryBoundP_bind (extractMultiproofs_queryBound size pair.1) fun _ _ =>
      isQueryBoundP_bind (extractMultiproofs_queryBound size pair.2) fun _ _ =>
        isQueryBoundP_pure _ _ 0).mono (by omega)
  have bound := prEvent_experimentWith_le _ _ (fun hrun hwins => collision_of_overlap hrun hwins)
    adversary (experimentWith_queryBound hq extractionBound)
  rw [Cryptography.Merkle.RandomOracle.card_bytes32, Nat.cast_pow, Nat.cast_ofNat] at bound
  exact bound

end EthLib.Serialization.Ssz.RandomOracle
