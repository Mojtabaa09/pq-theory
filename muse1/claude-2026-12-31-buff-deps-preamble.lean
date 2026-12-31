import Statement.SufCma
import Statement.Keccak
import VCVio.OracleComp.SimSemantics.StateT.UntilBad
import VCVio.OracleComp.EvalDist.Sum

namespace B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-! # BUFF non-resignability (frozen statement)

The BUFF transform (Cremers et al., S&P 2021; credited #569 here) signs `M` under `pk` by hashing
`d = Keccak-256(pkBytes pk ++ M)`, signing `toMsg d` with the base signer and appending `d`; it
verifies by recomputing `d` under the claimed key. Non-resignability: an adversary that sees an
honest key and a signature on an unknown, unpredictable message cannot produce a signature on the
same message under a different key of its choice. -/

open OracleComp OracleSpec
open scoped ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

namespace Nr

/-- `p` as a `Bool`, by classical decidability. -/
noncomputable def cdec (p : Prop) : Bool := @decide p (Classical.propDecidable p)

/-- **The non-resignability game for BUFF.** Honest keys `(pk, sk)`; a hidden message `M ← D`;
the BUFF signature `(σ, d)` with `d = Keccak-256(pkBytes pk ++ M)` and `σ` the base signature of
request `mkReq a (toMsg d)`. The adversary gets `pk` and `(σ, d)` only (not `M`), and outputs a key
`pk'` and a signature `(σ', d')`. It wins when `pk' ≠ pk` and BUFF verification of `M` under `pk'`
accepts: `d' = Keccak-256(pkBytes pk' ++ M)` and the base verifier accepts `σ'` on `toMsg d'`. -/
noncomputable def nrGame {Seed PublicKey SecretKey Req Msg Sig Forgery Aux : Type}
    (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux) (D : ProbComp (List UInt8))
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256))) :
    OracleComp RandomPermutationOracles Bool := do
  let seed ← liftM base.sampleSeed
  let (pk, sk) ← base.generateKeys seed
  let M ← liftM D
  let d ← keccak256With queryPermutation (pkBytes pk ++ M)
  let s ← base.sign sk (mkReq a (toMsg d))
  match s with
  | none => return false
  | some σ =>
    let (pk', σ') ← A pk (σ, d)
    let d' ← keccak256With queryPermutation (pkBytes pk' ++ M)
    let v ← base.verify pk' (mkF (toMsg d') σ'.1)
    return cdec (pk' ≠ pk ∧ d' = σ'.2) && v

end Nr

/-! # BUFF non-resignability: the reduction

The reduction and its definitions.

Plan. With at most 135 key-and-message bytes, Keccak-256 is one call of `π` on `blk data`
(N2). The game then has the shape of `hideGame`: a part `pre` that does not see the secret `m`,
one call `π (x a m)` whose digest goes to `post`, and a final call `π (x' c m)` whose digest must
hit the target `tgt c` (N1, dropping the base verifier's accept bit). `hide` (N3) bounds any such
game: the view before the last call depends on `m` only through a fresh answer, so a call of the
table on a state that encodes `m` costs `2^-k` per call, and a fresh last answer hits a fixed
digest with probability at most `2 · 2^-256`. -/

open OracleComp OracleSpec
open scoped ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

namespace Nr

/-- The digest of a state: its first four lanes. -/
def dig (s : KeccakState) : Digest256 :=
  #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]

/-- The single input of `π` when Keccak-256 hashes at most 135 bytes: the padded block absorbed
into the zero state. -/
def blk (data : List UInt8) : KeccakState :=
  Vector.ofFn fun i => if i.val < 17 then
    Keccak.lane (Vector.replicate 25 0) i ^^^ littleEndianLane (padBlock data) i
  else Keccak.lane (Vector.replicate 25 0) i



/-- The generic hiding game: `pre`, a secret `m ← D`, one call on `x a m` whose digest goes to
`post`, and a last call on `x' c m` whose digest must equal `tgt c` (with `ok a c`). -/
noncomputable def hideGame {α γ σ : Type} (pre : OracleComp RandomPermutationOracles α)
    (D : ProbComp σ) (x : α → σ → KeccakState)
    (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (x' : γ → σ → KeccakState) (ok : α → γ → Prop) (tgt : γ → Digest256) :
    OracleComp RandomPermutationOracles Bool := do
  let a ← pre
  let m ← liftM D
  let y ← queryPermutation (x a m)
  let c ← post a (dig y)
  let z ← queryPermutation (x' c m)
  return cdec (ok a c ∧ dig z = tgt c)


variable {Seed PublicKey SecretKey Req Msg Sig Forgery Aux : Type}

/-- `pre` of the instance: honest key generation. -/
noncomputable def preN (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery) :
    OracleComp RandomPermutationOracles (PublicKey × SecretKey) := do
  let seed ← liftM base.sampleSeed
  base.generateKeys seed

/-- `post` of the instance: the base signature of `toMsg d`, then the adversary. -/
noncomputable def postN (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg) (a : Aux)
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (key : PublicKey × SecretKey) (d : Digest256) :
    OracleComp RandomPermutationOracles (Option (PublicKey × (Sig × Digest256))) := do
  let s ← base.sign key.2 (mkReq a (toMsg d))
  match s with
  | none => return none
  | some σ => some <$> A key.1 (σ, d)

/-- The final state of the instance: the adversary's key and the hidden message. -/
def xN' (pkBytes : PublicKey → List UInt8) :
    Option (PublicKey × (Sig × Digest256)) → List UInt8 → KeccakState
  | some c, M => blk (pkBytes c.1 ++ M)
  | none, M => blk M

/-- The win of the instance: another key and the appended digest. -/
def okN : PublicKey × SecretKey → Option (PublicKey × (Sig × Digest256)) → Prop
  | key, some c => c.1 ≠ key.1
  | _, none => False

/-- The target digest of the instance. -/
def tgtN : Option (PublicKey × (Sig × Digest256)) → Digest256
  | some c => c.2.2
  | none => #v[0, 0, 0, 0]


end Nr

/-! # Pieces N2a and N2b: one-block Keccak-256, and the injectivity of its block -/

open OracleComp OracleSpec
open scoped ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

namespace Nr

/-! ## N2a -/

/-- **Piece N2a.** Keccak-256 of at most 135 bytes is one call of `π`, on `blk data`. -/
theorem keccak_one' {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    (data : List UInt8) (h : data.length ≤ 135) :
    keccak256With π data = dig <$> π (blk data) := by
  have h0 : data.length / rate = 0 := Nat.div_eq_of_lt (show data.length < 136 by omega)
  show (absorbWith π (data.length / rate) (Vector.replicate 25 0) data >>= fun s =>
    pure #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]) = _
  rw [h0, map_eq_pure_bind]
  rfl

/-! ## Lanes and bytes -/

def nrL8 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) : UInt64 :=
  (0 : UInt64) ||| a0.toUInt64 <<< (0 : UInt64) ||| a1.toUInt64 <<< (8 : UInt64) |||
    a2.toUInt64 <<< (16 : UInt64) ||| a3.toUInt64 <<< (24 : UInt64) |||
    a4.toUInt64 <<< (32 : UInt64) ||| a5.toUInt64 <<< (40 : UInt64) |||
    a6.toUInt64 <<< (48 : UInt64) ||| a7.toUInt64 <<< (56 : UInt64)

theorem nrL8_bit (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) (k t : ℕ) (hk : k < 8) (ht : t < 8) :
    (nrL8 a0 a1 a2 a3 a4 a5 a6 a7).toBitVec.getLsbD (8 * k + t) =
      ([a0, a1, a2, a3, a4, a5, a6, a7].getD k 0).toBitVec.getLsbD t := by
  interval_cases k <;> interval_cases t <;>
    simp [nrL8, BitVec.getLsbD_of_ge]

theorem nr_lane_unfold (bytes : List UInt8) (i : ℕ) : littleEndianLane bytes i =
    nrL8 (bytes.getD (8 * i + 0) 0) (bytes.getD (8 * i + 1) 0) (bytes.getD (8 * i + 2) 0)
      (bytes.getD (8 * i + 3) 0) (bytes.getD (8 * i + 4) 0) (bytes.getD (8 * i + 5) 0)
      (bytes.getD (8 * i + 6) 0) (bytes.getD (8 * i + 7) 0) := by
  rfl

theorem nr_getD8 (bytes : List UInt8) (i k : ℕ) (hk : k < 8) :
    [bytes.getD (8 * i + 0) 0, bytes.getD (8 * i + 1) 0, bytes.getD (8 * i + 2) 0,
      bytes.getD (8 * i + 3) 0, bytes.getD (8 * i + 4) 0, bytes.getD (8 * i + 5) 0,
      bytes.getD (8 * i + 6) 0, bytes.getD (8 * i + 7) 0].getD k 0 = bytes.getD (8 * i + k) 0 := by
  interval_cases k <;> rfl

theorem nr_byte_of_lane {b b' : List UInt8} {i : ℕ}
    (h : littleEndianLane b i = littleEndianLane b' i) (k : ℕ) (hk : k < 8) :
    b.getD (8 * i + k) 0 = b'.getD (8 * i + k) 0 := by
  rw [nr_lane_unfold, nr_lane_unfold] at h
  apply UInt8.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have h2 := congrArg (fun w : UInt64 => w.toBitVec.getLsbD (8 * k + t)) h
  rw [nrL8_bit _ _ _ _ _ _ _ _ k t hk ht, nrL8_bit _ _ _ _ _ _ _ _ k t hk ht, nr_getD8 _ _ _ hk,
    nr_getD8 _ _ _ hk] at h2
  exact h2

theorem nr_eq_of_lanes {b b' : List UInt8} (hb : b.length = 136) (hb' : b'.length = 136)
    (h : ∀ i < 17, littleEndianLane b i = littleEndianLane b' i) : b = b' := by
  apply List.ext_getElem (hb.trans hb'.symm)
  intro j hj hj'
  have := nr_byte_of_lane (h (j / 8) (by omega)) (j % 8) (Nat.mod_lt _ (by omega))
  rw [show 8 * (j / 8) + j % 8 = j by omega] at this
  simpa [List.getD_eq_getElem?_getD, hj, hj'] using this

/-! ## The padding -/

theorem nr_pad_eq (r : List UInt8) : padBlock r =
    ((r ++ List.replicate (136 - r.length) 0).modify r.length (· ^^^ padFirst)).modify 135
      (· ^^^ padLast) := rfl

theorem nr_pad_length (r : List UInt8) (hr : r.length ≤ 136) : (padBlock r).length = 136 := by
  rw [nr_pad_eq, List.length_modify, List.length_modify, List.length_append, List.length_replicate]
  omega

theorem nr_pad_getD (r : List UInt8) (hr : r.length < 136) (j : ℕ) (hj : j < 136) :
    (padBlock r).getD j 0 = ((if j < r.length then r.getD j 0 else 0) ^^^
      (if j = r.length then padFirst else 0)) ^^^ (if j = 135 then padLast else 0) := by
  have hl : (r ++ List.replicate (136 - r.length) 0).length = 136 := by
    rw [List.length_append, List.length_replicate]; omega
  have hj2 : j < (padBlock r).length := by rw [nr_pad_length r (by omega)]; exact hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]
  simp only [nr_pad_eq, List.getElem_modify]
  rw [List.getElem_append]
  by_cases h1 : j < r.length
  · simp [h1, List.getD_eq_getElem?_getD]
    split_ifs <;> first | omega | simp
  · simp [h1]
    split_ifs <;> first | omega | simp

theorem nr_pad_inj {r r' : List UInt8} (hr : r.length < 136) (hr' : r'.length < 136)
    (h : padBlock r = padBlock r') : r = r' := by
  have key : ∀ j < 136, (padBlock r).getD j 0 = (padBlock r').getD j 0 := fun j _ => by rw [h]
  have hlen : r.length = r'.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := key r'.length hr'
      rw [nr_pad_getD r hr _ hr', nr_pad_getD r' hr' _ hr'] at this
      simp only [lt_irrefl, ite_false, show ¬ r'.length < r.length by omega,
        show r'.length ≠ r.length by omega, ite_true] at this
      split_ifs at this <;> revert this <;> decide
    · have := key r.length hr
      rw [nr_pad_getD r hr _ hr, nr_pad_getD r' hr' _ hr] at this
      simp only [lt_irrefl, ite_false, show ¬ r.length < r'.length by omega,
        show r.length ≠ r'.length by omega, ite_true] at this
      split_ifs at this <;> revert this <;> decide
  apply List.ext_getElem hlen
  intro j hj hj'
  have := key j (by omega)
  rw [nr_pad_getD r hr _ (by omega), nr_pad_getD r' hr' _ (by omega)] at this
  simp only [hj, ite_true, show j ≠ r.length by omega, ite_false, ← hlen] at this
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hj', Option.getD_some] at this
  simpa using this

/-! ## N2b -/

theorem nr_blk_lane (data : List UInt8) (i : ℕ) (hi : i < 17) :
    Keccak.lane (blk data) i = littleEndianLane (padBlock data) i := by
  have h25 : i < 25 := by omega
  show (blk data).toArray.getD i 0 = _
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem h25,
    Option.getD_some]
  show (Vector.ofFn fun j : Fin 25 => if j.val < 17 then
    Keccak.lane (Vector.replicate 25 0) j ^^^ littleEndianLane (padBlock data) j
    else Keccak.lane (Vector.replicate 25 0) j)[i] = _
  rw [Vector.getElem_ofFn, ite_eq_left hi]
  show (Vector.replicate 25 (0 : UInt64)).toArray.getD i 0 ^^^ _ = _
  rw [Array.getD_eq_getD_getElem?, Vector.getElem?_toArray, Vector.getElem?_eq_getElem h25,
    Option.getD_some, Vector.getElem_replicate, UInt64.zero_xor]

/-- **Piece N2b.** `blk` is injective on byte strings of at most 135 bytes. -/
theorem blk_inj' {a b : List UInt8} (ha : a.length ≤ 135) (hb : b.length ≤ 135)
    (h : blk a = blk b) : a = b := by
  refine nr_pad_inj (by omega) (by omega) (nr_eq_of_lanes (nr_pad_length a (by omega))
    (nr_pad_length b (by omega)) fun i hi => ?_)
  rw [← nr_blk_lane a i hi, ← nr_blk_lane b i hi, h]

end Nr

/-! # Piece N3: the hiding lemma (`hide'`)

The challenger's call `π (x a m)` is fresh unless `pre` already called `x a m`. Run `post` on the
table without the challenger's edge: from a table where neither `x a m` is in the domain nor the
answer `y` in the range, each step of the real table restricted to such tables is dominated by the
step of the table without the edge (VCVio's `DominatedUntilBad`). The table without the edge does
not depend on `m`, so a call on `x a m` or `x' c m` costs `2^-k` per entry; it depends on `y` only
through `dig y`, so an entry `y` costs `2^256 · K₂ / (2^1600 - K₁)`. A fresh last call hits the
target digest with probability at most `2^1344 / (2^1600 - T) ≤ 2 · 2^-256`. -/

open OracleComp OracleSpec
open scoped ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

namespace Nr

/-! ## The lazy table -/

theorem n3_fl_cons (a b x : KeccakState) (E : PermutationEdges KeccakState) :
    forwardLookup ((a, b) :: E) x = if a = x then some b else forwardLookup E x := rfl

theorem n3_il_cons (a b y : KeccakState) (E : PermutationEdges KeccakState) :
    inverseLookup ((a, b) :: E) y = if b = y then some a else inverseLookup E y := rfl

theorem n3_fl_mem {E : PermutationEdges KeccakState} {x y : KeccakState}
    (h : forwardLookup E x = some y) : x ∈ E.map Prod.fst := by
  induction E with
  | nil => exact nomatch h
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    rw [n3_fl_cons] at h
    by_cases hab : a = x
    · exact List.mem_cons.2 (Or.inl hab.symm)
    · rw [ite_eq_right_iff.2 (fun h' => absurd h' hab)] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem n3_il_mem {E : PermutationEdges KeccakState} {x y : KeccakState}
    (h : inverseLookup E y = some x) : y ∈ E.map Prod.snd := by
  induction E with
  | nil => exact nomatch h
  | cons p E ih =>
    obtain ⟨a, b⟩ := p
    rw [n3_il_cons] at h
    by_cases hab : b = y
    · exact List.mem_cons.2 (Or.inl hab.symm)
    · rw [ite_eq_right_iff.2 (fun h' => absurd h' hab)] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem n3_fl_skip (A B : PermutationEdges KeccakState) (a b x : KeccakState) (h : a ≠ x) :
    forwardLookup (A ++ (a, b) :: B) x = forwardLookup (A ++ B) x := by
  induction A with
  | nil =>
    show forwardLookup ((a, b) :: B) x = forwardLookup B x
    rw [n3_fl_cons, ite_eq_right_iff.2 (fun h' => absurd h' h)]
  | cons p A ih =>
    obtain ⟨c, d⟩ := p
    show forwardLookup ((c, d) :: (A ++ (a, b) :: B)) x = forwardLookup ((c, d) :: (A ++ B)) x
    rw [n3_fl_cons, n3_fl_cons, ih]

theorem n3_il_skip (A B : PermutationEdges KeccakState) (a b y : KeccakState) (h : b ≠ y) :
    inverseLookup (A ++ (a, b) :: B) y = inverseLookup (A ++ B) y := by
  induction A with
  | nil =>
    show inverseLookup ((a, b) :: B) y = inverseLookup B y
    rw [n3_il_cons, ite_eq_right_iff.2 (fun h' => absurd h' h)]
  | cons p A ih =>
    obtain ⟨c, d⟩ := p
    show inverseLookup ((c, d) :: (A ++ (a, b) :: B)) y = inverseLookup ((c, d) :: (A ++ B)) y
    rw [n3_il_cons, n3_il_cons, ih]

theorem n3_fl_hit (E : PermutationEdges KeccakState) (a b : KeccakState) :
    forwardLookup ((a, b) :: E) a = some b := by
  rw [n3_fl_cons]; exact ite_eq_left_iff.2 fun h => absurd rfl h

theorem n3_run_coin (n : ℕ) (E : PermutationEdges KeccakState) :
    (lazyRandomPermutationOracles (Sum.inl n)).run E =
      (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, E) := rfl

theorem n3_run_fwd_some {x y : KeccakState} {E : PermutationEdges KeccakState}
    (h : forwardLookup E x = some y) :
    (lazyRandomPermutationOracles (Sum.inr (.forward x))).run E = pure (y, E) := by
  delta lazyRandomPermutationOracles lazyRandomPermutation
  dsimp only [StateT.run_mk]
  rw [h]

theorem n3_run_fwd_none {x : KeccakState} {E : PermutationEdges KeccakState}
    (h : forwardLookup E x = none) :
    (lazyRandomPermutationOracles (Sum.inr (.forward x))).run E =
      (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd) := by
  delta lazyRandomPermutationOracles lazyRandomPermutation
  dsimp only [StateT.run_mk]
  rw [h]

theorem n3_run_inv_some {x y : KeccakState} {E : PermutationEdges KeccakState}
    (h : inverseLookup E y = some x) :
    (lazyRandomPermutationOracles (Sum.inr (.inverse y))).run E = pure (x, E) := by
  delta lazyRandomPermutationOracles lazyRandomPermutation
  dsimp only [StateT.run_mk]
  rw [h]

theorem n3_run_inv_none {y : KeccakState} {E : PermutationEdges KeccakState}
    (h : inverseLookup E y = none) :
    (lazyRandomPermutationOracles (Sum.inr (.inverse y))).run E =
      (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst) := by
  delta lazyRandomPermutationOracles lazyRandomPermutation
  dsimp only [StateT.run_mk]
  rw [h]

theorem n3_pcc_inl (n) : permutationCallCost (.inl n) = 0 := rfl
theorem n3_pcc_inr (q) : permutationCallCost (.inr q) = 1 := rfl

/-- One step of the table only puts edges on top, at most its cost of them. -/
theorem n3_step_supp (t : RandomPermutationOracles.Domain) (E : PermutationEdges KeccakState) :
    ∀ z ∈ support ((lazyRandomPermutationOracles t).run E), ∃ N, z.2 = N ++ E ∧ N.length ≤ permutationCallCost t := by
  intro z hz
  rcases t with n | (x | y)
  · rw [n3_run_coin, mem_support_bind_iff] at hz
    obtain ⟨u, _, hu⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hu
    exact ⟨[], by rw [hu]; rfl, Nat.zero_le _⟩
  · cases hl : forwardLookup E x with
    | some y =>
      rw [n3_run_fwd_some hl, support_pure, Set.mem_singleton_iff] at hz
      exact ⟨[], by rw [hz]; rfl, Nat.zero_le _⟩
    | none =>
      rw [n3_run_fwd_none hl, support_map] at hz
      obtain ⟨u, _, hu⟩ := hz
      exact ⟨[(x, u)], by rw [← hu]; rfl, le_refl _⟩
  · cases hl : inverseLookup E y with
    | some x =>
      rw [n3_run_inv_some hl, support_pure, Set.mem_singleton_iff] at hz
      exact ⟨[], by rw [hz]; rfl, Nat.zero_le _⟩
    | none =>
      rw [n3_run_inv_none hl, support_map] at hz
      obtain ⟨u, _, hu⟩ := hz
      exact ⟨[(u, y)], by rw [← hu]; rfl, le_refl _⟩

/-- A run of cost at most `Q` puts at most `Q` edges on top of its starting table. -/
theorem n3_run_supp {α : Type} (G : OracleComp RandomPermutationOracles α) :
    ∀ (Q : ℕ) (E : PermutationEdges KeccakState), QueryCostAtMost G permutationCallCost Q →
      ∀ z ∈ support ((simulateQ lazyRandomPermutationOracles G).run E), ∃ N, z.2 = N ++ E ∧ N.length ≤ Q := by
  induction G using OracleComp.inductionOn with
  | pure a =>
    intro Q E _ z hz
    rw [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact ⟨[], by rw [hz]; rfl, Nat.zero_le _⟩
  | query_bind t k ih =>
    intro Q E hQ z hz
    unfold QueryCostAtMost at hQ
    rw [isQueryBound_query_bind_iff] at hQ
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    obtain ⟨N1, h1, l1⟩ := n3_step_supp t E p hp
    obtain ⟨N2, h2, l2⟩ := ih p.1 (Q - permutationCallCost t) p.2 (hQ.2 p.1) z hz
    refine ⟨N2 ++ N1, by rw [h2, h1, List.append_assoc], ?_⟩
    rw [List.length_append]
    have := hQ.1
    omega

/-- The simulation of a coin computation leaves the table alone. -/
theorem n3_run_liftM {β : Type} (pc : ProbComp β) (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (liftM pc : OracleComp RandomPermutationOracles β)).run E =
      (fun v => (v, E)) <$> pc := by
  induction pc using OracleComp.inductionOn with
  | pure v => simp
  | query_bind n k ih =>
    rw [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind]
    change (simulateQ lazyRandomPermutationOracles
      (liftM (RandomPermutationOracles.query (Sum.inl n)) >>= fun u => liftM (k u))).run E = _
    rw [simulateQ_query_bind, StateT.run_bind]
    change (lazyRandomPermutationOracles (Sum.inl n)).run E >>= (fun p => (simulateQ lazyRandomPermutationOracles (liftM (k p.1))).run p.2) = _
    rw [n3_run_coin, bind_assoc, map_bind]
    simp only [pure_bind, ih]

/-! ## Probability helpers -/

section Prob

variable {α β ω : Type}

theorem n3_bind_le (mx : ProbComp α) (f : α → ProbComp Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ ε) : prEvent (mx >>= f) ≤ ε := by
  have := prEvent_bind_le_of_forall_le_of_support mx f (fun p => p) (ε := ε) (by simpa using h)
  simpa using this

theorem n3_mass_le (mx : ProbComp α) : ∑' a, Pr{let z ← mx}[z = a] ≤ 1 := by
  have h := prEvent_bind_eq_tsum_prEvent mx (fun _ => (fun _ : α => True) <$> mx)
  have h1 : prEvent ((fun _ : α => True) <$> mx) = 1 := prEvent_true_eq_one mx
  simp only [h1, mul_one] at h
  rw [← h]
  exact prEvent_le_one _

theorem n3_w_zero (mx : ProbComp α) (a : α) (ha : a ∉ support mx) : Pr{let z ← mx}[z = a] = 0 :=
  prEvent_eq_zero_of_forall_mem_support mx (· = a) fun _ hz h => ha (h ▸ hz)

/-- A bound with an additive slack after every possible draw survives the draw. -/
theorem n3_bind_add (mx : ProbComp α) (f g : α → ProbComp Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + ε) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + ε := by
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent]
  calc ∑' a, Pr{let z ← mx}[z = a] * prEvent (f a)
      ≤ ∑' a, (Pr{let z ← mx}[z = a] * prEvent (g a) + Pr{let z ← mx}[z = a] * ε) := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ support mx
        · rw [← mul_add]
          gcongr; exact h a ha
        · rw [n3_w_zero mx a ha, zero_mul, zero_mul, zero_mul, zero_add]
    _ = ∑' a, Pr{let z ← mx}[z = a] * prEvent (g a) + (∑' a, Pr{let z ← mx}[z = a]) * ε := by
        rw [tsum_add, ENNReal.tsum_mul_right]
    _ ≤ ∑' a, Pr{let z ← mx}[z = a] * prEvent (g a) + 1 * ε := by
        gcongr
        exact n3_mass_le mx
    _ = _ := by rw [one_mul]

/-- **Swap.** If the event has probability at most `ε` over `mx` for every outcome of `my`, it has
probability at most `ε` when `mx` is drawn first. -/
theorem n3_swap_le (mx : ProbComp α) (my : ProbComp β) (r : α → β → Prop) (ε : ℝ≥0∞)
    (h : ∀ b ∈ support my, prEvent ((fun a => r a b) <$> mx) ≤ ε) :
    prEvent (mx >>= fun a => r a <$> my) ≤ ε := by
  calc prEvent (mx >>= fun a => r a <$> my)
        = prEvent (mx >>= fun a => my >>= fun b => pure (r a b)) := by
          simp only [map_eq_bind_pure_comp]; rfl
    _ = prEvent (my >>= fun b => mx >>= fun a => pure (r a b)) := prEvent_bind_bind_swap _ _ _
    _ = prEvent (my >>= fun b => (fun a => r a b) <$> mx) := by
          simp only [map_eq_bind_pure_comp]; rfl
    _ ≤ ε := n3_bind_le my _ ε h

/-- **Through a finite view.** If the continuation sees the first draw only through `hf`, an event
of the first draw and the continuation's outcome costs at most `card δ` times its worst bound
over a fixed view. -/
theorem n3_fib {δ : Type} [Fintype δ] (U : ProbComp β) (hf : β → δ) (K : δ → ProbComp ω)
    (r : β → ω → Prop) (ε : ℝ≥0∞)
    (h : ∀ d, ∀ w ∈ support (K d), prEvent ((fun y => r y w) <$> U) ≤ ε) :
    prEvent (U >>= fun y => r y <$> K (hf y)) ≤ (Fintype.card δ : ℝ≥0∞) * ε := by
  calc prEvent (U >>= fun y => r y <$> K (hf y))
        ≤ ∑ d, prEvent (U >>= fun y => r y <$> K d) := by
          rw [prEvent_bind_eq_tsum_prEvent]
          simp only [prEvent_bind_eq_tsum_prEvent]
          rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
          refine tsum_le_tsum fun y => ?_
          exact Finset.single_le_sum (f := fun d => Pr{let z ← U}[z = y] * prEvent (r y <$> K d))
            (fun _ _ => zero_le) (Finset.mem_univ (hf y))
    _ ≤ ∑ _d : δ, ε := Finset.sum_le_sum fun d _ => n3_swap_le U (K d) r ε (h d)
    _ = (Fintype.card δ : ℝ≥0∞) * ε := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Prob

/-! ## Min-entropy -/

theorem n3_ment {σ : Type} (D : ProbComp σ) (k : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ (2 : ℝ≥0∞)⁻¹ ^ k) (g : σ → KeccakState)
    (hg : ∀ m m', m ∈ support D → m' ∈ support D → g m = g m' → m = m')
    (l : List KeccakState) :
    Pr{let m ← D}[g m ∈ l] ≤ (l.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
  induction l with
  | nil =>
    rw [prEvent_eq_zero_of_forall_mem_support D _ fun _ _ h => List.not_mem_nil h]
    exact zero_le
  | cons e l ih =>
    have h1 : Pr{let m ← D}[g m = e] ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
      by_cases hex : ∃ m0 ∈ support D, g m0 = e
      · obtain ⟨m0, hm0, he⟩ := hex
        exact (prEvent_mono_of_support D _ (· = m0)
          fun m hm h => hg m m0 hm hm0 (h.trans he.symm)).trans (hk m0)
      · rw [prEvent_eq_zero_of_forall_mem_support D _ fun m hm h => hex ⟨m, hm, h⟩]
        exact zero_le
    calc Pr{let m ← D}[g m ∈ e :: l] = Pr{let m ← D}[g m = e ∨ g m ∈ l] :=
          prEvent_congr D _ _ fun _ => List.mem_cons
      _ ≤ Pr{let m ← D}[g m = e] + Pr{let m ← D}[g m ∈ l] := prEvent_or_le D _ _
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ k + (l.length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := add_le_add h1 ih
      _ = ((e :: l).length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k := by
          rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

/-! ## Uniform draws avoiding a list -/

section Gen
variable {S : Type} [Fintype S] [DecidableEq S] [SampleableType S]

theorem n3_pr_avoid (l : List S) (h : ∃ y, y ∉ l) (B : Finset S) :
    Pr{let y ← uniformAvoiding l}[y ∈ B] =
      ((Finset.univ.filter fun y => y ∉ l ∧ y ∈ B).card : ℝ≥0∞) /
        ((Finset.univ.filter fun y => y ∉ l).card : ℝ≥0∞) := by
  delta uniformAvoiding
  rw [dite_eq_left_of_eq_true (eq_true h), prEvent_map]
  let : Nonempty {y // y ∉ l} := ⟨⟨h.choose, h.choose_spec⟩⟩
  let : SampleableType {y // y ∉ l} := SampleableType.subtype S (· ∉ l)
  rw [SampleableType.prEvent_uniformSample, Fintype.card_subtype]
  congr 2
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∉ l) (· ∈ B))

omit [SampleableType S] in
theorem n3_den_ge (l : List S) :
    Fintype.card S - l.length ≤ (Finset.univ.filter fun y => y ∉ l).card := by
  have h1 : (Finset.univ : Finset S) ⊆ (Finset.univ.filter fun y => y ∉ l) ∪ l.toFinset := by
    intro y _
    by_cases hl : y ∈ l
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 hl)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  have h3 := List.toFinset_card_le l
  rw [Finset.card_univ] at h2
  omega

omit [SampleableType S] in
theorem n3_avoid_ex (l : List S) (h : l.length < Fintype.card S) : ∃ y, y ∉ l := by
  by_contra hc
  have h0 := n3_den_ge l
  have : (Finset.univ.filter fun y => y ∉ l) = ∅ :=
    Finset.filter_false_of_mem fun y _ hy => hc ⟨y, hy⟩
  rw [this, Finset.card_empty] at h0
  omega

/-- A draw avoiding one more point `v` dominates the draw avoiding the shorter list, off `v`. -/
theorem n3_avoid_dom (l1 l2 : List S) (v : S) (hv : v ∉ l1) (hl : ∀ u, u ∈ l2 ↔ u = v ∨ u ∈ l1)
    (P : S → Prop) :
    Pr{let u ← uniformAvoiding l1}[P u ∧ u ≠ v] ≤ Pr{let u ← uniformAvoiding l2}[P u] := by
  classical
  have e1 : Pr{let u ← uniformAvoiding l1}[P u ∧ u ≠ v] =
      Pr{let u ← uniformAvoiding l1}[u ∈ Finset.univ.filter fun u => P u ∧ u ≠ v] :=
    prEvent_congr _ _ _ fun u => by rw [Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩,
      fun h => h.2⟩
  rw [e1, n3_pr_avoid l1 ⟨v, hv⟩]
  by_cases h2 : ∃ y, y ∉ l2
  · have e2 : Pr{let u ← uniformAvoiding l2}[P u] =
        Pr{let u ← uniformAvoiding l2}[u ∈ Finset.univ.filter P] :=
      prEvent_congr _ _ _ fun u => by
        rw [Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_univ _, h⟩, fun h => h.2⟩
    rw [e2, n3_pr_avoid l2 h2]
    have hnum : (Finset.univ.filter fun y => y ∉ l1 ∧ y ∈ Finset.univ.filter fun u => P u ∧ u ≠ v) =
        (Finset.univ.filter fun y => y ∉ l2 ∧ y ∈ Finset.univ.filter P) := by
      refine Finset.filter_congr fun y _ => ?_
      rw [Finset.mem_filter, Finset.mem_filter, hl]
      constructor
      · rintro ⟨h1, _, hP, hne⟩
        exact ⟨fun h => h.elim hne h1, Finset.mem_univ _, hP⟩
      · rintro ⟨h1, _, hP⟩
        exact ⟨fun h => h1 (Or.inr h), Finset.mem_univ _, hP, fun h => h1 (Or.inl h)⟩
    rw [hnum]
    refine ENNReal.div_le_div_left ?_ _
    exact_mod_cast Finset.card_le_card fun y hy => by
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, fun h => hy.2 ((hl y).2 (Or.inr h))⟩
  · have hnum : (Finset.univ.filter fun y => y ∉ l1 ∧ y ∈ Finset.univ.filter fun u => P u ∧ u ≠ v) =
        ∅ := by
      refine Finset.filter_false_of_mem fun y _ hy => h2 ⟨y, fun h => ?_⟩
      rw [Finset.mem_filter] at hy
      rcases (hl y).1 h with h' | h'
      · exact hy.2.2.2 h'
      · exact hy.1 h'
    rw [hnum, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
    exact zero_le

omit [SampleableType S] in
theorem n3_filt_app (l N : List S) :
    (Finset.univ.filter fun y => y ∉ l ∧ y ∈ (N ++ l).toFinset).card ≤ N.length := by
  refine (Finset.card_le_card fun y hy => ?_).trans (List.toFinset_card_le N)
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_append] at hy
  exact List.mem_toFinset.2 (hy.2.2.resolve_right hy.2.1)

omit [SampleableType S] in
theorem n3_filt_card (l : List S) (B : Finset S) :
    (Finset.univ.filter fun y => y ∉ l ∧ y ∈ B).card ≤ B.card :=
  Finset.card_le_card fun _ hy => (Finset.mem_filter.1 hy).2.2

/-- A draw avoiding `l` lands in `B` with probability at most `#(B \ l) / (card S - |l|)`. -/
theorem n3_avoid_ub (l : List S) (B : Finset S) (c : ℕ)
    (hc : (Finset.univ.filter fun y => y ∉ l ∧ y ∈ B).card ≤ c) (hl : l.length < Fintype.card S) :
    Pr{let y ← uniformAvoiding l}[y ∈ B] ≤
      (c : ℝ≥0∞) / ((Fintype.card S : ℝ≥0∞) - l.length) := by
  rw [n3_pr_avoid l (n3_avoid_ex l hl)]
  refine ENNReal.div_le_div (by exact_mod_cast hc) ?_
  calc (Fintype.card S : ℝ≥0∞) - l.length = ((Fintype.card S - l.length : ℕ) : ℝ≥0∞) :=
        (ENNReal.natCast_sub _ _).symm
    _ ≤ _ := by exact_mod_cast n3_den_ge l

end Gen

theorem n3_card : Fintype.card KeccakState = 2 ^ 1600 := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt64 25), Fintype.card_fun, Fintype.card_fin,
    ← FinEnum.card_eq_fintypeCard, FinEnum.card_UInt64, ← pow_mul]

/-! ## The table without the challenger's edge -/

/-- The table with the edge `(a, b)` put back at depth `n₀` from the bottom. -/
def n3f (n₀ : ℕ) (a b : KeccakState) (E : PermutationEdges KeccakState) :
    PermutationEdges KeccakState :=
  E.take (E.length - n₀) ++ (a, b) :: E.drop (E.length - n₀)

/-- The flag: `a` called or `b` answered. -/
def n3bad (a b : KeccakState) (E : PermutationEdges KeccakState) : Prop :=
  a ∈ E.map Prod.fst ∨ b ∈ E.map Prod.snd

theorem n3f_cons (n₀ : ℕ) (a b : KeccakState) (p : KeccakState × KeccakState)
    (E : PermutationEdges KeccakState) (h : n₀ ≤ E.length) :
    n3f n₀ a b (p :: E) = p :: n3f n₀ a b E := by
  delta n3f
  rw [List.length_cons, show E.length + 1 - n₀ = (E.length - n₀) + 1 by omega,
    List.take_succ_cons, List.drop_succ_cons]
  rfl

theorem n3f_base (n₀ : ℕ) (a b : KeccakState) (E : PermutationEdges KeccakState)
    (h : E.length = n₀) : n3f n₀ a b E = (a, b) :: E := by
  delta n3f
  rw [h, Nat.sub_self, List.take_zero, List.drop_zero]
  rfl

theorem n3f_fl (n₀ : ℕ) (a b x : KeccakState) (E : PermutationEdges KeccakState) (h : a ≠ x) :
    forwardLookup (n3f n₀ a b E) x = forwardLookup E x := by
  delta n3f
  rw [n3_fl_skip _ _ a b x h, List.take_append_drop]

theorem n3f_il (n₀ : ℕ) (a b y : KeccakState) (E : PermutationEdges KeccakState) (h : b ≠ y) :
    inverseLookup (n3f n₀ a b E) y = inverseLookup E y := by
  delta n3f
  rw [n3_il_skip _ _ a b y h, List.take_append_drop]

theorem n3f_snd (n₀ : ℕ) (a b : KeccakState) (E : PermutationEdges KeccakState) (u : KeccakState) :
    u ∈ (n3f n₀ a b E).map Prod.snd ↔ u = b ∨ u ∈ E.map Prod.snd := by
  have e : E.map Prod.snd = (E.take (E.length - n₀)).map Prod.snd ++
      (E.drop (E.length - n₀)).map Prod.snd := by rw [← List.map_append, List.take_append_drop]
  delta n3f
  rw [e, List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.mem_append]
  tauto

theorem n3f_fst (n₀ : ℕ) (a b : KeccakState) (E : PermutationEdges KeccakState) (u : KeccakState) :
    u ∈ (n3f n₀ a b E).map Prod.fst ↔ u = a ∨ u ∈ E.map Prod.fst := by
  have e : E.map Prod.fst = (E.take (E.length - n₀)).map Prod.fst ++
      (E.drop (E.length - n₀)).map Prod.fst := by rw [← List.map_append, List.take_append_drop]
  delta n3f
  rw [e, List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.mem_append]
  tauto

theorem n3_mem_fst (x u : KeccakState) (E : PermutationEdges KeccakState) :
    x ∈ ((x, u) :: E).map Prod.fst := List.mem_map.2 ⟨(x, u), List.mem_cons_self, rfl⟩

theorem n3_mem_snd (x u : KeccakState) (E : PermutationEdges KeccakState) :
    u ∈ ((x, u) :: E).map Prod.snd := List.mem_map.2 ⟨(x, u), List.mem_cons_self, rfl⟩

/-- **One step.** Off the flag, a step of the table without the edge, read through `n3f`, is
dominated by the step of the table with the edge. -/
theorem n3_dom (n₀ : ℕ) (a b : KeccakState) :
    QueryImpl.DominatedUntilBad lazyRandomPermutationOracles lazyRandomPermutationOracles
      (n3f n₀ a b) (fun E => n₀ ≤ E.length) (n3bad a b) := by
  intro t E hE hb Q
  rcases t with n | (x | y)
  · calc Pr{let z ← (lazyRandomPermutationOracles (Sum.inl n)).run E}[
            Q (z.1, n3f n₀ a b z.2) ∧ ¬ n3bad a b z.2]
          ≤ Pr{let z ← (lazyRandomPermutationOracles (Sum.inl n)).run E}[
            Q (z.1, n3f n₀ a b z.2)] := prEvent_mono_of_support _ _ _ fun _ _ h => h.1
      _ = Pr{let z ← (fun z => (z.1, n3f n₀ a b z.2)) <$>
            (lazyRandomPermutationOracles (Sum.inl n)).run E}[Q z] := (prEvent_map _ _ _).symm
      _ = _ := by rw [n3_run_coin, n3_run_coin, map_bind]; simp only [map_pure]
  · cases hl : forwardLookup E x with
    | some y' =>
      have hx : a ≠ x := fun h => hb (Or.inl (h ▸ n3_fl_mem hl))
      have hl' : forwardLookup (n3f n₀ a b E) x = some y' := (n3f_fl n₀ a b x E hx).trans hl
      calc _ ≤ Pr{let z ← (lazyRandomPermutationOracles (Sum.inr (.forward x))).run E}[
              Q (z.1, n3f n₀ a b z.2)] := prEvent_mono_of_support _ _ _ fun _ _ h => h.1
        _ = Pr{let z ← (fun z => (z.1, n3f n₀ a b z.2)) <$>
              (lazyRandomPermutationOracles (Sum.inr (.forward x))).run E}[Q z] :=
            (prEvent_map _ _ _).symm
        _ = _ := by rw [n3_run_fwd_some hl, n3_run_fwd_some hl', map_pure]
    | none =>
      by_cases hxa : x = a
      · rw [n3_run_fwd_none hl, prEvent_map, prEvent_eq_zero_of_forall_mem_support _ _
          fun u _ h => h.2 (Or.inl (hxa ▸ n3_mem_fst x u E))]
        exact zero_le
      · have hl' : forwardLookup (n3f n₀ a b E) x = none :=
          (n3f_fl n₀ a b x E (Ne.symm hxa)).trans hl
        rw [n3_run_fwd_none hl, n3_run_fwd_none hl', prEvent_map, prEvent_map]
        calc _ ≤ Pr{let u ← uniformAvoiding (E.map Prod.snd)}[
              Q (u, (x, u) :: n3f n₀ a b E) ∧ u ≠ b] :=
            prEvent_mono_of_support _ _ _ fun u _ h =>
              ⟨by rw [← n3f_cons n₀ a b _ E hE]; exact h.1,
                fun hu => h.2 (Or.inr (hu ▸ n3_mem_snd x u E))⟩
          _ ≤ _ := n3_avoid_dom _ _ b (fun h => hb (Or.inr h)) (n3f_snd n₀ a b E) _
  · cases hl : inverseLookup E y with
    | some x' =>
      have hy : b ≠ y := fun h => hb (Or.inr (h ▸ n3_il_mem hl))
      have hl' : inverseLookup (n3f n₀ a b E) y = some x' := (n3f_il n₀ a b y E hy).trans hl
      calc _ ≤ Pr{let z ← (lazyRandomPermutationOracles (Sum.inr (.inverse y))).run E}[
              Q (z.1, n3f n₀ a b z.2)] := prEvent_mono_of_support _ _ _ fun _ _ h => h.1
        _ = Pr{let z ← (fun z => (z.1, n3f n₀ a b z.2)) <$>
              (lazyRandomPermutationOracles (Sum.inr (.inverse y))).run E}[Q z] :=
            (prEvent_map _ _ _).symm
        _ = _ := by rw [n3_run_inv_some hl, n3_run_inv_some hl', map_pure]
    | none =>
      by_cases hyb : y = b
      · rw [n3_run_inv_none hl, prEvent_map, prEvent_eq_zero_of_forall_mem_support _ _
          fun u _ h => h.2 (Or.inr (hyb ▸ n3_mem_snd u y E))]
        exact zero_le
      · have hl' : inverseLookup (n3f n₀ a b E) y = none :=
          (n3f_il n₀ a b y E (Ne.symm hyb)).trans hl
        rw [n3_run_inv_none hl, n3_run_inv_none hl', prEvent_map, prEvent_map]
        calc _ ≤ Pr{let u ← uniformAvoiding (E.map Prod.fst)}[
              Q (u, (u, y) :: n3f n₀ a b E) ∧ u ≠ a] :=
            prEvent_mono_of_support _ _ _ fun u _ h =>
              ⟨by rw [← n3f_cons n₀ a b _ E hE]; exact h.1,
                fun hu => h.2 (Or.inl (hu ▸ n3_mem_fst u y E))⟩
          _ ≤ _ := n3_avoid_dom _ _ a (fun h => hb (Or.inl h)) (n3f_fst n₀ a b E) _

theorem n3_inv (n₀ : ℕ) : QueryImpl.PreservesInv lazyRandomPermutationOracles
    (fun E : PermutationEdges KeccakState => n₀ ≤ E.length) := fun t E h z hz => by
  obtain ⟨N, hz2, _⟩ := n3_step_supp t E z hz
  show n₀ ≤ z.2.length
  rw [hz2, List.length_append]
  omega

theorem n3_badinv (a b : KeccakState) :
    QueryImpl.PreservesInv lazyRandomPermutationOracles (n3bad a b) := fun t E h z hz => by
  obtain ⟨N, hz2, _⟩ := n3_step_supp t E z hz
  show n3bad a b z.2
  rw [hz2]
  rcases h with h | h
  · exact Or.inl (by rw [List.map_append]; exact List.mem_append_right _ h)
  · exact Or.inr (by rw [List.map_append]; exact List.mem_append_right _ h)

/-- **Identical until bad.** A run on the table with the challenger's edge `(a, b)` on top of `E`
is bounded by the run on `E`, read through `n3f`, or the flag. -/
theorem n3_post {γ : Type} (G : OracleComp RandomPermutationOracles γ) (a b : KeccakState)
    (E : PermutationEdges KeccakState) (P : γ × PermutationEdges KeccakState → Prop) :
    Pr{let z ← (simulateQ lazyRandomPermutationOracles G).run ((a, b) :: E)}[P z] ≤
      Pr{let z ← (simulateQ lazyRandomPermutationOracles G).run E}[
        P (z.1, n3f E.length a b z.2) ∨ n3bad a b z.2] := by
  have := (n3_dom E.length a b).prEvent_simulateQ_run_le_map_or_bad (n3_inv E.length)
    (n3_badinv a b) G E (le_refl _) P
  rwa [n3f_base E.length a b E rfl] at this

/-! ## More probability helpers -/

section Prob2

variable {α β : Type}

theorem n3_bind_split (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support mx, ¬ p a → prEvent (f a) ≤ ε) :
    prEvent (mx >>= f) ≤ prEvent (p <$> mx) + ε := by
  have := prEvent_bind_le_prEvent_add_of_support mx f p (fun q => q) (ε := ε)
    (by simpa using h)
  simpa using this

theorem n3_bind_le_add (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) ≤ prEvent (g a) + prEvent (k a)) :
    prEvent (mx >>= f) ≤ prEvent (mx >>= g) + prEvent (mx >>= k) := by
  rw [prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent, prEvent_bind_eq_tsum_prEvent,
    ← tsum_add]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ support mx
  · rw [← mul_add]
    gcongr
    exact h a ha
  · rw [n3_w_zero mx a ha, zero_mul, zero_mul, zero_mul, zero_add]

theorem n3_bind_one (mx : ProbComp α) (f : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, prEvent (f a) = 1) : prEvent (mx >>= f) = 1 := by
  rw [prEvent_bind_congr_of_support mx f (fun _ => (fun _ : Unit => True) <$> (pure () : ProbComp Unit))
    fun a ha => (h a ha).trans (prEvent_true_eq_one _).symm, OracleComp.prEvent_bind_const]
  exact prEvent_true_eq_one _

end Prob2

/-! ## Arithmetic -/

theorem n3_den (n : ℕ) (hn : n ≤ 2 ^ 64) : (2 : ℝ≥0∞) ^ 1599 ≤ 2 ^ 1600 - n := by
  have hn' : (n : ℝ≥0∞) ≤ 2 ^ 64 :=
    (Nat.cast_le.2 hn).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (ENNReal.pow_ne_top
    ENNReal.ofNat_ne_top) hn') ?_
  calc (n : ℝ≥0∞) + 2 ^ 1599 ≤ 2 ^ 1599 + 2 ^ 1599 :=
        add_le_add (hn'.trans (pow_le_pow_right₀ one_le_two (by norm_num))) le_rfl
    _ = 2 ^ 1600 := by rw [← two_mul, ← pow_succ']

theorem n3_pow (a b : ℕ) : (2 : ℝ≥0∞)⁻¹ ^ b * 2 ^ (a + b) = 2 ^ a := by
  rw [pow_add, mul_comm, mul_assoc, ← mul_pow,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow, mul_one]

/-- A fresh answer hits a digest: `2^1344 / (2^1600 - n) ≤ 2 · 2^-256`. -/
theorem n3_epsz (n : ℕ) (hn : n ≤ 2 ^ 64) :
    ((2 ^ 1344 : ℕ) : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 1600 - n) ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  refine (ENNReal.div_le_div_left (n3_den n hn) _).trans (ENNReal.div_le_of_le_mul ?_)
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 : ℝ≥0∞), mul_assoc, ← pow_succ',
    show (1599 + 1 : ℕ) = 1344 + 256 from rfl, n3_pow]

/-- An answer guessed from its digest: `2^256 · (c / (2^1600 - n)) ≤ c · 2^-256`. -/
theorem n3_epsy (c n : ℕ) (hn : n ≤ 2 ^ 64) :
    ((2 ^ 256 : ℕ) : ℝ≥0∞) * ((c : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 1600 - n)) ≤
      (c : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  calc ((2 ^ 256 : ℕ) : ℝ≥0∞) * ((c : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ 1600 - n))
      ≤ (2 : ℝ≥0∞) ^ 256 * ((c : ℝ≥0∞) / 2 ^ 1599) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        gcongr
        exact n3_den n hn
    _ ≤ (c : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        rw [ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm _ (c : ℝ≥0∞)]
        gcongr
        rw [show (1599 : ℕ) = 256 + 1343 from rfl, pow_add,
          ENNReal.mul_inv (Or.inl (pow_ne_zero _ two_ne_zero))
            (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)), ← mul_assoc,
          ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top),
          one_mul, ENNReal.inv_pow]
        exact pow_le_pow_right_of_le_one' (ENNReal.inv_le_one.2 one_le_two) (show 256 ≤ 1343 by norm_num)

/-! ## Digests -/

theorem n3_lane (y : KeccakState) (i : ℕ) (hi : i < 25) : Keccak.lane y i = y[i] := by
  show y.toArray.getD i 0 = y[i]
  show (if h : i < y.toArray.size then y.toArray[i] else 0) = y[i]
  rw [dite_eq_left_of_eq_true (eq_true (by rw [Vector.size_toArray]; exact hi))]
  rfl

/-- The state with digest `d` and lanes `4 … 24` from `z`. -/
def n3asm (d : Digest256) (z : Fin 21 → UInt64) : KeccakState :=
  Vector.ofFn fun i : Fin 25 => if h : i.val < 4 then d[i.val] else z ⟨i.val - 4, by omega⟩

theorem n3_asm_dig (y : KeccakState) :
    n3asm (dig y) (fun j : Fin 21 => y[j.val + 4]) = y := by
  refine Vector.ext fun i hi => ?_
  delta n3asm
  rw [Vector.getElem_ofFn]
  by_cases h4 : i < 4
  · rw [dite_eq_left_of_eq_true (eq_true h4), ← n3_lane y i hi]
    interval_cases i <;> rfl
  · rw [dite_eq_right_of_eq_false (eq_false h4)]
    show y[i - 4 + 4] = y[i]
    congr 1
    omega

/-- The images of a map on a finite type. -/
@[irreducible] noncomputable def n3img {α β : Type} [Fintype α] (g : α ↪ β) : Finset β :=
  (Finset.univ : Finset α).map g

theorem n3_mem_img {α β : Type} [Fintype α] (g : α ↪ β) (a : α) (b : β)
    (h : g a = b) : b ∈ n3img g := by
  delta n3img
  exact h ▸ Finset.mem_map_of_mem g (Finset.mem_univ a)

theorem n3_card_img {α β : Type} [Fintype α] (g : α ↪ β) :
    (n3img g).card = Fintype.card α := by
  delta n3img
  exact (Finset.card_map g).trans Finset.card_univ

theorem n3_asm_get (d : Digest256) (z : Fin 21 → UInt64) (j : Fin 21) :
    (n3asm d z)[j.val + 4]'(by omega) = z j := by
  delta n3asm
  rw [Vector.getElem_ofFn, dite_eq_right_of_eq_false (eq_false (show ¬ (j.val + 4 < 4) by omega))]
  exact congrArg z (Fin.ext (Nat.add_sub_cancel _ _))

theorem n3_asm_inj (d : Digest256) : Function.Injective (n3asm d) := by
  intro z z' h
  funext j
  have := congrArg (fun v : KeccakState => v[j.val + 4]'(by omega)) h
  rwa [n3_asm_get, n3_asm_get] at this

theorem n3_dig_mem (t : Digest256) (z : KeccakState) (h : dig z = t) :
    z ∈ n3img ⟨n3asm t, n3_asm_inj t⟩ := by
  subst h
  exact n3_mem_img _ (fun j : Fin 21 => z[j.val + 4]) z (n3_asm_dig z)

theorem n3_dig_card (t : Digest256) : (n3img ⟨n3asm t, n3_asm_inj t⟩).card = 2 ^ 1344 := by
  rw [n3_card_img, Fintype.card_fun, Fintype.card_fin, ← FinEnum.card_eq_fintypeCard,
    FinEnum.card_UInt64, ← pow_mul]

theorem n3_lt (n e : ℕ) (hn : n ≤ 2 ^ 64) (he : 64 < e) : n < 2 ^ e :=
  lt_of_le_of_lt hn (Nat.pow_lt_pow_right one_lt_two he)

theorem n3_cardE : (Fintype.card KeccakState : ℝ≥0∞) = 2 ^ 1600 := by
  rw [n3_card, Nat.cast_pow, Nat.cast_two]

/-- A fresh answer avoiding `l` has a given digest with probability `≤ 2 · 2^-256`. -/
theorem n3_dig_hit (l : List KeccakState) (t : Digest256) (hl : l.length ≤ 2 ^ 64) :
    Pr{let z ← uniformAvoiding l}[dig z = t] ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hlt : l.length < Fintype.card KeccakState := by
    rw [n3_card]
    exact n3_lt _ 1600 hl (by norm_num)
  calc Pr{let z ← uniformAvoiding l}[dig z = t] ≤
        Pr{let z ← uniformAvoiding l}[z ∈ n3img ⟨n3asm t, n3_asm_inj t⟩] :=
        prEvent_mono_of_support _ _ _ fun z _ h => n3_dig_mem t z h
    _ ≤ ((2 ^ 1344 : ℕ) : ℝ≥0∞) / ((Fintype.card KeccakState : ℝ≥0∞) - l.length) :=
        n3_avoid_ub l _ _ ((n3_filt_card l _).trans (n3_dig_card t).le) hlt
    _ ≤ _ := by
        rw [n3_cardE]
        exact n3_epsz _ hl

/-! ## The game -/

theorem n3_run_qp (x : KeccakState) (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (queryPermutation x)).run E =
      (lazyRandomPermutationOracles (Sum.inr (.forward x))).run E := by
  delta queryPermutation
  rw [simulateQ_spec_query]

theorem n3_cdec (P : Prop) : (cdec P = true) = P := propext (@decide_eq_true_iff P (Classical.propDecidable P))

theorem n3_game {α γ σ : Type} (pre : OracleComp RandomPermutationOracles α) (D : ProbComp σ)
    (x : α → σ → KeccakState) (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (x' : γ → σ → KeccakState) (ok : α → γ → Prop) (tgt : γ → Digest256) :
    Pr{let b ← runWithRandomPermutation (hideGame pre D x post x' ok tgt)}[b = true] =
      prEvent ((simulateQ lazyRandomPermutationOracles pre).run [] >>= fun p => D >>= fun m =>
        (lazyRandomPermutationOracles (Sum.inr (.forward (x p.1 m)))).run p.2 >>= fun q =>
        (simulateQ lazyRandomPermutationOracles (post p.1 (dig q.1))).run q.2 >>= fun r =>
        (fun s => ok p.1 r.1 ∧ dig s.1 = tgt r.1) <$>
          (lazyRandomPermutationOracles (Sum.inr (.forward (x' r.1 m)))).run r.2) := by
  have e1 : runWithRandomPermutation (hideGame pre D x post x' ok tgt) =
      Prod.fst <$> (simulateQ lazyRandomPermutationOracles
        (hideGame pre D x post x' ok tgt)).run [] := rfl
  rw [e1, prEvent_map]
  delta hideGame
  simp only [simulateQ_bind, StateT.run_bind, map_bind, n3_run_liftM, bind_map_left, n3_run_qp,
    simulateQ_pure, StateT.run_pure, map_pure, n3_cdec]
  simp only [map_eq_bind_pure_comp]
  rfl

/-- **The last call.** Unless `ok` holds and the last state was already called, the last digest
hits the target with probability at most `2 · 2^-256`. -/
theorem n3_last (E : PermutationEdges KeccakState) (xc : KeccakState) (okc : Prop)
    (tg : Digest256) (hE : E.length ≤ 2 ^ 64) (h : ¬ (okc ∧ xc ∈ E.map Prod.fst)) :
    Pr{let s ← (lazyRandomPermutationOracles (Sum.inr (.forward xc))).run E}[okc ∧ dig s.1 = tg]
      ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  by_cases hok : okc
  · have hx : xc ∉ E.map Prod.fst := fun hm => h ⟨hok, hm⟩
    have hl : forwardLookup E xc = none := by
      cases h' : forwardLookup E xc with
      | none => rfl
      | some _ => exact absurd (n3_fl_mem h') hx
    rw [n3_run_fwd_none hl, prEvent_map]
    exact (prEvent_mono_of_support _ _ _ fun u _ h => h.2).trans
      (n3_dig_hit _ tg (by rwa [List.length_map]))
  · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun s _ h' => hok h'.1]
    exact zero_le

/-- **The middle.** The challenger's call and `post`, against the run of `post` on the table
without the challenger's edge and the flag. -/
theorem n3_mid {α γ σ : Type} (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (D : ProbComp σ) (x : α → σ → KeccakState) (x' : γ → σ → KeccakState) (ok : α → γ → Prop)
    (K₂ : ℕ) (hsep : ∀ a c m, m ∈ support D → ok a c → x' c m ≠ x a m)
    (hpost : ∀ a d, QueryCostAtMost (post a d) permutationCallCost K₂)
    (a : α) (m : σ) (hm : m ∈ support D) (E : PermutationEdges KeccakState) :
    prEvent ((lazyRandomPermutationOracles (Sum.inr (.forward (x a m)))).run E >>= fun q =>
        (fun r => ok a r.1 ∧ x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig q.1))).run q.2) ≤
      prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) := by
  cases hl : forwardLookup E (x a m) with
  | some _ =>
    have h1 : prEvent (uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) ∨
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
      · exact Or.inl (Or.inr he)
    · rcases hb with hb | hb
      · exact Or.inl (Or.inl hb)
      · exact Or.inr hb

/-- The digest from four lanes. -/
def n3g (d : Fin 4 → UInt64) : Digest256 := #v[d 0, d 1, d 2, d 3]

/-- **The flag.** Over `m` (the run does not see it) a call on `x a m` or `x' c m` costs `2^-k` per
entry; over `y` (the run sees only its digest) an answer `y` costs `2^256 · K₂ / (2^1600 - K₁)`. -/
theorem n3_bad {α γ σ : Type} (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (D : ProbComp σ) (x : α → σ → KeccakState) (x' : γ → σ → KeccakState) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ support D → m' ∈ support D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ support D → m' ∈ support D → x' c m = x' c m' → m = m')
    (hpost : ∀ a d, QueryCostAtMost (post a d) permutationCallCost K₂)
    (hT : K₁ + K₂ + 2 ≤ 2 ^ 64)
    (a : α) (E : PermutationEdges KeccakState) (hE : E.length ≤ K₁) :
    prEvent (D >>= fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
        (fun r => (x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) ≤
      ((2 * (K₁ + K₂) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k + (K₂ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hor : ∀ m y, prEvent ((fun r => (x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) ∨
        y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) ≤
      prEvent ((fun r => x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) +
      prEvent ((fun r => y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E) := fun m y =>
    prEvent_or_le ((simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
      (fun r => x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst)
      (fun r => y ∈ r.2.map Prod.snd)
  refine (n3_bind_le_add D _
    (fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
      (fun r => x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) <$>
        (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
    (fun _ => uniformAvoiding (E.map Prod.snd) >>= fun y =>
      (fun r => y ∈ r.2.map Prod.snd) <$>
        (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
    fun m _ => n3_bind_le_add (uniformAvoiding (E.map Prod.snd)) _ _ _
      fun y _ => hor m y).trans (add_le_add ?_ ?_)
  · calc prEvent (D >>= fun m => uniformAvoiding (E.map Prod.snd) >>= fun y =>
          (fun r => x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) <$>
            (simulateQ lazyRandomPermutationOracles (post a (dig y))).run E)
        = prEvent (D >>= fun m =>
          (fun r => x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) <$>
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
          calc Pr{let m ← D}[x a m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst]
              ≤ Pr{let m ← D}[x a m ∈ r.2.map Prod.fst] +
                  Pr{let m ← D}[x' r.1 m ∈ r.2.map Prod.fst] := prEvent_or_le _ _ _
            _ ≤ ((r.2.map Prod.fst).length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
                  ((r.2.map Prod.fst).length : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k :=
                add_le_add (n3_ment D k hk (x a) (hx a) _) (n3_ment D k hk (x' r.1) (hx' r.1) _)
            _ = (((r.2.map Prod.fst).length + (r.2.map Prod.fst).length : ℕ) : ℝ≥0∞) *
                  (2 : ℝ≥0∞)⁻¹ ^ k := by rw [Nat.cast_add, add_mul]
            _ ≤ _ := by
                gcongr
                omega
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
theorem hide' {α γ σ : Type} (pre : OracleComp RandomPermutationOracles α) (D : ProbComp σ)
    (x : α → σ → KeccakState) (post : α → Digest256 → OracleComp RandomPermutationOracles γ)
    (x' : γ → σ → KeccakState) (ok : α → γ → Prop) (tgt : γ → Digest256) (k K₁ K₂ : ℕ)
    (hk : ∀ m, Pr{let v ← D}[v = m] ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    (hx : ∀ a m m', m ∈ support D → m' ∈ support D → x a m = x a m' → m = m')
    (hx' : ∀ c m m', m ∈ support D → m' ∈ support D → x' c m = x' c m' → m = m')
    (hsep : ∀ a c m, m ∈ support D → ok a c → x' c m ≠ x a m)
    (hpre : QueryCostAtMost pre permutationCallCost K₁)
    (hpost : ∀ a d, QueryCostAtMost (post a d) permutationCallCost K₂)
    (hT : K₁ + K₂ + 2 ≤ 2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (hideGame pre D x post x' ok tgt)}[b = true] ≤
      ((2 * (K₁ + K₂ + 1) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
        ((2 * (K₁ + K₂ + 2) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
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
        (fun r => (x p.1 m ∈ r.2.map Prod.fst ∨ x' r.1 m ∈ r.2.map Prod.fst) ∨
            y ∈ r.2.map Prod.snd) <$>
          (simulateQ lazyRandomPermutationOracles (post p.1 (dig y))).run p.2) +
          2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        gcongr ?_ + _
        exact prEvent_bind_mono_of_support _ _ _ fun p _ =>
          prEvent_bind_mono_of_support _ _ _ fun m hm =>
            n3_mid post D x x' ok K₂ hsep hpost p.1 m hm p.2
    _ ≤ (((2 * (K₁ + K₂) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k + (K₂ : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256) +
          2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        gcongr ?_ + _
        exact n3_bind_le _ _ _ fun p hp => by
          obtain ⟨N1, h1, l1⟩ := n3_run_supp pre K₁ [] hpre p hp
          refine n3_bad post D x x' k K₁ K₂ hk hx hx' hpost hT p.1 p.2 ?_
          rw [h1, List.append_nil]
          exact l1
    _ = ((2 * (K₁ + K₂) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ k +
          ((K₂ + 2 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        rw [add_assoc, Nat.cast_add, Nat.cast_two, add_mul]
    _ ≤ _ := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) zero_le
        · exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) zero_le

end Nr

/-! # BUFF non-resignability, piece N1: the game wins at most as often as its hiding game -/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

namespace Nr

/-- The probability that a coin computation returns `true`. -/
noncomputable abbrev pT (G : ProbComp Bool) : ℝ≥0∞ := Pr{let b ← G}[b = true]

/-- The run of a model computation from a permutation table. -/
noncomputable abbrev sR {α : Type} (G : OracleComp RandomPermutationOracles α)
    (E : PermutationEdges KeccakState) : ProbComp α :=
  (simulateQ lazyRandomPermutationOracles G).run' E

theorem n1_bind_le {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ x ∈ support mx, pT (f x) ≤ pT (g x)) : pT (mx >>= f) ≤ pT (mx >>= g) := by
  let _ : MeasurableSpace α := ⊤
  have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  show prEvent ((fun b => b = true) <$> (mx >>= f)) ≤ prEvent ((fun b => b = true) <$> (mx >>= g))
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  exact lintegral_mono_ae (evalDist.ae_of_forall_mem_support mx _ MeasurableSet.of_discrete
    fun x hx => h x hx)

theorem n1_run_bind {α β : Type} (oa : OracleComp RandomPermutationOracles α)
    (f : α → OracleComp RandomPermutationOracles β) (E : PermutationEdges KeccakState) :
    sR (oa >>= f) E = (simulateQ lazyRandomPermutationOracles oa).run E >>= fun p => sR (f p.1) p.2 := by
  show Prod.fst <$> (simulateQ lazyRandomPermutationOracles (oa >>= f)).run E = _
  rw [simulateQ_bind, StateT.run_bind, map_bind]
  rfl

theorem n1_sim_le {α : Type} (oa : OracleComp RandomPermutationOracles α)
    (f g : α → OracleComp RandomPermutationOracles Bool)
    (h : ∀ x E, pT (sR (f x) E) ≤ pT (sR (g x) E)) (E : PermutationEdges KeccakState) :
    pT (sR (oa >>= f) E) ≤ pT (sR (oa >>= g) E) := by
  rw [n1_run_bind, n1_run_bind]
  exact n1_bind_le _ _ _ fun p _ => h p.1 p.2

theorem n1_coins_run {σ : Type} (D : ProbComp σ) (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles (liftM D : OracleComp RandomPermutationOracles σ)).run E =
      (fun M => (M, E)) <$> D := by
  induction D using OracleComp.inductionOn with
  | pure x => rfl
  | query_bind t k ih =>
    show (simulateQ lazyRandomPermutationOracles
      (liftM (RandomPermutationOracles.query (.inl t)) >>= fun u => liftM (k u))).run E = _
    rw [simulateQ_bind, StateT.run_bind, map_bind]
    have hq : (simulateQ lazyRandomPermutationOracles
        (liftM (RandomPermutationOracles.query (.inl t)))).run E =
        (fun u => (u, E)) <$> (liftM (unifSpec.query t) : ProbComp _) := by
      rw [simulateQ_query]
      rfl
    rw [hq, bind_map_left]
    exact bind_congr fun u => ih u

theorem n1_coins_le {σ : Type} (D : ProbComp σ) (f g : σ → OracleComp RandomPermutationOracles Bool)
    (h : ∀ M ∈ support D, ∀ E, pT (sR (f M) E) ≤ pT (sR (g M) E)) (E : PermutationEdges KeccakState) :
    pT (sR (liftM D >>= f) E) ≤ pT (sR (liftM D >>= g) E) := by
  rw [n1_run_bind, n1_run_bind, n1_coins_run, bind_map_left, bind_map_left]
  exact n1_bind_le _ _ _ fun M hM => h M hM E

theorem n1_pure_false (E : PermutationEdges KeccakState) (G : ProbComp Bool) :
    pT (sR (pure false) E) ≤ pT G := by
  have : pT (sR (pure false) E) = 0 := by
    show prEvent ((fun b => b = true) <$> (pure false : ProbComp Bool)) = 0
    rw [prEvent_pure]
    rfl
  rw [this]
  exact zero_le

theorem n1_and_le (oa : OracleComp RandomPermutationOracles Bool) (b : Bool)
    (E : PermutationEdges KeccakState) :
    pT (sR (oa >>= fun v => pure (b && v)) E) ≤ pT (sR (pure b) E) := by
  cases b
  · have : (fun v => (pure (false && v) : OracleComp RandomPermutationOracles Bool)) =
        fun _ => pure false := rfl
    rw [this, n1_run_bind]
    have h0 : pT ((simulateQ lazyRandomPermutationOracles oa).run E >>= fun p =>
        sR (pure false) p.2) = 0 := by
      have e : ((simulateQ lazyRandomPermutationOracles oa).run E >>= fun p =>
          sR (pure false) p.2) = (fun _ => false) <$> (simulateQ lazyRandomPermutationOracles oa).run E := by
        rw [map_eq_bind_pure_comp]
        rfl
      rw [e]
      show prEvent ((fun b => b = true) <$> ((fun _ => false) <$> _)) = 0
      rw [prEvent_map]
      exact prEvent_eq_zero_of_forall_not _ _ fun _ h => Bool.false_ne_true h
    rw [h0]
    exact zero_le
  · have : pT (sR (pure true) E) = 1 := by
      show prEvent ((fun b => b = true) <$> (pure true : ProbComp Bool)) = 1
      rw [prEvent_pure]
      rfl
    rw [this]
    exact prEvent_le_one _

variable {Seed PublicKey SecretKey Req Msg Sig Forgery Aux : Type}

/-- The game after the hidden message, as `nrGame` runs it. -/
noncomputable def rN (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux)
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (key : PublicKey × SecretKey) (M : List UInt8) : OracleComp RandomPermutationOracles Bool := do
  let d ← keccak256With queryPermutation (pkBytes key.1 ++ M)
  let s ← base.sign key.2 (mkReq a (toMsg d))
  match s with
  | none => return false
  | some σ =>
    let (pk', σ') ← A key.1 (σ, d)
    let d' ← keccak256With queryPermutation (pkBytes pk' ++ M)
    let v ← base.verify pk' (mkF (toMsg d') σ'.1)
    return cdec (pk' ≠ key.1 ∧ d' = σ'.2) && v

theorem n1_game_eq (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux) (D : ProbComp (List UInt8))
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256))) :
    nrGame base pkBytes mkReq toMsg mkF a D A = (liftM base.sampleSeed >>= fun seed =>
      base.generateKeys seed >>= fun key => liftM D >>= fun M =>
        rN base pkBytes mkReq toMsg mkF a A key M) := rfl

theorem n1_tail (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (toMsg : Digest256 → Msg) (mkF : Msg → Sig → Forgery)
    (key : PublicKey × SecretKey) (M : List UInt8) (p : PublicKey × (Sig × Digest256))
    (hM : (pkBytes p.1 ++ M).length ≤ 135) (E : PermutationEdges KeccakState) :
    pT (sR (keccak256With queryPermutation (pkBytes p.1 ++ M) >>= fun d' =>
      base.verify p.1 (mkF (toMsg d') p.2.1) >>= fun v =>
        pure (cdec (p.1 ≠ key.1 ∧ d' = p.2.2) && v)) E) ≤
    pT (sR (queryPermutation (xN' pkBytes (some p) M) >>= fun z =>
      pure (cdec (okN key (some p) ∧ dig z = tgtN (some p)))) E) := by
  rw [keccak_one' _ _ hM, bind_map_left]
  exact n1_sim_le _ _ _ (fun z E' => n1_and_le _ _ E') E

theorem n1_after_sign (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (toMsg : Digest256 → Msg) (mkF : Msg → Sig → Forgery)
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (key : PublicKey × SecretKey) (M : List UInt8) (d : Digest256) (σ : Sig)
    (hM : ∀ p : PublicKey, (pkBytes p ++ M).length ≤ 135) (E : PermutationEdges KeccakState) :
    pT (sR (A key.1 (σ, d) >>= fun p =>
      keccak256With queryPermutation (pkBytes p.1 ++ M) >>= fun d' =>
      base.verify p.1 (mkF (toMsg d') p.2.1) >>= fun v =>
        pure (cdec (p.1 ≠ key.1 ∧ d' = p.2.2) && v)) E) ≤
    pT (sR ((some <$> A key.1 (σ, d)) >>= fun c => queryPermutation (xN' pkBytes c M) >>= fun z =>
      pure (cdec (okN key c ∧ dig z = tgtN c))) E) := by
  rw [bind_map_left]
  exact n1_sim_le _ _ _ (fun p E' => n1_tail base pkBytes toMsg mkF key M p (hM p.1) E') E

theorem n1_key (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux)
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (key : PublicKey × SecretKey) (M : List UInt8)
    (hM : ∀ p : PublicKey, (pkBytes p ++ M).length ≤ 135) (E : PermutationEdges KeccakState) :
    pT (sR (rN base pkBytes mkReq toMsg mkF a A key M) E) ≤
      pT (sR (queryPermutation (blk (pkBytes key.1 ++ M)) >>= fun y =>
        postN base mkReq toMsg a A key (dig y) >>= fun c =>
        queryPermutation (xN' pkBytes c M) >>= fun z =>
        pure (cdec (okN key c ∧ dig z = tgtN c))) E) := by
  show pT (sR (keccak256With queryPermutation (pkBytes key.1 ++ M) >>= _) E) ≤ _
  rw [keccak_one' _ _ (hM key.1), bind_map_left]
  refine n1_sim_le _ _ _ (fun y E' => ?_) E
  show pT (sR (base.sign key.2 (mkReq a (toMsg (dig y))) >>= _) E') ≤
    pT (sR ((base.sign key.2 (mkReq a (toMsg (dig y))) >>= _) >>= _) E')
  rw [bind_assoc]
  refine n1_sim_le _ _ _ (fun s E'' => ?_) E'
  rcases s with _ | σ
  · exact n1_pure_false E'' _
  · exact n1_after_sign base pkBytes toMsg mkF A key M (dig y) σ hM E''

theorem nr_le_hide' (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux) (D : ProbComp (List UInt8))
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (n L : ℕ) (hlen : ∀ pk, (pkBytes pk).length = n) (hL : n + L ≤ 135)
    (hD : ∀ M ∈ support D, M.length ≤ L) :
    Pr{let b ← runWithRandomPermutation (nrGame base pkBytes mkReq toMsg mkF a D A)}[b = true] ≤
      Pr{let b ← runWithRandomPermutation (hideGame (preN base) D
          (fun key M => blk (pkBytes key.1 ++ M)) (postN base mkReq toMsg a A) (xN' pkBytes) okN
          tgtN)}[b = true] := by
  have hl : ∀ M ∈ support D, ∀ p : PublicKey, (pkBytes p ++ M).length ≤ 135 := by
    intro M hM p
    rw [List.length_append, hlen]
    have := hD M hM
    omega
  show pT (sR (nrGame base pkBytes mkReq toMsg mkF a D A) []) ≤
    pT (sR ((liftM base.sampleSeed >>= fun seed => base.generateKeys seed) >>= fun key =>
      liftM D >>= fun M => queryPermutation (blk (pkBytes key.1 ++ M)) >>= fun y =>
        postN base mkReq toMsg a A key (dig y) >>= fun c =>
        queryPermutation (xN' pkBytes c M) >>= fun z =>
        pure (cdec (okN key c ∧ dig z = tgtN c))) [])
  rw [n1_game_eq, bind_assoc]
  refine n1_sim_le _ _ _ (fun seed E => ?_) []
  refine n1_sim_le _ _ _ (fun key E' => ?_) E
  exact n1_coins_le D _ _ (fun M hM E'' =>
    n1_key base pkBytes mkReq toMsg mkF a A key M (hl M hM) E'') E'

end Nr

/-! # BUFF non-resignability, piece N4: assembly of `result'` from N1–N3 -/

open OracleComp OracleSpec
open scoped ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

namespace Nr

section Cost
variable {ι : Type} {spec : OracleSpec.{0, 0} ι}

theorem nc_bind {α β : Type} {c : ι → ℕ}
    {oa : OracleComp spec α} {ob : α → OracleComp spec β} {Q₁ Q₂ : ℕ}
    (h₁ : QueryCostAtMost oa c Q₁) (h₂ : ∀ x, QueryCostAtMost (ob x) c Q₂) :
    QueryCostAtMost (oa >>= ob) c (Q₁ + Q₂) :=
  isQueryBound_bind (· + ·) (fun _ _ _ _ h => ⟨by omega, by omega⟩)
    (fun _ _ _ _ h => ⟨by omega, by omega⟩) h₁ h₂

theorem nc_pure {α : Type} {c : ι → ℕ} (x : α) (Q : ℕ) :
    QueryCostAtMost (pure x : OracleComp spec α) c Q := isQueryBound_pure _ _ _ _

theorem nc_mono {α : Type} {c : ι → ℕ}
    {oa : OracleComp spec α} {Q₁ Q₂ : ℕ} (h : QueryCostAtMost oa c Q₁) (hQ : Q₁ ≤ Q₂) :
    QueryCostAtMost oa c Q₂ := by
  have := nc_bind (Q₁ := Q₁) (Q₂ := Q₂ - Q₁) (ob := fun x => (pure x : OracleComp spec α)) h
    (fun x => nc_pure x _)
  rw [bind_pure, show Q₁ + (Q₂ - Q₁) = Q₂ by omega] at this
  exact this

end Cost

/-- Coins lifted into the model cost no permutation calls. -/
theorem nc_coins {α : Type} (oa : ProbComp α) :
    QueryCostAtMost (liftM oa : OracleComp RandomPermutationOracles α) permutationCallCost 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact nc_pure x 0
  | query_bind t k ih =>
    show QueryCostAtMost (liftM (RandomPermutationOracles.query (.inl t)) >>= fun u => liftM (k u))
      permutationCallCost 0
    exact (isQueryBound_query_bind_iff _ _ _ _ _).2 ⟨le_refl _, fun u => ih u⟩

variable {Seed PublicKey SecretKey Req Msg Sig Forgery Aux : Type}

theorem nc_pre (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery) (K : ℕ)
    (hK : ∀ seed, QueryCostAtMost (base.generateKeys seed) permutationCallCost K) :
    QueryCostAtMost (preN base) permutationCallCost K := by
  have := nc_bind (nc_coins base.sampleSeed) hK
  rw [Nat.zero_add] at this
  exact this

theorem nc_post (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg) (a : Aux)
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (S Q : ℕ) (hS : ∀ sk r, QueryCostAtMost (base.sign sk r) permutationCallCost S)
    (hA : ∀ pk s, QueryCostAtMost (A pk s) permutationCallCost Q) (key : PublicKey × SecretKey)
    (d : Digest256) :
    QueryCostAtMost (postN base mkReq toMsg a A key d) permutationCallCost (S + Q) := by
  refine nc_bind (hS _ _) fun s => ?_
  rcases s with _ | σ
  · exact nc_pure _ _
  · show QueryCostAtMost (some <$> A key.1 (σ, d)) permutationCallCost Q
    rw [map_eq_bind_pure_comp]
    have := nc_bind (hA key.1 (σ, d)) fun c => nc_pure (some c) 0
    rw [Nat.add_zero] at this
    exact this

theorem result' (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux) (D : ProbComp (List UInt8))
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (n L k K S V Q : ℕ) (hlen : ∀ pk, (pkBytes pk).length = n)
    (hinj : Function.Injective pkBytes) (hL : n + L ≤ 135)
    (hD : ∀ M ∈ support D, M.length ≤ L) (hk : ∀ M, Pr{let x ← D}[x = M] ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    (hK : ∀ seed, QueryCostAtMost (base.generateKeys seed) permutationCallCost K)
    (hS : ∀ sk r, QueryCostAtMost (base.sign sk r) permutationCallCost S)
    (hV : ∀ pk f, QueryCostAtMost (base.verify pk f) permutationCallCost V)
    (hA : ∀ pk s, QueryCostAtMost (A pk s) permutationCallCost Q)
    (hT : K + Q + S + V + 2 ≤ 2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (nrGame base pkBytes mkReq toMsg mkF a D A)}[b = true] ≤
      ((2 * (K + Q + S + V + 2) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ k + (2 : ℝ≥0∞)⁻¹ ^ 256) := by
  have hlenM : ∀ (p : PublicKey) M, M ∈ support D → (pkBytes p ++ M).length ≤ 135 := by
    intro p M hM
    rw [List.length_append, hlen]
    have := hD M hM
    omega
  have hML : ∀ M, M ∈ support D → M.length ≤ 135 := fun M hM => by
    have := hD M hM
    omega
  clear hV
  refine le_trans (nr_le_hide' base pkBytes mkReq toMsg mkF a D A n L hlen hL hD) ?_
  refine le_trans (hide' (preN base) D (fun key M => blk (pkBytes key.1 ++ M))
    (postN base mkReq toMsg a A) (xN' pkBytes) okN tgtN k K (S + Q) hk ?_ ?_ ?_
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
  · have h1 : ((2 * (K + (S + Q) + 1) : ℕ) : ℝ≥0∞) ≤ ((2 * (K + Q + S + V + 2) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega)
    have h2 : ((2 * (K + (S + Q) + 2) : ℕ) : ℝ≥0∞) ≤ ((2 * (K + Q + S + V + 2) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (by omega)
    exact le_trans (add_le_add (mul_le_mul_left h1 _) (mul_le_mul_left h2 _))
      (le_of_eq (mul_add _ _ _).symm)


end Nr

namespace Nr

/-- **BUFF is non-resignable in leanVM's random-permutation model.** Keys are `n`-byte injective
encodings, messages have at most `L` bytes with `n + L ≤ 135` (one Keccak block), and the message
distribution has min-entropy `k` (no message more likely than `2^-k`). If key generation, the base
signer, the base verifier and the adversary make at most `K`, `S`, `V` and `Q` permutation calls,
the adversary re-signs the hidden message under another key with probability at most
`2T · (2^-k + 2^-256)`, `T = K + Q + S + V + 2`. Nothing is assumed about the base scheme. -/
theorem result {Seed PublicKey SecretKey Req Msg Sig Forgery Aux : Type}
    (base : Scheme Seed PublicKey SecretKey Req (Option Sig) Forgery)
    (pkBytes : PublicKey → List UInt8) (mkReq : Aux → Msg → Req) (toMsg : Digest256 → Msg)
    (mkF : Msg → Sig → Forgery) (a : Aux) (D : ProbComp (List UInt8))
    (A : PublicKey → Sig × Digest256 →
      OracleComp RandomPermutationOracles (PublicKey × (Sig × Digest256)))
    (n L k K S V Q : ℕ) (hlen : ∀ pk, (pkBytes pk).length = n)
    (hinj : Function.Injective pkBytes) (hL : n + L ≤ 135)
    (hD : ∀ M ∈ support D, M.length ≤ L) (hk : ∀ M, Pr{let x ← D}[x = M] ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
    (hK : ∀ seed, QueryCostAtMost (base.generateKeys seed) permutationCallCost K)
    (hS : ∀ sk r, QueryCostAtMost (base.sign sk r) permutationCallCost S)
    (hV : ∀ pk f, QueryCostAtMost (base.verify pk f) permutationCallCost V)
    (hA : ∀ pk s, QueryCostAtMost (A pk s) permutationCallCost Q)
    (hT : K + Q + S + V + 2 ≤ 2 ^ 64) :
    Pr{let b ← runWithRandomPermutation (nrGame base pkBytes mkReq toMsg mkF a D A)}[b = true] ≤
      ((2 * (K + Q + S + V + 2) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ k + (2 : ℝ≥0∞)⁻¹ ^ 256) :=
  result' base pkBytes mkReq toMsg mkF a D A n L k K S V Q hlen hinj hL hD hk hK hS hV hA hT

end Nr

end B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e

namespace B_657d404a17af11ea9d7df5b3fa517b37bf670b06466b68c99d67df09554f54f7
open B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e
-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
/-! Tightness of #1182's BUFF non-resignability bound. #1182 (`Nr.result`) bounds the success
probability of every adversary in its game `Nr.nrGame` by `2T(2^-k + 2^-256)`. Here, for the
witness base scheme `triv` and one-byte keys `kb`, the re-signer `resign S` tests each candidate
message of the list `S` against the digest it is shown and re-signs the first match under the
other key. With `|S| + 1` permutation calls it wins with probability at least
`Pr[M ∈ S] - |S| · 2 · 2^-256`, and the best success probability `best` over adversaries with
that many calls is at most #1182's `2(|S| + 3)(2^-k + 2^-256)`. For messages of mass `2^-k`
the two sides differ by the factor `2(|S| + 3)/|S|` up to the `2^-255` terms. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open OracleComp OracleSpec ENNReal
open Common Common.SufCma LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open B_d4737b8825b553398344a183d13bb1dd84d5a7ebda134a07d62ddc44a5f05c8e

namespace Nrt

/-- The witness base scheme: one fixed honest key `false`; the signer always answers and the
verifier accepts every signature. It makes no permutation call. -/
def triv : Scheme Unit Bool Unit Unit (Option Unit) Unit where
  sampleSeed := pure ()
  generateKeys := fun _ => pure (false, ())
  sign := fun _ _ => pure (some ())
  verify := fun _ _ => pure true
  winningCondition := fun _ _ => true

/-- `2^-k` in `ℝ≥0∞`. -/
noncomputable def pw (k : ℕ) : ℝ≥0∞ := 2⁻¹ ^ k

/-- One-byte encoding of the keys. -/
def kb (b : Bool) : List UInt8 := [if b then 1 else 0]

/-- The first candidate of `S` whose digest in `hs` equals `d` (the empty message if none). -/
def pick (S : List (List UInt8)) (hs : List Digest256) (d : Digest256) : List UInt8 :=
  (((S.zip hs).find? fun p => decide (p.2 = d)).map Prod.fst).getD []

/-- The re-signer. Shown the honest key `pk` and the BUFF signature `(σ, d)`, it hashes
`kb pk ++ m` for each candidate `m` of `S`, takes the first candidate whose digest is `d`, and
returns the other key with the digest of that candidate under it. -/
def resign (S : List (List UInt8)) (pk : Bool) (s : Unit × Digest256) :
    OracleComp RandomPermutationOracles (Bool × (Unit × Digest256)) := do
  let hs ← S.mapM fun m => keccak256With queryPermutation (kb pk ++ m)
  let d' ← keccak256With queryPermutation (kb (!pk) ++ pick S hs s.2)
  return (!pk, ((), d'))

/-- The success probability in #1182's game `Nr.nrGame` for the witness scheme, message
distribution `D` and adversary `A`, run against the lazily sampled random permutation. -/
noncomputable def win (D : ProbComp (List UInt8))
    (A : Bool → Unit × Digest256 → OracleComp RandomPermutationOracles (Bool × (Unit × Digest256))) :
    ℝ≥0∞ :=
  Pr{let b ← runWithRandomPermutation (Nr.nrGame triv kb (fun _ _ => ()) id (fun _ _ => ()) () D A)}[b = true]

/-- The best success probability in #1182's game for the witness scheme over adversaries making
at most `Q` permutation calls on every path. -/
noncomputable def best (D : ProbComp (List UInt8)) (Q : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Bool → Unit × Digest256 → OracleComp RandomPermutationOracles (Bool × (Unit × Digest256)))
    (_ : ∀ pk s, QueryCostAtMost (A pk s) permutationCallCost Q), win D A

end Nrt

namespace Nrt

theorem kc (data : List UInt8) (h : data.length ≤ 135) :
    QueryCostAtMost (keccak256With queryPermutation data) permutationCallCost 1 := by
  rw [Nr.keccak_one' _ _ h, map_eq_bind_pure_comp]
  exact (isQueryBound_query_bind_iff _ _ _ _ _).2 ⟨le_refl _, fun _ => Nr.nc_pure _ _⟩

theorem kb_len (b : Bool) (m : List UInt8) (h : m.length ≤ 134) : (kb b ++ m).length ≤ 135 := by
  rw [List.length_append]; show 1 + m.length ≤ 135; omega

theorem cost (S : List (List UInt8)) (hS : ∀ m ∈ S, m.length ≤ 134) (pk : Bool) (s : Unit × Digest256) :
    QueryCostAtMost (resign S pk s) permutationCallCost (S.length + 1) := by
  have hm : ∀ l : List (List UInt8), (∀ m ∈ l, m.length ≤ 134) →
      QueryCostAtMost (l.mapM fun m => keccak256With queryPermutation (kb pk ++ m))
        permutationCallCost l.length := by
    intro l
    induction l with
    | nil => intro _; exact Nr.nc_pure _ _
    | cons m l ih =>
      intro hl
      rw [List.mapM_cons]
      have := Nr.nc_bind (kc _ (kb_len pk m (hl m List.mem_cons_self))) fun h =>
        Nr.nc_bind (ih fun m' h' => hl m' (List.mem_cons_of_mem _ h')) fun hs => Nr.nc_pure (h :: hs) 0
      rw [Nat.add_zero, Nat.add_comm] at this
      exact this
  have := Nr.nc_bind (hm S hS) fun hs =>
    Nr.nc_bind (kc _ (kb_len (!pk) (pick S hs s.2) ?_)) fun d' => Nr.nc_pure (!pk, ((), d')) 0
  · exact this
  · delta pick
    cases h : List.find? (fun p => decide (p.2 = s.2)) (S.zip hs) with
    | none => exact Nat.zero_le _
    | some p =>
      exact hS _ (List.of_mem_zip (List.mem_of_find?_eq_some h)).1

end Nrt

namespace Nrt

/-- The digests `hs` single out `M` among the candidates `l`: a candidate's digest is `d`
exactly when the candidate is `M` (and the lists have equal length). -/
def good (M : List UInt8) (d : Digest256) : List (List UInt8) → List Digest256 → Prop
  | m :: l, h :: hs => (h = d ↔ m = M) ∧ good M d l hs
  | [], [] => True
  | _, _ => False

theorem pick_cons (m : List UInt8) (l : List (List UInt8)) (h : Digest256) (hs : List Digest256)
    (d : Digest256) : pick (m :: l) (h :: hs) d = if h = d then m else pick l hs d := by
  delta pick
  rw [List.zip_cons_cons, List.find?_cons]
  by_cases hd : h = d <;> simp [hd]

theorem pick_good (M : List UInt8) (d : Digest256) :
    ∀ (l : List (List UInt8)) (hs : List Digest256), good M d l hs → M ∈ l → pick l hs d = M
  | [], [], _, h => absurd h List.not_mem_nil
  | m :: l, h :: hs, ⟨e, g⟩, hM => by
    rw [pick_cons]
    by_cases hd : h = d
    · simp only [hd, ↓reduceIte]; exact e.1 hd
    · simp only [hd, ↓reduceIte]
      have hm : m ≠ M := fun h' => hd (e.2 h')
      exact pick_good M d l hs g ((List.mem_cons.1 hM).resolve_left fun h' => hm h'.symm)

theorem fl_hit (E : PermutationEdges KeccakState) (a b : KeccakState) :
    forwardLookup ((a, b) :: E) a = some b := by
  rw [Nr.n3_fl_cons]; exact ite_eq_left_iff.2 fun h => absurd rfl h

theorem run_qbind {β : Type} (x : KeccakState) (f : KeccakState → Digest256)
    (k : Digest256 → OracleComp RandomPermutationOracles β) (E : PermutationEdges KeccakState) :
    (simulateQ lazyRandomPermutationOracles ((f <$> queryPermutation x) >>= k)).run E =
      (lazyRandomPermutationOracles (Sum.inr (.forward x))).run E >>= fun p =>
        (simulateQ lazyRandomPermutationOracles (k (f p.1))).run p.2 := by
  rw [bind_map_left, simulateQ_bind, StateT.run_bind, Nr.n3_run_qp]
  rfl

theorem blk_ne (a b : Bool) (m m' : List UInt8) (hm : m.length ≤ 134) (hm' : m'.length ≤ 134)
    (h : m ≠ m') : Nr.blk (kb a ++ m) ≠ Nr.blk (kb b ++ m') := fun e => by
  have e2 := Nr.blk_inj' (kb_len a m hm) (kb_len b m' hm') e
  cases a <;> cases b <;> first | exact h (List.append_cancel_left e2) | cases e2

/-- **Candidate tests.** Starting from a table that holds `M`'s edge and none of the other
candidates, the digests of the candidates fail to single out `M` with probability at most
`|l| · 2 · 2^-256`: a candidate other than `M` is a fresh call, whose digest hits `M`'s with
probability at most `2 · 2^-256`. -/
theorem tests_bad (pk : Bool) (M : List UInt8) (hM : M.length ≤ 134) (yM : KeccakState) :
    ∀ (l : List (List UInt8)) (E : PermutationEdges KeccakState), l.Nodup →
    (∀ m ∈ l, m.length ≤ 134) → forwardLookup E (Nr.blk (kb pk ++ M)) = some yM →
    (∀ m ∈ l, m ≠ M → forwardLookup E (Nr.blk (kb pk ++ m)) = none) →
    E.length + l.length ≤ 2 ^ 64 →
    Pr{let z ← (simulateQ lazyRandomPermutationOracles
        (l.mapM fun m => keccak256With queryPermutation (kb pk ++ m))).run E}[
          ¬ good M (Nr.dig yM) l z.1] ≤ l.length * (2 * 2⁻¹ ^ 256) := by
  intro l
  induction l with
  | nil =>
    intro E _ _ _ _ _
    rw [List.mapM_nil, simulateQ_pure, StateT.run_pure]
    simp [good]
  | cons m l ih =>
    intro E hnd hl hE hf hlen
    have hm := hl m List.mem_cons_self
    have hnd' := (List.nodup_cons.1 hnd)
    have hl' : ∀ m' ∈ l, m'.length ≤ 134 := fun m' h' => hl m' (List.mem_cons_of_mem _ h')
    rw [List.mapM_cons, Nr.keccak_one' _ _ (kb_len pk m hm), run_qbind]
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
    by_cases hmM : m = M
    · subst hmM
      rw [Nr.n3_run_fwd_some hE, pure_bind]
      simp only [bind_pure_comp, Functor.map_map, good, true_and]
      refine (ih E hnd'.2 hl' hE (fun m' h' => hf m' (List.mem_cons_of_mem _ h')) (by
        rw [List.length_cons] at hlen; omega)).trans ?_
      rw [List.length_cons, Nat.cast_succ]
      exact mul_le_mul_left le_self_add _
    · rw [Nr.n3_run_fwd_none (hf m List.mem_cons_self hmM), bind_map_left]
      have hE' : E.length ≤ 2 ^ 64 := by rw [List.length_cons] at hlen; omega
      refine (prEvent_bind_le_prEvent_add _ _ (fun y => Nr.dig y = Nr.dig yM) _
        (ε := l.length * (2 * 2⁻¹ ^ 256)) fun y hy => ?_).trans ?_
      · simp only [bind_pure_comp, Functor.map_map, good, hy, hmM, iff_self, true_and]
        refine ih _ hnd'.2 hl' ?_ (fun m' h' hm' => ?_) (by
          simp only [List.length_cons] at hlen ⊢; omega)
        · simp only [Nr.n3_fl_cons, blk_ne pk pk m M hm hM hmM, ↓reduceIte, hE]
        · simp only [Nr.n3_fl_cons, blk_ne pk pk m m' hm (hl' m' h')
            (fun e => hnd'.1 (e ▸ h')), ↓reduceIte, hf m' (List.mem_cons_of_mem _ h') hm']
      · have hd := Nr.n3_dig_hit (E.map Prod.snd) (Nr.dig yM) (by rw [List.length_map]; exact hE')
        refine (add_le_add hd le_rfl).trans (le_of_eq ?_)
        rw [List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]

end Nrt

namespace Nrt

theorem bind_le_bad {α : Type} (mx : ProbComp α) (g : α → ProbComp Prop) (p : α → Prop)
    (h : ∀ a, ¬ p a → prEvent (g a) = 0) : prEvent (mx >>= g) ≤ Pr{let a ← mx}[p a] := by
  have := prEvent_bind_le_prEvent_of_forall_eq_zero mx g p (fun b => b) (by simpa using h)
  simpa using this

theorem pe_zero (mx : ProbComp Prop) (h : ∀ b ∈ support mx, ¬ b) : prEvent mx = 0 := by
  have := prEvent_eq_zero_of_forall_mem_support mx (fun b => b) (fun b hb h' => h b hb h')
  simpa using this

theorem fwd_rec (x : KeccakState) (E : PermutationEdges KeccakState) :
    ∀ z ∈ support ((lazyRandomPermutationOracles (Sum.inr (.forward x))).run E),
      forwardLookup z.2 x = some z.1 := by
  intro z hz
  cases hl : forwardLookup E x with
  | some y =>
    rw [Nr.n3_run_fwd_some hl, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]; exact hl
  | none =>
    rw [Nr.n3_run_fwd_none hl, support_map] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact fl_hit _ _ _

theorem notwin (S : List (List UInt8)) (hS : S.Nodup) (hSL : ∀ m ∈ S, m.length ≤ 134)
    (hT : S.length + 1 ≤ 2 ^ 64) (M : List UInt8) (hM : M.length ≤ 134) (hMS : M ∈ S) :
    Pr{let z ← ((simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation (kb false ++ M))).run [] >>= fun a_1 =>
          (simulateQ lazyRandomPermutationOracles (resign S false ((), a_1.1))).run a_1.2 >>= fun a_2 =>
          (simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation (kb a_2.1.1 ++ M))).run a_2.2 >>= fun a =>
          pure (Nr.cdec (a_2.1.1 ≠ false ∧ a.1 = a_2.1.2.2) && true, a.2))}[¬ z.1 = true] ≤
      S.length * (2 * 2⁻¹ ^ 256) := by
  rw [Nr.keccak_one' _ _ (kb_len false M hM), simulateQ_map, StateT.run_map, Nr.n3_run_qp,
    Nr.n3_run_fwd_none rfl]
  delta resign
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_map_left,
    Functor.map_map, pure_bind, bind_assoc, map_bind]
  refine Nr.n3_bind_le _ _ _ fun y _ => (bind_le_bad _ _ (fun r => ¬ good M (Nr.dig y) S r.1)
    fun r hr => ?_).trans ?_
  · rw [pick_good M (Nr.dig y) S r.1 (not_not.1 hr) hMS]
    rw [Nr.keccak_one' _ _ (kb_len _ M hM)]
    simp only [simulateQ_map, StateT.run_map, Nr.n3_run_qp, bind_map_left]
    refine pe_zero _ fun b hb => ?_
    rw [mem_support_bind_iff] at hb
    obtain ⟨q, hq, hb⟩ := hb
    rw [Nr.n3_run_fwd_some (fwd_rec _ _ q hq), pure_bind, map_pure, support_pure,
      Set.mem_singleton_iff] at hb
    rw [hb, not_not, Bool.and_true, Nr.n3_cdec]
    exact ⟨Bool.noConfusion, rfl⟩
  · exact tests_bad false M hM y S _ hS hSL (fl_hit _ _ _) (fun m hm hmM => by
      simp only [Nr.n3_fl_cons, blk_ne false false M m hM (hSL m hm) (Ne.symm hmM), ↓reduceIte]; rfl)
      (by simp only [List.length_cons, List.length_nil]; omega)

theorem lower (D : ProbComp (List UInt8)) (S : List (List UInt8)) (hS : S.Nodup)
    (hSL : ∀ m ∈ S, m.length ≤ 134) (hD : ∀ M ∈ support D, M.length ≤ 134)
    (hT : S.length + 1 ≤ 2 ^ 64) :
    Pr{let M ← D}[M ∈ S] ≤ win D (resign S) + S.length * (2 * 2⁻¹ ^ 256) := by
  have e1 : runWithRandomPermutation (Nr.nrGame triv kb (fun _ _ => ()) id (fun _ _ => ()) () D
      (resign S)) = Prod.fst <$> (simulateQ lazyRandomPermutationOracles (Nr.nrGame triv kb
        (fun _ _ => ()) id (fun _ _ => ()) () D (resign S))).run [] := rfl
  delta win
  rw [e1, Functor.map_map]
  delta Nr.nrGame
  simp only [triv, simulateQ_bind, StateT.run_bind, Nr.n3_run_liftM, simulateQ_pure, StateT.run_pure,
    pure_bind, bind_map_left, map_bind]
  rw [map_eq_bind_pure_comp]
  refine Nr.n3_bind_add D _ _ _ fun M hM => ?_
  by_cases hMS : M ∈ S
  · simp only [Function.comp_apply, prEvent_pure_prop, hMS, ↓reduceIte]
    have h := notwin S hS hSL hT M (hD M hM) hMS
    rw [prEvent_not_eq_one_sub] at h
    have h2 := tsub_le_iff_left.1 h
    simpa only [map_bind] using h2
  · simp only [Function.comp_apply, prEvent_pure_prop, hMS, ↓reduceIte]
    exact zero_le
end Nrt

namespace Nrt

theorem uses {p : Prop} (_ : p) {q : Prop} (hq : q) : q := hq

/-- **#1182's non-resignability bound is tight up to the factor 2.** In #1182's game for the
witness scheme, with any message distribution `D` and any list `S` of distinct candidate messages:
(1) the re-signer `resign S` makes at most `|S| + 1` permutation calls; (2) it wins with
probability at least `Pr[M ∈ S] - |S| · 2 · 2^-256`; (3) so the best success probability over
adversaries with `|S| + 1` calls is at least that; and (4) if no message has probability above
`2^-k`, that best success probability is at most #1182's `2T(2^-k + 2^-256)` with
`T = |S| + 3`. -/
theorem result (D : ProbComp (List UInt8)) (S : List (List UInt8)) (k : ℕ) (hS : S.Nodup)
    (hSL : ∀ m ∈ S, m.length ≤ 134) (hD : ∀ M ∈ support D, M.length ≤ 134)
    (hk : ∀ M, Pr{let x ← D}[x = M] ≤ pw k) (hT : S.length + 3 ≤ 2 ^ 64) :
    (∀ pk s, QueryCostAtMost (resign S pk s) permutationCallCost (S.length + 1)) ∧
    Pr{let M ← D}[M ∈ S] ≤ win D (resign S) + S.length * (2 * pw 256) ∧
    win D (resign S) ≤ best D (S.length + 1) ∧
    best D (S.length + 1) ≤ 2 * (S.length + 3 : ℕ) * (pw k + pw 256) := by
  refine uses @Nr.result ⟨cost S hSL, lower D S hS hSL hD (by omega),
    le_iSup₂ (f := fun A (_ : ∀ pk s, QueryCostAtMost (A pk s) permutationCallCost (S.length + 1)) =>
      win D A) (resign S) (cost S hSL), iSup₂_le fun A hA => ?_⟩
  have h := Nr.result triv kb (fun _ _ => ()) id (fun _ _ => ()) () D A 1 134 k 0 0 0 (S.length + 1)
    (fun _ => rfl) (fun a b h => by cases a <;> cases b <;> first | rfl | cases h) (by omega) hD hk
    (fun _ => Nr.nc_pure _ _) (fun _ _ => Nr.nc_pure _ _) (fun _ _ => Nr.nc_pure _ _) hA (by omega)
  refine h.trans (le_of_eq ?_)
  congr 1
  push_cast; ring

end Nrt

end B_657d404a17af11ea9d7df5b3fa517b37bf670b06466b68c99d67df09554f54f7

