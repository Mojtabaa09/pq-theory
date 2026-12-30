module

public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Execution.Proofs.Evm.Call.MemoryPaid
public import EthLib.Execution.Proofs.Evm.Gas.Memory
public import EthLib.Execution.Proofs.Evm.Gas.MemoryBound
public import EthLib.Execution.Proofs.Evm.Logic.Callee
public import EthLib.Execution.Proofs.Evm.Logic.Region
public import EthLib.Execution.Proofs.Evm.Logic.Stack
public import EthLib.Execution.Proofs.Transactions.Depth
public import EthLib.Execution.Proofs.Transactions.MemoryBound

/-!
# Proofs: the least memory bound of a frame, from the full price of memory

At every fork, a frame of a transaction whose message gets at most `G`
execution gas steps with at most `32 * w` bytes of memory, where `w` is the
largest number of words whose full memory price `3 * w + w * w / 512`, linear
part included, is at most `G`.  One more word costs more than `G`, so no
smaller bound of this form holds; this closes the gap that
`processTransactionWith_inv_of_gas_le_memory` leaves, whose bound
`32 * Nat.sqrt (512 * G)` drops the linear part of the price and is not the
least one.

The bound is attained on an explicit infinite family: for every
`2048 ≤ w` with `32 * (w - 1) < 2 ^ 256`, at gas `3 * w + w * w / 512 + 8`
— where `w` is still the largest number of words whose price fits — the
frame of `PUSH0 PUSH32 (32 * (w - 1)) MSTORE STOP` stops cleanly with
exactly `32 * w` bytes of memory.  The 8 gas past the price pays the four
opcodes; below `w = 2048` that overhead can cross into the next word, and
past `32 * (w - 1) ≥ 2 ^ 256` the offset no longer fits in a word, so no
attainment at every `G` is claimed.
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)

variable {σ : Type}

/-- A frame of `PUSH0 PUSH32 word MSTORE STOP` stops cleanly with memory up
to the word it writes.  The last step uses the instruction of `STOP`, since
the rule of `STOP` drops the memory.  This is `runFrame_mstore_stop` of
`Proofs/Transactions/MemoryBound.lean`, which is private there, with the
offset pushed in 32 bytes so that every word can be the offset. -/
private theorem runFrame_mstore32_stop {fork : Fork}
    -- The fork is Shapella or later, so `PUSH0` is an opcode.
    (hfork : .shapella ≤ fork)
    -- The message runs the code `code`.
    (message : Message fork) {code : ByteArray} (hcode : message.code = code)
    -- The code has 36 bytes.
    (hsize : code.size = 36)
    -- Byte 0 is `PUSH0` and byte 1 is `PUSH32`.
    (push0Byte : code[0] = 0x5f) (push32Byte : code[1] = 0x7f)
    -- Byte 34 is `MSTORE` and byte 35 is `STOP`.
    (mstoreByte : code[34] = 0x52) (stopByte : code[35] = 0x00)
    -- The 32 bytes after `PUSH32` hold the offset `word`.
    {word : U256} (pushed : Evm.pushData code 1 32 = word)
    -- The growth of empty memory to cover the 32 bytes at `word` costs `price`.
    {price size : Nat} (cost : (extendMemory (ByteArray.empty).size [(word, 32)]).cost = price)
    -- The end of that word, rounded up to a multiple of 32, is `size`.
    (rounded : ceil32 (word.toNat + 32) = size)
    -- The message has the price and 8 gas for the four opcodes.
    (enough : price + 8 ≤ message.gas)
    -- The state, the substate, the step bound and the runner of child frames.
    (state : State.TransactionState) (substate : Substate) (bound : Nat)
    (runChild : MessageRunner fork Nat bound)
    -- The gas that the frame starts with is within the step bound.
    (within : GasMeter.gasHeld
      (startFrame message state substate (GasMeter.start message.gas message.reservoir)).gas ≤
        bound) :
    -- The frame stops without error, with `size` bytes of memory.
    ∃ after, runFrame (step fork) (step_decreases fork) bound runChild
        (startFrame message state substate (GasMeter.start message.gas message.reservoir))
        within = .ok after ∧
      after.running = false ∧ after.error = none ∧ after.memory.size = size := by
  have reach : Evm.Logic.Hoare fork
      (Evm.Logic.At code message 0 [] .empty message.gas state substate .empty)
      fun evm => evm.running = false ∧ evm.error = none ∧ evm.memory.size = size := by
    refine Evm.Logic.Triple.seq (Evm.Logic.push0 hfork (by omega) push0Byte (by omega)
      (by decide)) ?_
    refine Evm.Logic.Triple.seq (Evm.Logic.push (n := 32) (word := word) (by decide) (by omega)
      push32Byte (by rfl) pushed (by omega) (by decide)) ?_
    refine Evm.Logic.Triple.seq (Evm.Logic.mstore (by show 34 < _; omega) mstoreByte
      (by rw [cost]; omega)) ?_
    -- The `STOP` rule at pc 35, stated apart: the pc the sequence reaches,
    -- `0 + 1 + (1 + ↑32) + 1`, does not unify with 35 in `At.rule`, so the
    -- consequence rule below converts the precondition instead.
    have stop : Evm.Logic.Hoare fork
        (Evm.Logic.At code message 35 []
          (memoryWrite (memoryExtend ByteArray.empty
            (extendMemory ByteArray.empty.size [(word, 32)]).expandBy)
            word.toNat (wordBytes 0))
          (message.gas - 2 - 3 -
            (3 + (extendMemory ByteArray.empty.size [(word, 32)]).cost))
          state substate ByteArray.empty)
        fun evm => evm.running = false ∧ evm.error = none ∧
          evm.memory.size = size := by
      refine Evm.Logic.At.rule (byte := 0x00) (op := .stop) (run := stopStep)
        (by show 35 < _; omega) stopByte
        (Evm.Logic.ofByte_of_decode (op := .stop) rfl (Fork.frontier_le _)) rfl
        (fun _ => rfl) ?_
      rintro evm ⟨-, -, -, -, -, written, -, -, noError, -, -, -, -⟩
      refine ⟨_, stopStep_eq evm, rfl, noError, ?_⟩
      show evm.memory.size = _
      -- The growth reaches `size`, and the word of 32 bytes ends within it.
      have grown : (memoryExtend .empty (extendMemory (ByteArray.empty).size
          [(word, 32)]).expandBy).size = size := by
        rw [Evm.Logic.size_memoryExtend_extendMemory rfl (by decide)]
        show max 0 (ceil32 (word.toNat + 32)) = size
        omega
      have wordSize : (wordBytes 0).size = 32 := by decide +kernel
      have fits : word.toNat + 32 ≤ size := rounded ▸ le_ceil32 _
      rw [written, size_memoryWrite (by rw [grown, wordSize]; exact fits), grown]
    refine Evm.Logic.Triple.consequence stop ?_ (fun _ h => h)
    rintro evm ⟨hcode', hvalid, hmessage, hpc, hstack, hmemory, hgas, hrunning,
      herror, houtput, hstate, hsubstate, hreturn⟩
    exact ⟨hcode', hvalid, hmessage, by omega, hstack, hmemory, hgas, hrunning,
      herror, houtput, hstate, hsubstate, hreturn⟩
  obtain ⟨after, reaches, stopped, rest⟩ :=
    reach _ (Evm.Logic.at_startFrame hcode state substate)
  exact ⟨after, Evm.Logic.runFrame_of_reaches reaches stopped within, stopped, rest⟩

/-- At every fork, a run keeps an invariant that steps keep with memory of at
most `32 * w` bytes, where `w` is the largest number of words whose full
memory price `3 * w + w * w / 512` is at most the execution gas `G` of the
message.  A charge for a range past `32 * w` bytes halts out of gas.

And the bound is attained: for every `2048 ≤ w` whose last word starts
below `2 ^ 256`, at gas `3 * w + w * w / 512 + 8`, where `w` is still the
largest number of words whose price fits, a frame of
`PUSH0 PUSH32 (32 * (w - 1)) MSTORE STOP` stops cleanly with exactly
`32 * w` bytes of memory. -/
theorem processTransactionWith_inv_of_gas_le_least_memory {fork : Fork} {G : Nat} :
    (∃ w : Nat,
      -- The full price of `w` words fits in `G`, and one more word does not.
      3 * w + w * w / 512 ≤ G ∧ G < 3 * (w + 1) + (w + 1) * (w + 1) / 512 ∧
      -- The invariant form of the bound, at `processTransactionWith`.
      ∀ (inv : σ → Prop)
        (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
        (_keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
          (evm : Evm fork Meter) result s, evm.memory.size ≤ 32 * w →
          (∀ cost ranges r, r ∈ ranges → r.2 ≠ 0 →
            32 * w < r.1.toNat + r.2.toNat →
            chargeGasAndMemory evm cost ranges = .error .outOfGas) →
          inv s → inv (f (.step evm result) s))
        (_ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s,
          inv s → inv (f (.ended child) s))
        (env : BlockEnvironment fork) (block : BlockState) (included : Included)
        (tx : Transaction) (precompiles : Address → Option Address)
        (lifted : LiftedRules) (authorize : Nat → σ → σ)
        (_authorizes : ∀ refund s, inv s → inv (authorize refund s))
        (_gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
        {s : σ} (_start : inv s) {r : TransactionOutput × σ}
        (_run : processTransactionWith (M := StateT σ (Except EvmError))
          (fun event => modify (f event)) env block included tx precompiles lifted
          (fun refund => modify (authorize refund)) s = .ok r),
        inv r.2) ∧
    -- Attainment on the explicit family: the fork is Shapella or later, so
    -- `PUSH0` is an opcode, and `w` is large enough that the 8 gas of opcode
    -- overhead past the price of `w` words does not reach the price of
    -- `w + 1` words, and small enough that the last word starts in a word.
    (.shapella ≤ fork → ∀ w : Nat, 2048 ≤ w → 32 * (w - 1) < 2 ^ 256 →
      -- At this gas, `w` is the largest number of words whose price fits.
      3 * w + w * w / 512 ≤ 3 * w + w * w / 512 + 8 ∧
        3 * w + w * w / 512 + 8 < 3 * (w + 1) + (w + 1) * (w + 1) / 512 ∧
      ∀ (message : Message fork),
        -- The code is `PUSH0 PUSH32 (32 * (w - 1)) MSTORE STOP`.
        message.code = ⟨([0x5f, 0x7f] ++
          (EthLib.Base.ByteOrder.toBE 32 (32 * (w - 1))).toList ++ [0x52, 0x00]).toArray⟩ →
        -- The message has the price of `w` words and 8 gas for the opcodes.
        message.gas = 3 * w + w * w / 512 + 8 →
        ∀ (state : State.TransactionState) (substate : Substate) (bound : Nat)
          (runChild : MessageRunner fork Nat bound)
          (within : GasMeter.gasHeld
            (startFrame message state substate
              (GasMeter.start message.gas message.reservoir)).gas ≤ bound),
          -- The frame stops without error, with exactly `32 * w` bytes.
          ∃ after, runFrame (step fork) (step_decreases fork) bound runChild
              (startFrame message state substate
                (GasMeter.start message.gas message.reservoir)) within = .ok after ∧
            after.running = false ∧ after.error = none ∧
            after.memory.size = 32 * w) := by
  constructor
  · -- Some number of words costs more than `G`: `G` words already do, by the
    -- linear part alone.  Induction down from that number gives the largest
    -- number of words whose price fits, with no least-number import.
    have key : ∀ n : Nat, G < 3 * (n + 1) + (n + 1) * (n + 1) / 512 →
        ∃ w : Nat, 3 * w + w * w / 512 ≤ G ∧
          G < 3 * (w + 1) + (w + 1) * (w + 1) / 512 := by
      intro n
      induction n with
      | zero => intro h; exact ⟨0, Nat.zero_le _, h⟩
      | succ n ih =>
        intro h
        rcases Nat.lt_or_ge G (3 * (n + 1) + (n + 1) * (n + 1) / 512) with hlt | hge
        · exact ih hlt
        · exact ⟨n + 1, hge, h⟩
    obtain ⟨w, hle, hnext⟩ := key G
      (Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right _ _))
    -- One byte past `32 * w` is one more word, so it costs more than `G`.
    have hmore : G < memoryGasCost (32 * w + 1) := by
      rw [memoryGasCost_eq]
      have hwc : wordCount (32 * w + 1) = w + 1 := by
        rw [wordCount_eq]
        omega
      rw [hwc]
      exact hnext
    refine ⟨w, hle, hnext, ?_⟩
    intro inv f keeps ends env block included tx precompiles lifted authorize
      authorizes gas s start r run
    exact processTransactionWith_inv_of_gas_le inv f
      (fun evm result s held start => keeps evm result s
        -- The price of the memory of the frame is at most its potential, which
        -- is at most `G`, and one byte past the bound costs more than `G`.
        (size_le_of_memoryGasCost_le_of_lt hmore
          (Nat.le_trans (memoryGasCost_le_framePotential evm) held))
        -- A range past the bound costs more than the potential of the frame.
        (fun cost ranges r hr hne past =>
          chargeGasAndMemory_eq_error hr hne (by
            have hcost : memoryGasCost (32 * w + 1) ≤
                memoryGasCost (r.1.toNat + r.2.toNat) :=
              memoryGasCost_mono past
            unfold framePotential at held
            omega))
        start)
      ends env block included tx precompiles lifted authorize authorizes gas start run
  · intro hfork w hw hfit
    -- The price of one more word is more than 8 past the price of `w`
    -- words: the square grows by `2 * w + 1 ≥ 4097 > 6 * 512`.
    have hsquare : (w + 1) * (w + 1) = w * w + (2 * w + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    have hdivmod := Nat.div_add_mod (w * w) 512
    have hmod := Nat.mod_lt (w * w) (by decide : 0 < 512)
    have hdivmod' := Nat.div_add_mod ((w + 1) * (w + 1)) 512
    have hmod' := Nat.mod_lt ((w + 1) * (w + 1)) (by decide : 0 < 512)
    refine ⟨by omega, by omega, ?_⟩
    intro message hcode hgas state substate bound runChild within
    -- The offset of the last word, as a word and as a number.
    obtain ⟨offset, hoffset⟩ : ∃ o : U256, o = BitVec.ofNat 256 (32 * (w - 1)) :=
      ⟨_, rfl⟩
    have hoffNat : offset.toNat = 32 * (w - 1) := by
      rw [hoffset, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
    have hend : offset.toNat + 32 = 32 * w := by omega
    -- The code, byte by byte.
    have hlen : (EthLib.Base.ByteOrder.toBE 32 (32 * (w - 1))).toList.length = 32 :=
      EthLib.Base.ByteOrder.length_toList_toBE 32 _
    have hsize : message.code.size = 36 := by
      rw [hcode]
      simp [ByteArray.size, hlen]
    have hbyte : ∀ i : Nat, ∀ hi : i < 36,
        message.code[i]'(by rw [hsize]; exact hi) =
          ([0x5f, 0x7f] ++ (EthLib.Base.ByteOrder.toBE 32 (32 * (w - 1))).toList ++
            [0x52, 0x00])[i]'(by simp [hlen]; exact hi) := by
      intro i hi
      simp [hcode]
    -- The 32 bytes after `PUSH32` read back as the offset.
    have hpushed : Evm.pushData message.code 1 32 = offset := by
      have hpow : (256 : Nat) ^ 32 = 2 ^ 256 := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
      simp only [Evm.pushData, hoffset]
      rw [hcode, bufferRead_of_le (by simp [hlen])]
      have hdrop : (([0x5f, 0x7f] ++
            (EthLib.Base.ByteOrder.toBE 32 (32 * (w - 1))).toList ++
            [0x52, 0x00]).drop 2).take 32 =
          (EthLib.Base.ByteOrder.toBE 32 (32 * (w - 1))).toList := by
        simp [hlen]
      rw [hdrop, EthLib.Base.ByteOrder.ofBE_toBE_of_lt (by omega : 32 * (w - 1) < 256 ^ 32)]
    -- Growing empty memory to `32 * w` bytes costs the price of `w` words.
    have hcost : (extendMemory (ByteArray.empty).size [(offset, 32)]).cost =
        3 * w + w * w / 512 := by
      have hgrow := Evm.Logic.extendMemory_of_lt (size := 0) (start := offset)
        (length := 32) rfl (by decide) (by simp [hoffNat])
      rw [show (ByteArray.empty).size = 0 from rfl, hgrow]
      dsimp only
      have hceil : ceil32 (offset.toNat + (32 : U256).toNat) = 32 * w := by
        have h32 : (32 : U256).toNat = 32 := by decide
        rw [h32, hend, ceil32_of_mod (by omega)]
      rw [hceil, memoryGasCost_eq]
      have hwc : wordCount (32 * w) = w := by
        rw [wordCount_eq]
        omega
      rw [hwc]
      simp [memoryGasCost_eq, wordCount_eq]
    have hrounded : ceil32 (offset.toNat + 32) = 32 * w := by
      rw [hend, ceil32_of_mod (by omega)]
    exact runFrame_mstore32_stop hfork message rfl hsize
      (by rw [hbyte 0 (by omega)]; rfl) (by rw [hbyte 1 (by omega)]; rfl)
      (by rw [hbyte 34 (by omega)]; simp [hlen]) (by rw [hbyte 35 (by omega)]; simp [hlen])
      hpushed hcost hrounded (by omega) state substate bound runChild within

end EthLib.Execution.Transactions
