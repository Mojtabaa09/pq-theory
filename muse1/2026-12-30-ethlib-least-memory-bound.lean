module

public import EthLib.Execution.Proofs.Evm.Call.MemoryPaid
public import EthLib.Execution.Proofs.Evm.Gas.Memory
public import EthLib.Execution.Proofs.Evm.Gas.MemoryBound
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
-/

@[expose] public section

namespace EthLib.Execution.Transactions

open EthLib.Base
open EthLib.Execution.Evm
open EthLib.Execution.State (BlockState)

variable {σ : Type}

/-- At every fork, a run keeps an invariant that steps keep with memory of at
most `32 * w` bytes, where `w` is the largest number of words whose full
memory price `3 * w + w * w / 512` is at most the execution gas `G` of the
message.  A charge for a range past `32 * w` bytes halts out of gas. -/
theorem processTransactionWith_inv_of_gas_le_least_memory {fork : Fork} {G : Nat} :
    ∃ w : Nat,
      -- The full price of `w` words fits in `G`, and one more word does not.
      3 * w + w * w / 512 ≤ G ∧ G < 3 * (w + 1) + (w + 1) * (w + 1) / 512 ∧
      -- The invariant form of the bound, at `processTransactionWith`.
      ∀ (inv : σ → Prop)
        (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
        (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter]
          (evm : Evm fork Meter) result s, evm.memory.size ≤ 32 * w →
          (∀ cost ranges r, r ∈ ranges → r.2 ≠ 0 →
            32 * w < r.1.toNat + r.2.toNat →
            chargeGasAndMemory evm cost ranges = .error .outOfGas) →
          inv s → inv (f (.step evm result) s))
        (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s,
          inv s → inv (f (.ended child) s))
        (env : BlockEnvironment fork) (block : BlockState) (included : Included)
        (tx : Transaction) (precompiles : Address → Option Address)
        (lifted : LiftedRules) (authorize : Nat → σ → σ)
        (authorizes : ∀ refund s, inv s → inv (authorize refund s))
        (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
        {s : σ} (start : inv s) {r : TransactionOutput × σ}
        (run : processTransactionWith (M := StateT σ (Except EvmError))
          (fun event => modify (f event)) env block included tx precompiles lifted
          (fun refund => modify (authorize refund)) s = .ok r),
        inv r.2 := by
  -- Some number of words costs more than `G`: `G` words already do, by the
  -- linear part alone.  Take the least such number, less one.
  have hex : ∃ w : Nat, G < 3 * (w + 1) + (w + 1) * (w + 1) / 512 :=
    ⟨G, Nat.lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)⟩
  have hnext : G < 3 * (Nat.find hex + 1) + (Nat.find hex + 1) * (Nat.find hex + 1) / 512 :=
    Nat.find_spec hex
  have hle : 3 * Nat.find hex + Nat.find hex * Nat.find hex / 512 ≤ G := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]
      simp
    · have hmin := Nat.find_min' hex (m := Nat.find hex - 1) (by omega)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact Nat.le_of_not_lt hmin
  -- One byte past `32 * w` is one more word, so it costs more than `G`.
  have hmore : G < memoryGasCost (32 * Nat.find hex + 1) := by
    rw [memoryGasCost_eq]
    have hwc : wordCount (32 * Nat.find hex + 1) = Nat.find hex + 1 := by
      rw [wordCount_eq]
      omega
    rw [hwc]
    exact hnext
  refine ⟨Nat.find hex, hle, hnext, ?_⟩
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
          have hcost : memoryGasCost (32 * Nat.find hex + 1) ≤
              memoryGasCost (r.1.toNat + r.2.toNat) :=
            memoryGasCost_mono past
          unfold framePotential at held
          omega))
      start)
    ends env block included tx precompiles lifted authorize authorizes gas start run

end EthLib.Execution.Transactions
