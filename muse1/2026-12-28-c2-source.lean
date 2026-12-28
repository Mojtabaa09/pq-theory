module

public import EthLib.Execution.Proofs.Transactions.Depth

@[expose] public section

namespace C2Bundle

open EthLib.Base
open EthLib.Execution
open EthLib.Execution.Evm
open EthLib.Execution.Transactions
open EthLib.Execution.Evm.GasCosts
open EthLib.Execution.State (BlockState)

variable {fork : Fork} {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] {σ : Type}


private theorem maxMessageCallGas_add_le {x cost held stipend : Nat} (le : x + cost ≤ held)
    (base : 100 ≤ cost) (stip : stipend = 0 ∨ stipend = CALL_STIPEND ∧ 9100 ≤ cost) :
    100 ≤ held ∧ maxMessageCallGas x + stipend ≤ maxMessageCallGas (held - 100) := by
  unfold maxMessageCallGas CALL_STIPEND at *
  omega

private theorem payCall_subCall_le
    -- The fork is Tangerine Whistle or later.
    (hfork : fork ≥ .tangerineWhistle)
    -- A charge of execution gas that succeeds is at most the execution gas left of the meter.
    (charge : ∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
      amount ≤ GasMeter.gasLeft meter)
    -- The kind of call, its operands, its prices, the new account gas and the gas it passes on.
    {kind : CallKind} {call : CallOperands} {memoryCost extraGas newAccount subCall : Nat}
    -- The frame before and after the payment.
    {evm after : Evm fork Meter}
    -- Paying the call passes on `subCall` and leaves the frame `after`.
    (h : payCall kind call memoryCost extraGas newAccount evm = .ok (subCall, after)) :
    -- Some amount `x` plus the extra price is at most the execution gas the frame holds.
    ∃ x, x + extraGas ≤ GasMeter.gasHeld evm.gas ∧
      -- The gas passed on is at most all but one 64th of `x`, plus the stipend when value moves.
      subCall ≤ maxMessageCallGas x + if call.value = 0 then 0 else CALL_STIPEND := by
  rcases payCall_steps h with ⟨-, e1, e2, h1, h2, -, rfl⟩ | ⟨-, h1, rfl⟩
  · have paid := (chargeGas_pays h1).trans (chargeStateGas_pays h2)
    have := paid.gasHeld
    have := LawfulGasMeter.gasLeft_le_gasHeld e2.gas
    refine ⟨GasMeter.gasLeft e2.gas, by omega, ?_⟩
    rw [messageCallGas_of_le hfork (Nat.zero_le _)]
    dsimp only
    have := Nat.min_le_right call.gas.toNat (maxMessageCallGas (GasMeter.gasLeft e2.gas - 0 - 0))
    simp only [Nat.sub_zero] at this ⊢
    omega
  · have le := le_gasLeft_of_chargeGas charge h1
    have := LawfulGasMeter.gasLeft_le_gasHeld evm.gas
    have enough : extraGas + memoryCost ≤ GasMeter.gasLeft evm.gas := by
      have : extraGas ≤ (messageCallGas fork call.value call.gas.toNat (GasMeter.gasLeft evm.gas)
          memoryCost extraGas).cost := extraGas_le_cost
      omega
    refine ⟨GasMeter.gasLeft evm.gas - memoryCost - extraGas, by omega, ?_⟩
    rw [messageCallGas_of_le hfork enough]
    dsimp only
    have := Nat.min_le_right call.gas.toNat
      (maxMessageCallGas (GasMeter.gasLeft evm.gas - memoryCost - extraGas))
    omega

omit [LawfulGasMeter Meter] in
private theorem finishCall_child_gas {kind : CallKind} {call : CallOperands} {callee : Callee}
    {subCall newAccount expandBy : Nat} {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : finishCall kind call callee subCall newAccount expandBy evm =
      .ok (.child caller message resume)) : message.gas = subCall := by
  unfold finishCall finishCallUsing at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · obtain ⟨_, -, hc⟩ := EthLib.Base.map_ok_iff.mp h; cases hc
  · unfold genericCall at h
    split at h
    · obtain ⟨_, -, hc⟩ := EthLib.Base.map_ok_iff.mp h; cases hc
    · cases h; rfl

private theorem callExtraGas_ge (hfork : .tangerineWhistle ≤ fork) {kind : CallKind}
    {state : State.TransactionState} {call : CallOperands} {cold : Bool} {callee : Callee} :
    100 ≤ callExtraGas fork kind state call cold callee ∧
      (call.value ≠ 0 → 9100 ≤ callExtraGas fork kind state call cold callee) := by
  have base : 100 ≤ callBaseCost fork cold := by
    unfold callBaseCost accountAccessCost
    by_cases hb : fork ≥ .berlin
    · simp only [ge_iff_le, hb, ite_true]
      split
      · dsimp only [gasSchedule]
        repeat' split
        all_goals decide
      · decide
    · simp only [ge_iff_le, hb, ite_false, hfork, ite_true]
      decide
  have value : call.value ≠ 0 → 9000 ≤ callValueCost fork call.value := by
    intro hv
    unfold callValueCost
    simp only [hv, ite_false]
    split <;> decide
  unfold callExtraGas
  exact ⟨by omega, fun hv => by have := value hv; omega⟩

private theorem callStep_child_gas
    -- The fork is Berlin or later.
    (hfork : .tangerineWhistle ≤ fork)
    -- A charge of execution gas that succeeds is at most the execution gas left of the meter.
    (charge : ∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
      amount ≤ GasMeter.gasLeft meter)
    -- The kind of call, the frame, the caller after the step and the message it sends.
    {kind : CallKind} {evm caller : Evm fork Meter} {message : Message fork}
    -- The step that resumes the caller once the message ends.
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The call step of the frame sends the message `message`.
    (h : callStep kind evm = .ok (.child caller message resume)) :
    -- The frame holds at least 100 execution gas.
    100 ≤ GasMeter.gasHeld evm.gas ∧
      -- The message gets at most all but one 64th of what is left after 100 of that gas.
      message.gas ≤ maxMessageCallGas (GasMeter.gasHeld evm.gas - 100) := by
  rw [callStep_eq] at h
  obtain ⟨⟨call, e1⟩, h1, h⟩ := EthLib.Base.bind_ok_iff.mp h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rcases hacc : accessAddress e1 call.address with ⟨cold, e2⟩
  have p2 : Pays 0 e1 e2 := by
    have := accessAddress_pays e1 call.address
    rwa [hacc] at this
  rw [hacc] at h
  dsimp only at h
  obtain ⟨_, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  · obtain ⟨⟨callee, e3⟩, h3, h⟩ := EthLib.Base.bind_ok_iff.mp h
    rcases keepReads_eq_ok h with h | ⟨_, hc⟩
    · obtain ⟨⟨subCall, e4⟩, h4, h⟩ := EthLib.Base.bind_ok_iff.mp h
      dsimp only at h4
      have paid := (((popCallOperands_pays h1).trans p2).trans
        (recordAccountRead_pays _ call.address)).trans (accessDelegation_pays h3)
      have := paid.gasHeld
      rw [finishCall_child_gas h]
      obtain ⟨x, hx, hs⟩ :=
        payCall_subCall_le hfork
          charge h4
      obtain ⟨base, value⟩ := callExtraGas_ge hfork (kind := kind) (state := e3.state)
        (call := call) (cold := cold) (callee := callee)
      have bound := maxMessageCallGas_add_le (x := x) (held := GasMeter.gasHeld evm.gas)
        (stipend := if call.value = 0 then 0 else CALL_STIPEND) (by omega) base (by
          by_cases hv : call.value = 0
          · simp [hv]
          · exact .inr ⟨ite_eq_right_of_eq_false _ _ (eq_false hv), value hv⟩)
      exact ⟨bound.1, by omega⟩
    · cases hc
  · cases hc

private theorem createStep_child_gas (hfork : .tangerineWhistle ≤ fork) {create2 : Bool}
    {evm caller : Evm fork Meter} {message : Message fork}
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    (h : createStep create2 evm = .ok (.child caller message resume)) :
    100 ≤ GasMeter.gasHeld evm.gas ∧
      message.gas ≤ maxMessageCallGas (GasMeter.gasHeld evm.gas - 100) := by
  obtain ⟨_, _, _, _, _, _, _, _, e5, _, h1, h2, h3, h4, h5, h⟩ := createStepUsing_steps h
  have paid := (((((popWord_pays h1).trans (popWord_pays h2)).trans (popWord_pays h3)).trans
    (popSalt_pays h4)).trans (chargeGasAndMemory_pays h5)).mono (m := createBaseCost fork)
    (by omega)
  have base : 100 ≤ createBaseCost fork := by
    unfold createBaseCost
    dsimp only [gasSchedule]
    repeat' split
    all_goals decide
  replace h := (genericCreateUsing_eq_ok h).2.2
  unfold launchCreateUsing at h
  dsimp only at h
  have start : Pays (createBaseCost fork) evm
      (recordAccountRead { e5 with returnData := .empty } e5.message.currentTarget) :=
    paid.congr rfl rfl
  split at h
  · obtain ⟨_, -, hc⟩ := EthLib.Base.map_ok_iff.mp h; cases hc
  obtain ⟨address, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
  rcases keepReads_eq_ok h with h | ⟨_, hc⟩
  · obtain ⟨e6, h6, h⟩ := EthLib.Base.bind_ok_iff.mp h
    obtain ⟨e7, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    obtain ⟨state, -, h⟩ := EthLib.Base.bind_ok_iff.mp h
    have access := (accessAddress_pays
      (recordAccountRead { e5 with returnData := .empty } e5.message.currentTarget)
      address).trans (recordAccountRead_pays _ address)
    have p6 := ((start.trans access).trans (chargeStateGas_pays h6)).gasHeld
    have := LawfulGasMeter.gasLeft_le_gasHeld e6.gas
    split at h
    · cases h
      have bound := maxMessageCallGas_add_le (x := GasMeter.gasLeft e6.gas)
        (held := GasMeter.gasHeld evm.gas) (stipend := 0) (by omega) base (.inl rfl)
      refine ⟨bound.1, ?_⟩
      show createMessageGas fork (GasMeter.gasLeft e6.gas) ≤ _
      have tw : fork ≥ .tangerineWhistle := hfork
      simp only [createMessageGas, tw, ite_true]
      omega
    · obtain ⟨_, -, hc⟩ := EthLib.Base.bind_ok_iff.mp h; cases hc
  · cases hc

private theorem gas_le_of_step_eq_child_tw
    -- The fork is Tangerine Whistle or later.
    (hfork : .tangerineWhistle ≤ fork)
    -- The meter charges execution gas only within the execution gas left, as each meter does.
    (charge : ∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
      amount ≤ GasMeter.gasLeft meter)
    -- The frame, the caller after the step and the message it sends.
    {evm caller : Evm fork Meter} {message : Message fork}
    -- The step that resumes the caller once the message ends.
    {resume : Evm fork Meter → Except EvmError (Evm fork Meter)}
    -- The step of the frame sends the message `message`.
    (h : step fork evm = .ok (.child caller message resume)) :
    -- The frame holds at least 100 execution gas.
    100 ≤ GasMeter.gasHeld evm.gas ∧
      -- The message gets at most all but one 64th of what is left after 100 of the gas it holds.
      message.gas ≤ maxMessageCallGas (GasMeter.gasHeld evm.gas - 100) := by
  rcases step_eq_child_cases h with ⟨_, h⟩ | ⟨_, h⟩
  · exact callStep_child_gas hfork charge h
  · exact createStep_child_gas hfork h

omit [LawfulGasMeter Meter] in
private theorem depth_prepareFirstFrame {fork : Fork} {chainId : Nat} {message : Message fork}
    {state : State.TransactionState} {substate : Substate} {auths : List Authorization}
    {paid : Std.ExtTreeSet Address} {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.message.depth = message.depth := by
  cases htarget : message.target with
  | none =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_create_steps htarget h
    rfl
  | some _ =>
    obtain ⟨run, rfl⟩ := prepareFirstFrame_call_steps htarget h
    -- With or without a delegate, the frame keeps the depth of the message.
    exact run.result_of (fun _ => rfl) fun _ _ _ => rfl

omit [LawfulGasMeter Meter] in
private theorem gas_le_prepareFirstFrame [LawfulGasMeter Meter] {fork : Fork}
    (commit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    {chainId : Nat} {message : Message fork} {state : State.TransactionState}
    {substate : Substate} {auths : List Authorization} {paid : Std.ExtTreeSet Address}
    {first : FirstFrame fork Meter}
    (h : prepareFirstFrame chainId message state substate auths paid = .ok first) :
    first.message.gas ≤ message.gas := by
  have held := meter_prepareFirstFrame
    (Q := fun a b : Meter => GasMeter.gasHeld b ≤ GasMeter.gasHeld a)
    (fun _ => Nat.le_refl _) (fun hab hbc => Nat.le_trans hbc hab)
    (fun hc => Nat.le_trans (Nat.le_add_right _ _) (LawfulGasMeter.gasHeld_charge hc))
    (fun hc => LawfulGasMeter.gasHeld_chargeState hc) commit h
  rw [gas_prepareFirstFrame h]
  exact Nat.le_trans held (Nat.le_of_eq (LawfulGasMeter.gasHeld_start _ _))

omit [LawfulGasMeter Meter] in
private theorem runTransactionWith_inv [LawfulGasMeter Meter] {fork : Fork}
    -- The property `P` of the depth and the gas of an observed message.
    (P : Nat → Nat → Prop)
    -- The property still holds at the same depth with less gas.
    (mono : ∀ {depth gas gas'}, gas' ≤ gas → P depth gas → P depth gas')
    -- A commit does not raise the gas that the meter holds.
    (commit : ∀ meter : Meter, GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter)
    -- The invariant of the record, and the update of the record at each event.
    (inv : σ → Prop) (f : RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at a frame with `P` and at most its message gas, memory included.
    (keeps : ∀ evm result s, P evm.message.depth evm.message.gas →
      framePotential evm ≤ evm.message.gas → inv s → inv (f (.step evm result) s))
    -- The end of every message keeps the invariant.
    (ends : ∀ child s, inv s → inv (f (.ended child) s))
    -- Each message that such a frame sends has `P`.
    (closed : ∀ (evm caller : Evm fork Meter) message resume,
      P evm.message.depth evm.message.gas → framePotential evm ≤ evm.message.gas →
      step fork evm = .ok (.child caller message resume) → P message.depth message.gas)
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The message starts at depth 0 with the execution gas of the transaction, which have `P`.
    (holds : P 0 (allocateGas fork tx included.intrinsicGas lifted).execution)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : runTransactionWith Meter (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  refine runTransactionWith_inv_of_firstFrameRuns inv f env block included tx precompiles lifted
    authorize authorizes (fun message _ _ first _ depth gas hp _ _ start h => ?_) start run
  -- The first frame keeps the depth of the message, and holds at most its gas.
  have first_holds : P first.message.depth first.message.gas := by
    rw [depth_prepareFirstFrame hp]
    exact mono (gas_le_prepareFirstFrame commit hp) (by rw [depth, gas]; exact holds)
  rcases h with h | h
  · exact processMessageWith_inv_of (fun m => P m.depth m.gas) inv f keeps ends closed
      first_holds _ _ _ _ start h
  · exact processCreateMessageWith_inv_of (fun m => P m.depth m.gas) inv f keeps ends closed
      first_holds _ _ _ _ start h

private theorem gasHeld_commit_nat (meter : Nat) :
    GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter :=
  Nat.le_refl _

private theorem gasHeld_commit_stateGas (meter : StateGasMeter) :
    GasMeter.gasHeld (GasMeter.commit meter) ≤ GasMeter.gasHeld meter := by
  simp only [GasMeter.gasHeld, GasMeter.commit, StateGasMeter.gasHeld, StateGasMeter.commit]
  omega

private theorem maxMessageCallGas_mono {a b : Nat} (h : a ≤ b) :
    maxMessageCallGas a ≤ maxMessageCallGas b := by
  unfold maxMessageCallGas
  have : a / 64 ≤ b / 64 := Nat.div_le_div_right h
  omega

private theorem gasAtDepth_add (G a b : Nat) :
    gasAtDepth G (a + b) = gasAtDepth (gasAtDepth G a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show maxMessageCallGas (gasAtDepth G (a + b) - 100) =
      maxMessageCallGas (gasAtDepth (gasAtDepth G a) b - 100)
    rw [ih]

theorem processTransactionWith_inv_of_tangerineWhistle {fork : Fork}
    -- The fork is Tangerine Whistle or later.
    (hfork : .tangerineWhistle ≤ fork)
    -- The bound `G` on the execution gas, and the invariant of the record.
    {G : Nat} (inv : σ → Prop)
    -- The update of the record at each event, at every meter.
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    -- A step keeps the invariant at a frame within the gas bound of its depth, memory included.
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, framePotential evm ≤ gasAtDepth G evm.message.depth →
      -- The step may also use that the depth is 0, or that the bound one level up is at least 100.
      (evm.message.depth = 0 ∨ 100 ≤ gasAtDepth G (evm.message.depth - 1)) →
      inv s → inv (f (.step evm result) s))
    -- At every meter, the end of every message keeps the invariant.
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    -- Fix the environment, the block state, the transaction, the precompiles and the lifted rules.
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    -- The update of the record at the refund of the authorizations.
    (authorize : Nat → σ → σ)
    -- That update keeps the invariant at any refund.
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    -- The transaction gives its message at most `G` execution gas.
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    -- The record starts as `s`, which keeps the invariant, and `r` names the result.
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    -- The observed run of the transaction succeeds with `r`.
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    -- The final record keeps the invariant.
    inv r.2 := by
  -- A message at depth `d` has at most `gasAtDepth G d` gas, and its sender held at least 100.
  let P : Nat → Nat → Prop := fun depth gas =>
    gas ≤ gasAtDepth G depth ∧ (depth = 0 ∨ 100 ≤ gasAtDepth G (depth - 1))
  have mono : ∀ {depth gas gas'}, gas' ≤ gas → P depth gas → P depth gas' :=
    fun hle h => ⟨Nat.le_trans hle h.1, h.2⟩
  have holds : P 0 (allocateGas fork tx included.intrinsicGas lifted).execution :=
    ⟨gas, Or.inl rfl⟩
  -- Each message that a frame with the property sends has it, at either meter.
  have closed : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter],
      (∀ {meter after : Meter} {amount : Nat}, GasMeter.charge meter amount = .ok after →
        amount ≤ GasMeter.gasLeft meter) →
      ∀ (evm caller : Evm fork Meter) message resume,
        P evm.message.depth evm.message.gas → framePotential evm ≤ evm.message.gas →
        step fork evm = .ok (.child caller message resume) → P message.depth message.gas := by
    intro Meter _ _ charge evm caller message resume hp held h
    obtain ⟨hundred, hgas⟩ := gas_le_of_step_eq_child_tw hfork charge h
    have hframe := Nat.le_trans (gasHeld_le_framePotential evm) (Nat.le_trans held hp.1)
    rw [depth_of_step_eq_child h]
    refine ⟨Nat.le_trans hgas (maxMessageCallGas_mono (Nat.sub_le_sub_right hframe 100)), ?_⟩
    exact Or.inr (by simpa using Nat.le_trans hundred hframe)
  -- Each fork runs the transaction with one meter, and the observer keeps the invariant at it.
  refine processTransactionWith_inv_of_runTransactionWith inv f env block included tx precompiles
    lifted authorize (fun start run => ?_) (fun start run => ?_) start run
  · exact runTransactionWith_inv P mono gasHeld_commit_nat inv f
      (fun evm result s hp held => keeps evm result s (Nat.le_trans held hp.1) hp.2) ends
      (closed charge_le_gasLeft_nat) env block included tx precompiles lifted authorize authorizes
      holds start run
  · exact runTransactionWith_inv P mono gasHeld_commit_stateGas inv f
      (fun evm result s hp held => keeps evm result s (Nat.le_trans held hp.1) hp.2) ends
      (closed charge_le_gasLeft_stateGas) env block included tx precompiles lifted authorize
      authorizes holds start run

private theorem gasAtDepth_12500000_482_lt : gasAtDepth 12500000 482 < 100 := by
  have e1 : gasAtDepth 12500000 25 = 8429839 := by decide
  have e2 : gasAtDepth 12500000 50 = 5684310 := by rw [gasAtDepth_add _ 25 25, e1]; decide
  have e3 : gasAtDepth 12500000 75 = 3832313 := by rw [gasAtDepth_add _ 50 25, e2]; decide
  have e4 : gasAtDepth 12500000 100 = 2583048 := by rw [gasAtDepth_add _ 75 25, e3]; decide
  have e5 : gasAtDepth 12500000 125 = 1740356 := by rw [gasAtDepth_add _ 100 25, e4]; decide
  have e6 : gasAtDepth 12500000 150 = 1171919 := by rw [gasAtDepth_add _ 125 25, e5]; decide
  have e7 : gasAtDepth 12500000 175 = 788479 := by rw [gasAtDepth_add _ 150 25, e6]; decide
  have e8 : gasAtDepth 12500000 200 = 529826 := by rw [gasAtDepth_add _ 175 25, e7]; decide
  have e9 : gasAtDepth 12500000 225 = 355354 := by rw [gasAtDepth_add _ 200 25, e8]; decide
  have e10 : gasAtDepth 12500000 250 = 237664 := by rw [gasAtDepth_add _ 225 25, e9]; decide
  have e11 : gasAtDepth 12500000 275 = 158276 := by rw [gasAtDepth_add _ 250 25, e10]; decide
  have e12 : gasAtDepth 12500000 300 = 104728 := by rw [gasAtDepth_add _ 275 25, e11]; decide
  have e13 : gasAtDepth 12500000 325 = 68606 := by rw [gasAtDepth_add _ 300 25, e12]; decide
  have e14 : gasAtDepth 12500000 350 = 44241 := by rw [gasAtDepth_add _ 325 25, e13]; decide
  have e15 : gasAtDepth 12500000 375 = 27804 := by rw [gasAtDepth_add _ 350 25, e14]; decide
  have e16 : gasAtDepth 12500000 400 = 16715 := by rw [gasAtDepth_add _ 375 25, e15]; decide
  have e17 : gasAtDepth 12500000 425 = 9233 := by rw [gasAtDepth_add _ 400 25, e16]; decide
  have e18 : gasAtDepth 12500000 450 = 4189 := by rw [gasAtDepth_add _ 425 25, e17]; decide
  have e19 : gasAtDepth 12500000 475 = 787 := by rw [gasAtDepth_add _ 450 25, e18]; decide
  rw [gasAtDepth_add _ 475 7, e19]; decide

private theorem gasAtDepth_30000000_538_lt : gasAtDepth 30000000 538 < 100 := by
  have e1 : gasAtDepth 30000000 25 = 20234470 := by decide
  have e2 : gasAtDepth 30000000 50 = 13647128 := by rw [gasAtDepth_add _ 25 25, e1]; decide
  have e3 : gasAtDepth 30000000 75 = 9203638 := by rw [gasAtDepth_add _ 50 25, e2]; decide
  have e4 : gasAtDepth 30000000 100 = 6206277 := by rw [gasAtDepth_add _ 75 25, e3]; decide
  have e5 : gasAtDepth 30000000 125 = 4184405 := by rw [gasAtDepth_add _ 100 25, e4]; decide
  have e6 : gasAtDepth 30000000 150 = 2820552 := by rw [gasAtDepth_add _ 125 25, e5]; decide
  have e7 : gasAtDepth 30000000 175 = 1900561 := by rw [gasAtDepth_add _ 150 25, e6]; decide
  have e8 : gasAtDepth 30000000 200 = 1279986 := by rw [gasAtDepth_add _ 175 25, e7]; decide
  have e9 : gasAtDepth 30000000 225 = 861374 := by rw [gasAtDepth_add _ 200 25, e8]; decide
  have e10 : gasAtDepth 30000000 250 = 579001 := by rw [gasAtDepth_add _ 225 25, e9]; decide
  have e11 : gasAtDepth 30000000 275 = 388526 := by rw [gasAtDepth_add _ 250 25, e10]; decide
  have e12 : gasAtDepth 30000000 300 = 260041 := by rw [gasAtDepth_add _ 275 25, e11]; decide
  have e13 : gasAtDepth 30000000 325 = 173369 := by rw [gasAtDepth_add _ 300 25, e12]; decide
  have e14 : gasAtDepth 30000000 350 = 114907 := by rw [gasAtDepth_add _ 325 25, e13]; decide
  have e15 : gasAtDepth 30000000 375 = 75470 := by rw [gasAtDepth_add _ 350 25, e14]; decide
  have e16 : gasAtDepth 30000000 400 = 48870 := by rw [gasAtDepth_add _ 375 25, e15]; decide
  have e17 : gasAtDepth 30000000 425 = 30924 := by rw [gasAtDepth_add _ 400 25, e16]; decide
  have e18 : gasAtDepth 30000000 450 = 18820 := by rw [gasAtDepth_add _ 425 25, e17]; decide
  have e19 : gasAtDepth 30000000 475 = 10654 := by rw [gasAtDepth_add _ 450 25, e18]; decide
  have e20 : gasAtDepth 30000000 500 = 5149 := by rw [gasAtDepth_add _ 475 25, e19]; decide
  have e21 : gasAtDepth 30000000 525 = 1435 := by rw [gasAtDepth_add _ 500 25, e20]; decide
  rw [gasAtDepth_add _ 525 13, e21]; decide

private theorem gasAtDepth_63200327684_1023_lt : gasAtDepth 63200327684 1023 < 100 := by
  have e1 : gasAtDepth 63200327684 25 = 42631802570 := by decide
  have e2 : gasAtDepth 63200327684 50 = 28757296281 := by rw [gasAtDepth_add _ 25 25, e1]; decide
  have e3 : gasAtDepth 63200327684 75 = 19398242893 := by rw [gasAtDepth_add _ 50 25, e2]; decide
  have e4 : gasAtDepth 63200327684 100 = 13085089940 := by rw [gasAtDepth_add _ 75 25, e3]; decide
  have e5 : gasAtDepth 63200327684 125 = 8826550259 := by rw [gasAtDepth_add _ 100 25, e4]; decide
  have e6 : gasAtDepth 63200327684 150 = 5953950730 := by rw [gasAtDepth_add _ 125 25, e5]; decide
  have e7 : gasAtDepth 63200327684 175 = 4016237646 := by rw [gasAtDepth_add _ 150 25, e6]; decide
  have e8 : gasAtDepth 63200327684 200 = 2709152562 := by rw [gasAtDepth_add _ 175 25, e7]; decide
  have e9 : gasAtDepth 63200327684 225 = 1827457831 := by rw [gasAtDepth_add _ 200 25, e8]; decide
  have e10 : gasAtDepth 63200327684 250 = 1232710321 := by rw [gasAtDepth_add _ 225 25, e9]; decide
  have e11 : gasAtDepth 63200327684 275 = 831523166 := by rw [gasAtDepth_add _ 250 25, e10]; decide
  have e12 : gasAtDepth 63200327684 300 = 560902224 := by rw [gasAtDepth_add _ 275 25, e11]; decide
  have e13 : gasAtDepth 63200327684 325 = 378354762 := by rw [gasAtDepth_add _ 300 25, e12]; decide
  have e14 : gasAtDepth 63200327684 350 = 255217306 := by rw [gasAtDepth_add _ 325 25, e13]; decide
  have e15 : gasAtDepth 63200327684 375 = 172154889 := by rw [gasAtDepth_add _ 350 25, e14]; decide
  have e16 : gasAtDepth 63200327684 400 = 116125101 := by rw [gasAtDepth_add _ 375 25, e15]; decide
  have e17 : gasAtDepth 63200327684 425 = 78330187 := by rw [gasAtDepth_add _ 400 25, e16]; decide
  have e18 : gasAtDepth 63200327684 450 = 52835615 := by rw [gasAtDepth_add _ 425 25, e17]; decide
  have e19 : gasAtDepth 63200327684 475 = 35638244 := by rw [gasAtDepth_add _ 450 25, e18]; decide
  have e20 : gasAtDepth 63200327684 500 = 24037752 := by rw [gasAtDepth_add _ 475 25, e19]; decide
  have e21 : gasAtDepth 63200327684 525 = 16212634 := by rw [gasAtDepth_add _ 500 25, e20]; decide
  have e22 : gasAtDepth 63200327684 550 = 10934199 := by rw [gasAtDepth_add _ 525 25, e21]; decide
  have e23 : gasAtDepth 63200327684 575 = 7373627 := by rw [gasAtDepth_add _ 550 25, e22]; decide
  have e24 : gasAtDepth 63200327684 600 = 4971842 := by rw [gasAtDepth_add _ 575 25, e23]; decide
  have e25 : gasAtDepth 63200327684 625 = 3351718 := by rw [gasAtDepth_add _ 600 25, e24]; decide
  have e26 : gasAtDepth 63200327684 650 = 2258862 := by rw [gasAtDepth_add _ 625 25, e25]; decide
  have e27 : gasAtDepth 63200327684 675 = 1521676 := by rw [gasAtDepth_add _ 650 25, e26]; decide
  have e28 : gasAtDepth 63200327684 700 = 1024408 := by rw [gasAtDepth_add _ 675 25, e27]; decide
  have e29 : gasAtDepth 63200327684 725 = 688974 := by rw [gasAtDepth_add _ 700 25, e28]; decide
  have e30 : gasAtDepth 63200327684 750 = 462707 := by rw [gasAtDepth_add _ 725 25, e29]; decide
  have e31 : gasAtDepth 63200327684 775 = 310079 := by rw [gasAtDepth_add _ 750 25, e30]; decide
  have e32 : gasAtDepth 63200327684 800 = 207121 := by rw [gasAtDepth_add _ 775 25, e31]; decide
  have e33 : gasAtDepth 63200327684 825 = 137673 := by rw [gasAtDepth_add _ 800 25, e32]; decide
  have e34 : gasAtDepth 63200327684 850 = 90828 := by rw [gasAtDepth_add _ 825 25, e33]; decide
  have e35 : gasAtDepth 63200327684 875 = 59227 := by rw [gasAtDepth_add _ 850 25, e34]; decide
  have e36 : gasAtDepth 63200327684 900 = 37912 := by rw [gasAtDepth_add _ 875 25, e35]; decide
  have e37 : gasAtDepth 63200327684 925 = 23532 := by rw [gasAtDepth_add _ 900 25, e36]; decide
  have e38 : gasAtDepth 63200327684 950 = 13833 := by rw [gasAtDepth_add _ 925 25, e37]; decide
  have e39 : gasAtDepth 63200327684 975 = 7291 := by rw [gasAtDepth_add _ 950 25, e38]; decide
  have e40 : gasAtDepth 63200327684 1000 = 2877 := by rw [gasAtDepth_add _ 975 25, e39]; decide
  rw [gasAtDepth_add _ 1000 23, e40]; decide

theorem processTransactionWith_inv_of_tangerineWhistle_depth_le {fork : Fork}
    (hfork : .tangerineWhistle ≤ fork) {G D : Nat}
    (hG : gasAtDepth G D < 100)
    (inv : σ → Prop)
    (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ)
    (keeps : ∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
      result s, evm.message.depth ≤ D → framePotential evm ≤ G →
      inv s → inv (f (.step evm result) s))
    (ends : ∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
      inv (f (.ended child) s))
    (env : BlockEnvironment fork) (block : BlockState) (included : Included) (tx : Transaction)
    (precompiles : Address → Option Address) (lifted : LiftedRules)
    (authorize : Nat → σ → σ)
    (authorizes : ∀ refund s, inv s → inv (authorize refund s))
    (gas : (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G)
    {s : σ} (start : inv s) {r : TransactionOutput × σ}
    (run : processTransactionWith (M := StateT σ (Except EvmError))
      (fun event => modify (f event)) env block included tx precompiles lifted
      (fun refund => modify (authorize refund)) s = .ok r) :
    inv r.2 := by
  refine processTransactionWith_inv_of_tangerineWhistle hfork inv f
    (fun evm result s held above => keeps evm result s ?_ ?_) ends env block included tx
    precompiles lifted authorize authorizes gas start run
  · refine Nat.le_of_not_lt fun deep => ?_
    rcases above with h | h
    · omega
    · have hanti := gasAtDepth_anti G (show D ≤ evm.message.depth - 1 by omega)
      omega
  · exact Nat.le_trans held (gasAtDepth_anti _ (Nat.zero_le _))



private def homesteadBlockEnv : BlockEnvironment .homestead where
  chainId := 0; coinbase := 0; number := 0; gasLimit := 0; timestamp := 0
  difficulty := 0; blockHashes := []
  baseFeePerGas := .absent (by decide); prevRandao := .absent (by decide)
  excessBlobGas := .absent (by decide); parentBeaconBlockRoot := .absent (by decide)
  slotNumber := .absent (by decide)

private def homesteadTxEnv : TransactionEnvironment .homestead where
  origin := 0; gasPrice := 0; blobVersionedHashes := .absent (by decide)

private def homesteadMessage : Message .homestead where
  blockEnv := homesteadBlockEnv; txEnv := homesteadTxEnv; caller := 0; target := some 0
  currentTarget := 0; gas := 1000040; value := 0; calldata := .empty
  codeAddress := some 0; code := .empty; depth := 0
  shouldTransferValue := true; isStatic := false; disablePrecompiles := false

private def homesteadState : State.TransactionState :=
  State.TransactionState.ofBlock
    { preState := { accounts := ∅, storage := ∅, code := ∅ }
      accountWrites := ∅, storageWrites := ∅, codeWrites := ∅, storageClears := ∅ }

private def homesteadFrame : Evm .homestead Nat where
  pc := 0
  stack := ⟨[1000000, 0, 0, 0, 0, 0, 0], by decide⟩
  memory := .empty; code := ⟨#[0xf2]⟩; validJumpDestinations := #[false]
  gas := 1000040; running := true; message := homesteadMessage
  output := .empty; returnData := .empty; state := homesteadState
  substate := .empty; error := none

private theorem homestead_witness :
    ∃ (evm caller : Evm .homestead Nat) (message : Message .homestead)
      (resume : Evm .homestead Nat → Except EvmError (Evm .homestead Nat)),
      step .homestead evm = .ok (.child caller message resume) ∧
      message.depth = 1 ∧
      ∀ G : Nat, G ≤ evm.gas → gasAtDepth G message.depth < message.gas := by
  have h : (match step .homestead homesteadFrame with
      | .ok (.child _ message _) => (message.gas, message.depth)
      | _ => (0, 0)) = (1000000, 1) := by decide +kernel
  cases hstep : step .homestead homesteadFrame with
  | error e => simp [hstep] at h
  | ok result =>
    cases result with
    | next evm => simp [hstep] at h
    | child caller message resume =>
      rw [hstep] at h
      dsimp only at h
      obtain ⟨hgas, hdepth⟩ := Prod.mk.inj h
      refine ⟨homesteadFrame, caller, message, resume, hstep, hdepth, ?_⟩
      intro G hG
      have hG' : G ≤ 1000040 := hG
      show gasAtDepth G message.depth < message.gas
      rw [hdepth, hgas]
      show maxMessageCallGas (G - 100) < 1000000
      unfold maxMessageCallGas
      omega


theorem result :
    (∀ {fork : Fork} {σ : Type}, .tangerineWhistle ≤ fork →
      ∀ {G : Nat} (inv : σ → Prop)
        (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ),
        (∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
          result s, framePotential evm ≤ gasAtDepth G evm.message.depth →
          (evm.message.depth = 0 ∨ 100 ≤ gasAtDepth G (evm.message.depth - 1)) →
          inv s → inv (f (.step evm result) s)) →
        (∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
          inv (f (.ended child) s)) →
        ∀ (env : BlockEnvironment fork) (block : BlockState) (included : Included)
          (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
          (authorize : Nat → σ → σ),
          (∀ refund s, inv s → inv (authorize refund s)) →
          (allocateGas fork tx included.intrinsicGas lifted).execution ≤ G →
          ∀ {s : σ} {r : TransactionOutput × σ}, inv s →
            processTransactionWith (M := StateT σ (Except EvmError))
              (fun event => modify (f event)) env block included tx precompiles lifted
              (fun refund => modify (authorize refund)) s = .ok r → inv r.2) ∧
    (∀ {fork : Fork} {σ : Type}, .tangerineWhistle ≤ fork →
      ∀ (inv : σ → Prop)
        (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ),
        (∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
          result s, evm.message.depth ≤ 482 → framePotential evm ≤ 12500000 →
          inv s → inv (f (.step evm result) s)) →
        (∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
          inv (f (.ended child) s)) →
        ∀ (env : BlockEnvironment fork) (block : BlockState) (included : Included)
          (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
          (authorize : Nat → σ → σ),
          (∀ refund s, inv s → inv (authorize refund s)) →
          (allocateGas fork tx included.intrinsicGas lifted).execution ≤ 12500000 →
          ∀ {s : σ} {r : TransactionOutput × σ}, inv s →
            processTransactionWith (M := StateT σ (Except EvmError))
              (fun event => modify (f event)) env block included tx precompiles lifted
              (fun refund => modify (authorize refund)) s = .ok r → inv r.2) ∧
    (∀ {fork : Fork} {σ : Type}, .tangerineWhistle ≤ fork →
      ∀ (inv : σ → Prop)
        (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ),
        (∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
          result s, evm.message.depth ≤ 538 → framePotential evm ≤ 30000000 →
          inv s → inv (f (.step evm result) s)) →
        (∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
          inv (f (.ended child) s)) →
        ∀ (env : BlockEnvironment fork) (block : BlockState) (included : Included)
          (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
          (authorize : Nat → σ → σ),
          (∀ refund s, inv s → inv (authorize refund s)) →
          (allocateGas fork tx included.intrinsicGas lifted).execution ≤ 30000000 →
          ∀ {s : σ} {r : TransactionOutput × σ}, inv s →
            processTransactionWith (M := StateT σ (Except EvmError))
              (fun event => modify (f event)) env block included tx precompiles lifted
              (fun refund => modify (authorize refund)) s = .ok r → inv r.2) ∧
    (∀ {fork : Fork} {σ : Type}, .tangerineWhistle ≤ fork →
      ∀ (inv : σ → Prop)
        (f : {Meter : Type} → [GasMeter Meter] → RunEvent fork Meter → σ → σ),
        (∀ {Meter : Type} [GasMeter Meter] [LawfulGasMeter Meter] (evm : Evm fork Meter)
          result s, evm.message.depth ≤ 1023 → framePotential evm ≤ 63200327684 →
          inv s → inv (f (.step evm result) s)) →
        (∀ {Meter : Type} [GasMeter Meter] (child : Evm fork Meter) s, inv s →
          inv (f (.ended child) s)) →
        ∀ (env : BlockEnvironment fork) (block : BlockState) (included : Included)
          (tx : Transaction) (precompiles : Address → Option Address) (lifted : LiftedRules)
          (authorize : Nat → σ → σ),
          (∀ refund s, inv s → inv (authorize refund s)) →
          (allocateGas fork tx included.intrinsicGas lifted).execution ≤ 63200327684 →
          ∀ {s : σ} {r : TransactionOutput × σ}, inv s →
            processTransactionWith (M := StateT σ (Except EvmError))
              (fun event => modify (f event)) env block included tx precompiles lifted
              (fun refund => modify (authorize refund)) s = .ok r → inv r.2) ∧
    (∃ (evm caller : Evm .homestead Nat) (message : Message .homestead)
      (resume : Evm .homestead Nat → Except EvmError (Evm .homestead Nat)),
      step .homestead evm = .ok (.child caller message resume) ∧
      message.depth = 1 ∧
      ∀ G : Nat, G ≤ evm.gas → gasAtDepth G message.depth < message.gas) := by
  refine ⟨?_, ?_, ?_, ?_, homestead_witness⟩
  · intro fork σ hfork G inv f keeps ends env block included tx precompiles lifted authorize
      authorizes gas s r start run
    exact processTransactionWith_inv_of_tangerineWhistle hfork inv f keeps ends env block included
      tx precompiles lifted authorize authorizes gas start run
  · intro fork σ hfork inv f keeps ends env block included tx precompiles lifted authorize
      authorizes gas s r start run
    exact processTransactionWith_inv_of_tangerineWhistle_depth_le hfork
      gasAtDepth_12500000_482_lt inv f keeps ends env block included tx precompiles lifted
      authorize authorizes gas start run
  · intro fork σ hfork inv f keeps ends env block included tx precompiles lifted authorize
      authorizes gas s r start run
    exact processTransactionWith_inv_of_tangerineWhistle_depth_le hfork
      gasAtDepth_30000000_538_lt inv f keeps ends env block included tx precompiles lifted
      authorize authorizes gas start run
  · intro fork σ hfork inv f keeps ends env block included tx precompiles lifted authorize
      authorizes gas s r start run
    exact processTransactionWith_inv_of_tangerineWhistle_depth_le hfork
      gasAtDepth_63200327684_1023_lt inv f keeps ends env block included tx precompiles lifted
      authorize authorizes gas start run

#print axioms result

end C2Bundle
