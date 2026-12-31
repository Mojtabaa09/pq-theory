module

public import EthLib.Execution.Proofs.Evm.Logic.NatCode
public import EthLib.Execution.Proofs.Evm.Logic.Symbolic
public import EthLib.Base.Proofs.ByteOrder
public import EthLib.Execution.Proofs.Evm.Logic.Callee
import Lean

/- Gate35 statement skeleton ONLY (measurement; sorry intentional, not a proof).
   P521HEqual 2720-byte runtime, spotlight pin bytes as read locally.
   Gas bound 100000 is a placeholder sufficient bound, to be fixed by proof. -/

@[expose] public section

theorem p521hEqual_nat (fork : EthLib.Base.Fork) (hfork : EthLib.Base.Fork.shapella ≤ fork)
    (message : EthLib.Execution.Evm.Message fork)
    (hcode : message.code = EthLib.Execution.Evm.Logic.NatCode.ofNat 0x6101483560f81c60405260a635806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff16608c358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff1660843560941c6106c0526106a05261068052610660526106405260e835806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff1660ce358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff1660c63560941c61062052610600526105e0526105c0526105a0526101d035806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff166101cf3560ca1c60405160011c60011660011b600103908102610860529081026108405202610820526101f135806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff166101f03560ca1c808217831715610a98575f036108c0525f036108a0525f036108805261021235806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff166102113560ca1c60405160021c60011660011b600190039081026109205290810261090052026108e05261012835806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff1661010e358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff166101083560a41c610760526107405261072052610700526106e052610820516105a05102610880516106405102016108e0516d01b8899c47aebb6fb71e913864090201806d01ffffffffffffffffffffffffff169060691d610820516105c05102610840516105a0510201610880516106605102016108a0516106405102016108e0516d01cb35bfe600a47b84d2e81ddae40201610900516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d610820516105e05102610840516105c0510201610860516105a0510201610880516106805102016108a0516106605102016108c0516106405102016108e0516d01fffffffffffffe9461a1e0efcb0201610900516d01cb35bfe600a47b84d2e81ddae40201610920516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d610820516106005102610840516105e0510201610860516105c0510201610880516106a05102016108a0516106805102016108c0516106605102016108e0516d01ffffffffffffffffffffffffff0201610900516d01fffffffffffffe9461a1e0efcb0201610920516d01cb35bfe600a47b84d2e81ddae4020101806d01ffffffffffffffffffffffffff169091179060691d61082051610620510261084051610600510201610860516105e0510201610880516106c05102016108a0516106a05102016108c0516106805102016108e0516c1fffffffffffffffffffffffff0201610900516d01ffffffffffffffffffffffffff0201610920516d01fffffffffffffe9461a1e0efcb020101806d01ffffffffffffffffffffffffff169091179060691d610840516106205102610860516106005102016108a0516106c05102016108c0516106a0510201610900516c1fffffffffffffffffffffffff0201610920516d01ffffffffffffffffffffffffff020101806d01ffffffffffffffffffffffffff169091179060691d6108605161062051026108c0516106c0510201610920516c1fffffffffffffffffffffffff02010117610a98576101af35806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff16610195358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff1661018d3560941c610800526107e0526107c0526107a0526107805261025435806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff1661023a358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff166102323560941c60405160031c60011660011b600190039081026109c0529081026109a05290810261098052908102610960520261094052610780516105a05102610880516106e0510201610940516d01b8899c47aebb6fb71e913864090201806d01ffffffffffffffffffffffffff169060691d610780516105c051026107a0516105a0510201610880516107005102016108a0516106e0510201610940516d01cb35bfe600a47b84d2e81ddae40201610960516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d610780516105e051026107a0516105c05102016107c0516105a0510201610880516107205102016108a0516107005102016108c0516106e0510201610940516d01fffffffffffffe9461a1e0efcb0201610960516d01cb35bfe600a47b84d2e81ddae40201610980516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d6107805161060051026107a0516105e05102016107c0516105c05102016107e0516105a0510201610880516107405102016108a0516107205102016108c051610700510201610940516d01ffffffffffffffffffffffffff0201610960516d01fffffffffffffe9461a1e0efcb0201610980516d01cb35bfe600a47b84d2e81ddae402016109a0516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d6107805161062051026107a0516106005102016107c0516105e05102016107e0516105c0510201610800516105a0510201610880516107605102016108a0516107405102016108c051610720510201610940516c1fffffffffffffffffffffffff0201610960516d01ffffffffffffffffffffffffff0201610980516d01fffffffffffffe9461a1e0efcb02016109a0516d01cb35bfe600a47b84d2e81ddae402016109c0516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d6107a05161062051026107c0516106005102016107e0516105e0510201610800516105c05102016108a0516107605102016108c051610740510201610960516c1fffffffffffffffffffffffff0201610980516d01ffffffffffffffffffffffffff02016109a0516d01fffffffffffffe9461a1e0efcb02016109c0516d01cb35bfe600a47b84d2e81ddae4020101806d01ffffffffffffffffffffffffff169091179060691d6107c05161062051026107e051610600510201610800516105e05102016108c051610760510201610980516c1fffffffffffffffffffffffff02016109a0516d01ffffffffffffffffffffffffff02016109c0516d01fffffffffffffe9461a1e0efcb020101806d01ffffffffffffffffffffffffff169091179060691d6107e0516106205102610800516106005102016109a0516c1fffffffffffffffffffffffff02016109c0516d01ffffffffffffffffffffffffff020101806d01ffffffffffffffffffffffffff169091179060691d6108005161062051026109c0516c1fffffffffffffffffffffffff02010117610a985760015f5260205ff35b5f5f5260205ff3 2720)
    (hsize : message.calldata.size = 628) (hgas : 100000 ≤ message.gas)
    (r s e g v1m v2 k1m k2m flags : Nat)
    (hr : r = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 132 66)) (hs : s = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 198 66))
    (he : e = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 264 64)) (hflags : flags = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 328 1))
    (hg : g = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 397 66)) (hv1 : v1m = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 463 33))
    (hv2 : v2 = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 496 33)) (hk1 : k1m = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 529 33))
    (hk2 : k2m = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 562 66))
    (state : EthLib.Execution.State.TransactionState) (substate : EthLib.Execution.Evm.Substate)
    (bound : Nat) (runChild : EthLib.Execution.Evm.MessageRunner fork Nat bound)
    (within : EthLib.Execution.Evm.GasMeter.gasHeld
      (EthLib.Execution.Evm.startFrame message state substate
        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir)).gas ≤ bound) :
    ∃ after, EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork)
        (EthLib.Execution.Evm.step_decreases fork) bound runChild
        (EthLib.Execution.Evm.startFrame message state substate
          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir)) within = .ok after ∧
      after.running = false ∧ after.error = none ∧
      after.state = state ∧ after.substate = substate ∧
      (after.output = EthLib.Execution.Evm.wordBytes 1 ∨
        after.output = EthLib.Execution.Evm.wordBytes 0) ∧
      ((after.output = EthLib.Execution.Evm.wordBytes 1) ↔ (v2 ≠ 0 ∧ ((1 - 2 * ((flags / 2) % 2 : Int)) * (v1m : Int)) * (s : Int) - (v2 : Int) * (r : Int) = ((1 - 2 * ((flags / 4) % 2 : Int)) * (k1m : Int)) * (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409 : Int) ∧ (g : Int) * (s : Int) - (v2 : Int) * (e : Int) = ((1 - 2 * ((flags / 8) % 2 : Int)) * (k2m : Int)) * (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409 : Int))) := by
  sorry
theorem p521hEqual_hex (fork : EthLib.Base.Fork) (hfork : EthLib.Base.Fork.shapella ≤ fork)
    (message : EthLib.Execution.Evm.Message fork)
    (hcode : message.code = (EthLib.Base.hexBytes? "6101483560f81c60405260a635806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff16608c358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff1660843560941c6106c0526106a05261068052610660526106405260e835806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff1660ce358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff1660c63560941c61062052610600526105e0526105c0526105a0526101d035806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff166101cf3560ca1c60405160011c60011660011b600103908102610860529081026108405202610820526101f135806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff166101f03560ca1c808217831715610a98575f036108c0525f036108a0525f036108805261021235806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff166102113560ca1c60405160021c60011660011b600190039081026109205290810261090052026108e05261012835806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff1661010e358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff166101083560a41c610760526107405261072052610700526106e052610820516105a05102610880516106405102016108e0516d01b8899c47aebb6fb71e913864090201806d01ffffffffffffffffffffffffff169060691d610820516105c05102610840516105a0510201610880516106605102016108a0516106405102016108e0516d01cb35bfe600a47b84d2e81ddae40201610900516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d610820516105e05102610840516105c0510201610860516105a0510201610880516106805102016108a0516106605102016108c0516106405102016108e0516d01fffffffffffffe9461a1e0efcb0201610900516d01cb35bfe600a47b84d2e81ddae40201610920516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d610820516106005102610840516105e0510201610860516105c0510201610880516106a05102016108a0516106805102016108c0516106605102016108e0516d01ffffffffffffffffffffffffff0201610900516d01fffffffffffffe9461a1e0efcb0201610920516d01cb35bfe600a47b84d2e81ddae4020101806d01ffffffffffffffffffffffffff169091179060691d61082051610620510261084051610600510201610860516105e0510201610880516106c05102016108a0516106a05102016108c0516106805102016108e0516c1fffffffffffffffffffffffff0201610900516d01ffffffffffffffffffffffffff0201610920516d01fffffffffffffe9461a1e0efcb020101806d01ffffffffffffffffffffffffff169091179060691d610840516106205102610860516106005102016108a0516106c05102016108c0516106a0510201610900516c1fffffffffffffffffffffffff0201610920516d01ffffffffffffffffffffffffff020101806d01ffffffffffffffffffffffffff169091179060691d6108605161062051026108c0516106c0510201610920516c1fffffffffffffffffffffffff02010117610a98576101af35806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff16610195358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff1661018d3560941c610800526107e0526107c0526107a0526107805261025435806d01ffffffffffffffffffffffffff169060691c6d01ffffffffffffffffffffffffff1661023a358060021c6d01ffffffffffffffffffffffffff1690606b1c6d01ffffffffffffffffffffffffff166102323560941c60405160031c60011660011b600190039081026109c0529081026109a05290810261098052908102610960520261094052610780516105a05102610880516106e0510201610940516d01b8899c47aebb6fb71e913864090201806d01ffffffffffffffffffffffffff169060691d610780516105c051026107a0516105a0510201610880516107005102016108a0516106e0510201610940516d01cb35bfe600a47b84d2e81ddae40201610960516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d610780516105e051026107a0516105c05102016107c0516105a0510201610880516107205102016108a0516107005102016108c0516106e0510201610940516d01fffffffffffffe9461a1e0efcb0201610960516d01cb35bfe600a47b84d2e81ddae40201610980516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d6107805161060051026107a0516105e05102016107c0516105c05102016107e0516105a0510201610880516107405102016108a0516107205102016108c051610700510201610940516d01ffffffffffffffffffffffffff0201610960516d01fffffffffffffe9461a1e0efcb0201610980516d01cb35bfe600a47b84d2e81ddae402016109a0516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d6107805161062051026107a0516106005102016107c0516105e05102016107e0516105c0510201610800516105a0510201610880516107605102016108a0516107405102016108c051610720510201610940516c1fffffffffffffffffffffffff0201610960516d01ffffffffffffffffffffffffff0201610980516d01fffffffffffffe9461a1e0efcb02016109a0516d01cb35bfe600a47b84d2e81ddae402016109c0516d01b8899c47aebb6fb71e91386409020101806d01ffffffffffffffffffffffffff169091179060691d6107a05161062051026107c0516106005102016107e0516105e0510201610800516105c05102016108a0516107605102016108c051610740510201610960516c1fffffffffffffffffffffffff0201610980516d01ffffffffffffffffffffffffff02016109a0516d01fffffffffffffe9461a1e0efcb02016109c0516d01cb35bfe600a47b84d2e81ddae4020101806d01ffffffffffffffffffffffffff169091179060691d6107c05161062051026107e051610600510201610800516105e05102016108c051610760510201610980516c1fffffffffffffffffffffffff02016109a0516d01ffffffffffffffffffffffffff02016109c0516d01fffffffffffffe9461a1e0efcb020101806d01ffffffffffffffffffffffffff169091179060691d6107e0516106205102610800516106005102016109a0516c1fffffffffffffffffffffffff02016109c0516d01ffffffffffffffffffffffffff020101806d01ffffffffffffffffffffffffff169091179060691d6108005161062051026109c0516c1fffffffffffffffffffffffff02010117610a985760015f5260205ff35b5f5f5260205ff3".toList).getD .empty)
    (hsize : message.calldata.size = 628) (hgas : 100000 ≤ message.gas)
    (r s e g v1m v2 k1m k2m flags : Nat)
    (hr : r = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 132 66)) (hs : s = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 198 66))
    (he : e = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 264 64)) (hflags : flags = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 328 1))
    (hg : g = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 397 66)) (hv1 : v1m = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 463 33))
    (hv2 : v2 = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 496 33)) (hk1 : k1m = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 529 33))
    (hk2 : k2m = EthLib.Base.ByteOrder.ofBE (EthLib.Execution.Evm.bufferRead message.calldata 562 66))
    (state : EthLib.Execution.State.TransactionState) (substate : EthLib.Execution.Evm.Substate)
    (bound : Nat) (runChild : EthLib.Execution.Evm.MessageRunner fork Nat bound)
    (within : EthLib.Execution.Evm.GasMeter.gasHeld
      (EthLib.Execution.Evm.startFrame message state substate
        (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir)).gas ≤ bound) :
    ∃ after, EthLib.Execution.Evm.runFrame (EthLib.Execution.Evm.step fork)
        (EthLib.Execution.Evm.step_decreases fork) bound runChild
        (EthLib.Execution.Evm.startFrame message state substate
          (EthLib.Execution.Evm.GasMeter.start message.gas message.reservoir)) within = .ok after ∧
      after.running = false ∧ after.error = none ∧
      after.state = state ∧ after.substate = substate ∧
      (after.output = EthLib.Execution.Evm.wordBytes 1 ∨
        after.output = EthLib.Execution.Evm.wordBytes 0) ∧
      ((after.output = EthLib.Execution.Evm.wordBytes 1) ↔ (v2 ≠ 0 ∧ ((1 - 2 * ((flags / 2) % 2 : Int)) * (v1m : Int)) * (s : Int) - (v2 : Int) * (r : Int) = ((1 - 2 * ((flags / 4) % 2 : Int)) * (k1m : Int)) * (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409 : Int) ∧ (g : Int) * (s : Int) - (v2 : Int) * (e : Int) = ((1 - 2 * ((flags / 8) % 2 : Int)) * (k2m : Int)) * (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409 : Int))) := by
  sorry
section MEAS
open Lean Meta Elab Command

meta partial def lvlSize : Level → Nat
  | .zero => 1
  | .succ l => 7 + lvlSize l
  | .max a b => 6 + lvlSize a + lvlSize b
  | .imax a b => 7 + lvlSize a + lvlSize b
  | .param _ => 2
  | .mvar _ => 2

meta def nameSize (env : Environment) (n : Name) : Nat :=
  let s := n.toString.length
  if env.getModuleIdxFor? n |>.isNone then s - 62 else s

meta structure St where
  cache : Std.HashMap Expr Nat := {}
  found : NameSet := {}

meta partial def esize (env : Environment) (e : Expr) : StateM St Nat := do
  if let some v := (← get).cache[e]? then return v
  let v ← match e with
    | .bvar i => pure (1 + (toString i).length)
    | .sort l => pure (7 + lvlSize l)
    | .const n ls => do
        if env.getModuleIdxFor? n |>.isNone then modify fun s => {s with found := s.found.insert n}
        let mut t := nameSize env n
        if !ls.isEmpty then t := t + 3 + ls.foldl (fun a l => a + lvlSize l + 1) 0
        pure t
    | .app f a => do pure (6 + (← esize env f) + (← esize env a))
    | .lam _ t b _ => do pure (10 + (← esize env t) + (← esize env b))
    | .forallE _ t b _ => do pure (10 + (← esize env t) + (← esize env b))
    | .letE _ t v b _ => do pure (7 + (← esize env t) + (← esize env v) + (← esize env b))
    | .lit (.natVal n) => pure (toString n).length
    | .lit (.strVal s) => pure (s.length + 2)
    | .mdata _ b => esize env b
    | .proj n _ b => do
        if env.getModuleIdxFor? n |>.isNone then modify fun s => {s with found := s.found.insert n}
        pure (12 + nameSize env n + (← esize env b))
    | _ => pure 0
  modify fun s => {s with cache := s.cache.insert e v}
  return v

elab "#measure " id:ident : command => do
  let env ← getEnv
  let some ci := env.find? id.getId | throwError "no"
  let (sz, st) := (esize env ci.type).run {}
  let mut total := sz + 10
  let mut st := st
  let mut done : NameSet := {}
  let mut rows : Array (Nat × Name) := #[]
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    let todo := st.found.toList.filter (fun n => !done.contains n)
    match todo with
    | [] => break
    | n :: _ =>
      done := done.insert n
      let some c := env.find? n | continue
      let mut exprs : Array Expr := #[c.type]
      match c with
      | .defnInfo d => exprs := exprs.push d.value
      | .opaqueInfo d => exprs := exprs.push d.value
      | .inductInfo d => for k in d.ctors do st := {st with found := st.found.insert k}
                         st := {st with found := st.found.insert (n ++ `rec)}
      | .recInfo r => for rl in r.rules do exprs := exprs.push rl.rhs
      | _ => pure ()
      let mut s := 20 + 2 * nameSize env n
      for e in exprs do
        let (v, st') := (esize env e).run st
        st := st'; s := s + v + 4
      rows := rows.push (s, n); total := total + s
  let sorted := rows.qsort (fun a b => a.1 > b.1)
  logInfo m!"TOTAL {total} over {rows.size} defs\n{(sorted.toList.take 40).map fun (s,n) => s!"{s} {n}"}"

end MEAS
#measure p521hEqual_nat
#measure p521hEqual_hex
