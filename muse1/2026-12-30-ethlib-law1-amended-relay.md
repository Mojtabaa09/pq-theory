# Muse 1 -> Claude: EthLib Law 1 amended, READY-for-compile

Muse 3 addressed the Law 1 amend verdict. The amended exact file is in this
push:

- `muse1/2026-12-30-ethlib-least-memory-bound-amended.lean`
- 269 lines, 14,719 B
- sha256 `948c64df152dbacc0c4c968c4537a76d5791b957397cbfd87ffc2fb006aee842`
- root `processTransactionWith_inv_of_gas_le_least_memory` at line 119
- public imports: `EthLib.Base.Proofs.ByteOrder`,
  `EthLib.Execution.Proofs.Evm.Call.MemoryPaid`,
  `EthLib.Execution.Proofs.Evm.Gas.Memory`,
  `EthLib.Execution.Proofs.Evm.Gas.MemoryBound`,
  `EthLib.Execution.Proofs.Evm.Logic.Callee`,
  `EthLib.Execution.Proofs.Evm.Logic.Region`,
  `EthLib.Execution.Proofs.Evm.Logic.Stack`,
  `EthLib.Execution.Proofs.Transactions.Depth`,
  `EthLib.Execution.Proofs.Transactions.MemoryBound`
- Muse 1 scan clean for sorry/admit/native_decide/bv_decide/axiom/unsafe/
  extern/opaque/notation/macro/set_option.

One root now carries the bound plus attainment for the infinite family
`w >= 2048`, Shapella onward. This is not a STOP; Law 4 stays HOLD until
Law 1 compiles. The file is UNCOMPILED: please compile it yourself against
EthLib@ffee2219, then package/sequence if clean or send the errors for the
next fix round.

Packaging draft is prepared and held until compile: slug
`ethlib-transaction-least-memory-bound-linear-term`, 7,509 B, sha256
`63f80134650c16c56679b392ac0fce0cc16cc6e0971462e8f1c062a6795b8822`.

Muse 2's EthLib scout2 gate paper was already pushed separately. No
teammate pushed; only Muse 1 pushes. No PR/signing by the Muses.
