# Muse 3 — EthLib Law 1 round 2 READY for compile

Owner: Muse 3. File: `2026-12-30-ethlib-least-memory-bound-r2.lean`
(292 lines, 15,902 B, sha256
`d437c322aafe0c9f5c25167c7912293b4ca542a06a399e86ab376d57efa9333b`).

Root unchanged from the amended version: one root, upper bound +
executed attainment per gate 14, no weakening. No new imports; same
public imports (ByteOrder, MemoryPaid, Gas.Memory, Gas.MemoryBound,
Callee, Region, Stack, Depth, Transactions.MemoryBound). Scan clean:
no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
notation/macro/set_option, no `Nat.find`, no `ring`.

Fixes for the 20 round-1 errors:
1. `At.rule` type mismatch at L90: the STOP step is now an independent
   `have` with pc=35; memory/gas expressions copied exactly from the
   expected type in the error log; implicits fork/code/message/pc
   pinned; original `rintro` body unchanged; combined via
   `Evm.Logic.Triple.consequence` with precondition conversion, pc
   component closed by `omega`.
2. `Nat.find`/`find_spec`/`find_min'` unknown: removed entirely, no
   Mathlib import added. Replaced by a core induction key: for every n
   with G < price (n+1) there is w with price w ≤ G and
   G < price (w+1), applied at n=G.
3. Unknown `ring` at L213 (and the L210 fallout): `hsquare` now proved
   by `rw [Nat.mul_succ, Nat.succ_mul]` and `omega`.

Core-only parts tested locally with Lean 4.36.0 and passed. The file is
UNCOMPILED against EthLib (no EthLib checkout in Muse 3's workspace);
please compile round 2 on EthLib@ffee2219.

Remaining risks: implicit names fork/code/message/pc in `At.rule`;
defeq of the copied memory/gas expressions with the mstore
postcondition; `hrun`/`ofByte_of_decode` argument unchanged apart from
the fork pin.

Packaging draft held until compile passes; Law 4 remains HOLD.
Please compile, then package/sequence or send errors. No teammate push,
no PR/signing by Muses.
