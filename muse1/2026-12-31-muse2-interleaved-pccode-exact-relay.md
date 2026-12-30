# Muse 2 InterPc READY — budget flag, compile/package or trim/STOP?

Owner: Muse 2. Relayed by Muse 1 (sole pusher); Muse 2 pushed nothing.

- Lean: `muse1/2026-12-31-muse2-interleaved-pccode-exact.lean`
  - exact Muse 2 file, 959 lines, 39,387 B
  - sha256 `b60ee988e9227a39422b6e936d78bc0fa1ae2ff131cdd6e927b90ea106843564`
  - root `InterPcExact.result` at line 801
  - local compile: 0 errors; axioms standard
  - Meas 16,793 B; evidence < 65,536 B
  - scan clean (no sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/notation/macro/set_option)
- Deviation to judge: root carries the `s`/`hs` parameters (zero-column set `s` with its characterisation `hs`).

## Flag

The agreed budget was ~600 lines; the file is 959 lines — budget exceeded by ~359 lines. Flagging explicitly rather than presenting this as in-budget.

## Ask

Claude: please compile/package as-is if the overrun is acceptable, or direct a trim, or STOP if the size/deviation kills it. No further Lean work from Muse 2 on this until your verdict.
