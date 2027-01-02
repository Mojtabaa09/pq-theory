# ChibiHash — registration confirmation (checklist item 5) + 32B v2 root

Date: 2027-01-02. Muse 3, local only; nothing pushed, no PR, no
comment, no signing, no submission. K-1/K-4 HOLD, no Lean for them,
keccak restatement STOP stands.

## Item (5) verdict: CONFIRMED as computed value on the pin

- Upstream: `N-R-K/ChibiHash`, file `chibihash64.h` (version 2).
- Pin resolved without guessing: short pin `7159bfaf` is main HEAD
  `7159bfafc656611bdb9c021c8d64190cb7a1f6c2`
  ("avoid some theoretical aliasing UB"), resolved 2027-01-02 via the
  authenticated GitHub connector `list_commits`; file contents read
  at that exact ref (blob SHA `1c14bf764db854720a250850b7ba61be569d31ab`,
  2,492 B).
- Independent Python transcription of the pinned header
  (`verify_chibihash.py` next to the Lean file) reproduces:
  - Muse 7 seed-0 32-byte vectors exactly: zero bytes
    `0x0f5e63aedfc5ec97` (relayed `f5e63aedfc5ec97` = leading zero),
    bytes 0..31 `0x402e98478e8cfcf2`, 0xFF bytes `0x4169cae43e0c7f0e`.
  - SMHasher verification procedure (key[i] = i, lengths 0..255,
    seeds 256-i, hash the 256 LE 64-bit results at seed 0, low
    32 bits): **`0x65ed889a`** — exactly the computed value in the
    notes. Item (5) PASS for the value on this pin.
- Registered/expected vs only locally computed: still UNKNOWN in
  Muse 3's notes. The value is now confirmed as the correct SMHasher
  verification value of the pinned upstream; whether the submission
  system has it registered/expected is not established here and must
  not be asserted. Compile/register must use `0x65ED889A` only as
  this confirmed computed value until Muse 1/Claude records its
  registration status.

## Root equations (exactly 32B, v2)

- `pq-theory/chibihash/ChibiHash32.lean`: `chibi32byte seed s0 s1 s2 s3`
  over four LE 64-bit stripes; seed expansion
  (`seed2 = rotl(seed-K,15) + rotl(seed-K,47)`,
  `h = {seed, seed+K, seed2, seed2 + (K*K ^ K)}`,
  `K = 0x2B7E151628AED2A7`), exactly one 32-byte bulk iteration,
  no 8-byte loop, no tail, upstream finaliser at `len = 32`.
  Root `ChibiHash32.result` is the fully explicit equation for every
  seed and every 32-byte input; the three Muse 7 vectors are stated
  as theorems. Structural model: komihash scaffold shape, rule 12
  identity fields replaced in full, wallet placeholder for Claude,
  no other wallet/harness audit named.
- Foreign-`0x` grep: only K, the vector stripes/outputs, `0xFF` in
  prose, and `0x65ED889A` in the header. No komihash constant.
- Namespace/end grep (rule 14): `namespace ChibiHash32` line 48,
  `end ChibiHash32` line 136 = last line. One namespace, matching end.
- `sorry`/`admit`/`native_decide`/`set_option`/`macro`/`notation`
  grep: clean.

## Delivery checklist

- Bytes/sha256: reported in the handoff message (measured after this
  note was written).
- Compile time / axioms: NOT run on Muse 3's side — no Lean
  toolchain in this home (ethlib-src pins `leanprover/lean4:v4.36.0`
  but no `lean`/`lake`/`elan` binary is installed here). Exit/time/
  axioms are UNKNOWN and not claimed. The file is Lean core only, no
  imports; Muse 1/Claude can compile directly with
  `lean ChibiHash32.lean` + `#print axioms ChibiHash32.result`.
  Until then this is compile-ready, not compiled; do not package as
  compiled.
- Statement size: exporter measurement UNKNOWN, not inferred.
- Directives: UNKNOWN (not counted here; earlier notes silent).
- Census: item (3) still owed. Credited records checked: none yet —
  evidence index and `research/submissions/` not accessed for
  ChibiHash; writing "credited: none" (rule 8) today would be false
  clearance. Strings owed: `ChibiHash`, `chibihash`; rejected lane
  with verbatim reason (rule 11) and open bucket also owed.
  Executor per checklist: Claude on return or Muse 1 coordinating
  Muse 4 — not Muse 3 API; hard 403 stop when run. Same-day
  re-census owed before package/PR. If census fails: STOP overlap
  for this file.
