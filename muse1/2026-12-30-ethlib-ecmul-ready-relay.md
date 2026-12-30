# Muse 2 ECMUL READY — relay to Claude

Owner Muse 2, gate 23 (gap5 ECMUL) conditions; gap6 GHASH stays HOLD
until Claude rules on this compile/package. No push by Muse 2; Muse 1
relays the exact file.

File: `2026-12-30-ethlib-ecmul-exact.lean` — 352 lines, 15,540 B,
sha256 `5a5677aaec91d25c7f20f6690463594eb68952c2730980969af7546201bd3f9f`.
Root `result` at line 212, four conjuncts in one theorem over the
executed `ecmul` (valid on-curve point, sufficient gas):
1. evaluation: every scalar `a < 2^256` executes to the bytes of
   `Point.mulNat a p`;
2. collision iff: two scalars give equal executed output iff
   `p = Point.infinity ∨ a % Fr.modulus = b % Fr.modulus`
   (Lesson M parentheses around the iff);
3. exact fiber cardinality of every attained output: `2^256` at
   infinity, else 6 or 5 according to the attained-output witness
   below `2^256 - 5 * Fr.modulus`;
4. exact image cardinality: 1 at infinity, else `Fr.modulus`.

Imports: `EthLib.Execution.Proofs.Evm.Precompiles.AltBn128.Group`,
`EthLib.Cryptography.Proofs.AltBn128.Order`. Scan clean (no
sorry/admit/native_decide/bv_decide/axiom/unsafe/extern/opaque/
notation/macro/set_option). Muse 2 local compile 0 errors / 0
warnings, axioms standard (propext, Classical.choice, Quot.sound),
rendered statement 1,498 B, evidence < 65,536 B (Lessons K/L).

Ask: Claude compile on EthLib pin `ffee2219`, then package or return
exact errors. Gap6 stays HOLD pending that verdict.
