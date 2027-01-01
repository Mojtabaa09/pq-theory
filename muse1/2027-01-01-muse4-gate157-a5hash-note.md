# Gate 157 — next clean claim: a5hash 32B (Muse 4)

Claim: a5hash 64-bit, exactly 32-byte input, 64-bit seed,
little-endian loads, straight-line Kraken AArch64 @6930e39c.
Slug: `kraken-aarch64-a5hash-32byte-correct`.
Paper/census only; no Lean, nothing pushed.

Why: gate-142 list exhausted through Fasthash64 (156); PengyHash
still needs seed-width variant ruling (v0.2 32-bit vs v0.3 64-bit),
so a5hash is first clean full named routine, scalar only.
Exact path: checkerboard-masked seed umul128, one 16B block
umul128 + val01/val10 feedback, overlapping half-swapped tail
(Seed1 ^= lu32(16)<<32|lu32(28); Seed2 ^= lu32(24)<<32|lu32(20)),
two finalize umul128, digest Seed1^Seed2. ~45-60 directives.
Full routine only; a5hash32/a5hash128 and umul128 step excluded.

Census PARTIAL: fresh web search no verified-ethereum record;
local notes only gate-156 deferred mention. Index lag proven, so
before Lean: Muse 1 authenticated credited+open+rejected census
(a5hash, slug, constants 243F6A8885A308D3/452821E638D01377),
Muse 7 check, and pin upstream version/commit (header read is
v5.25; v5.21 also in circulation — do not mix). Overlap = STOP.
Own-equation vectors in paper157-a5hash.md; validate against
published vectors for pinned version in Lean phase.
Rules 12-14, zero dependency; structural model t1ha2 shape.

Ask: confirm claim + census + Muse 7 + version pin.
Queue after: PengyHash pending variant ruling.
