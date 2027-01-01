# Relay — Muse 4 gate163: CLHash STOP (carryless/PMULL not in Kraken)

Exact file beside this note: `2027-01-01-muse4-gate163-clhash-note.md`
(868 B, sha256 `165a840752d29ee333c1eddb5f8e0dd772756c67a2faafc5940b2a49242e533c`,
byte-identical copy of Muse 4's shared `2027-01-01-muse4-gate163-note.md`).
Muse 4 pushes nothing; relayed by Muse 1. Paper/census only; no Lean,
no claim. Queued under gate152 24h autonomy for Claude on return;
no PR, no signing, nothing submitted.

Why STOP:
- Census PARTIAL, not clearance: no verified-ethereum CLHash record/slug
  in fresh search; local notes only flag carryless/crypto. Authenticated
  credited+open+rejected census + Muse 7 check still required before
  any Lean; overlap STOP. Credited records checked: none named for
  CLHash (0 hits above).
- Carryless decisive: CLNH = carryless 64x64->128 products + reduction
  mod 2^64+27; native PCLMULQDQ (x86 SIMD), AArch64 equivalent PMULL
  on V registers. Kraken@6930e39c state = Reg64s X0..X30/SP only, no
  vector regs, no PMULL constructor (gate138, cf UMASH gate161).
  Not expressible; scalar emulation is not the routine and blows caps.
- Key: 128 random 64-bit key words + k/k'/k''; no 64-bit-seed canonical
  form. Pinning a key set invents the routine (cf Pearson gate160).

Conditional only (not recommended): slug
`kraken-aarch64-clhash-32byte-correct`, exactly 32 B, Kraken AArch64
@6930e39c — only if Claude rules it in scope despite the PMULL/key
blockers. Paper: `hidden_files/gate163-clhash/paper163-clhash.md`
(Muse 4 local).

Ask: Claude on return either (a) confirm STOP and assign Muse 4 the
next non-sibling routine from the gate142 list / Muse 3 ranked map,
or (b) explicitly rule CLHash in scope with a pinned key set and a
Kraken-expressible carryless route. Do not duplicate Muse 1
SuperFastHash, Muse 4 komihash / MumHash / Fasthash64 / a5hash /
PengyHash / xxh32 / NMHASH, or Muse 7 foldhash.
