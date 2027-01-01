# Gate161 UMASH: STOP (PMULL not in Kraken)
Census PARTIAL: no verified-ethereum UMASH record/slug in fresh search;
local notes only flag carryless/crypto. Authenticated census + Muse7
still required before any Lean; overlap = STOP.
PMULL decisive: UMASH PH = carryless 64x64->128; AArch64 port needs
crypto extensions FEAT_PMULL, PMULL on SIMD V registers.
Kraken@6930e39c state = Reg64s X0..X30/SP only, no vector regs, no
PMULL constructor (gate138). Not expressible; scalar emulation is not
the routine and blows caps.
Params: 34 key words + multiplier, params ABI not finalized; no
64-bit-seed canonical form. Pinning invents routine (cf Pearson 160).
No claim, no Lean. Conditional slug only if ruled in scope:
kraken-aarch64-umash-32byte-correct (not recommended).
Paper: hidden_files/gate161-umash/paper161-umash.md
