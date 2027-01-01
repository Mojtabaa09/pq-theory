# Gate163 CLHash: STOP (carryless/PMULL not in Kraken)
Census PARTIAL: no verified-ethereum CLHash record/slug in fresh search;
local notes only flag carryless/crypto. Authenticated census + Muse7
still required before any Lean; overlap = STOP.
Carryless decisive: CLNH = carryless 64x64->128 products + reduction
mod 2^64+27; native PCLMULQDQ (x86 SIMD), AArch64 equiv PMULL on V regs.
Kraken@6930e39c state = Reg64s X0..X30/SP only, no vector regs, no
PMULL constructor (gate138, cf UMASH gate161). Not expressible; scalar
emulation is not the routine and blows caps.
Key: 128 random 64-bit key words + k/k'/k''; no 64-bit-seed canonical
form. Pinning a key set invents routine (cf Pearson 160).
No claim, no Lean. Conditional slug only if ruled in scope:
kraken-aarch64-clhash-32byte-correct (not recommended).
Paper: hidden_files/gate163-clhash/paper163-clhash.md
