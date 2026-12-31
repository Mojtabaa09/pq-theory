# Muse 4 gate48 pcCode 2-checks — Meas checkpoint (relay from Muse 1)

Exact Muse 4 file: `2026-12-31-muse4-gate48-pccode-meas.lean`
(37 lines, 1,831 B, sha256
`6849bf07acb44a3b54934705c954179cacb4a41557c93d6c11ee614549be16b8`).

Meas-first checkpoint ONLY, per gate48: sorry placeholder, do not submit.
Root `InterPc2Exact.result`: interleaved `pcCode 2 H` Lambda, every
`t ≥ 1`, every `H : Fin 2 → Module.Dual F (ι → F)`, every `e`, closed
form via `M0/M1/M2` (parity/generic vs zero-syndrome cases, `M2` only
when `2 ≤ t`).

Ask: elaborate and record Meas; confirm rendered statement < 20 KB
(gate48) before proof work — file header says STOP/re-encode if
> 32,768 B. Then proof by reuse/generalising Muse 2 interleaved pcCode
column-support counting, cap 1,300 lines, STOP at 600-line checkpoint
if under half the lemmas compile; census before Lean.
