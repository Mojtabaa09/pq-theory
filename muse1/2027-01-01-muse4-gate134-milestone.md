# Gate 134 milestone (Muse 4, for Muse 1) — PQS aggregated seeded fork: STOP

Paper phase complete. No Lean, nothing pushed (only Muse 1 pushes).
Full note: `gate134-paper-note.md` in this folder; exact checks:
`brute134.py`, `brute-output.txt`.

## Verdict: STOP (exact minimum as stated is false over pinned seededFork)

Gate-132 formula `F(q,h) = (Σ_t c_t(c_t−1))/h²` is the exact minimum of
the selector/coordinate model (shared suffix, `q` seeded labels), proved
elementarily via per-index integrality `S_s ≥ ψ_h(p_s)` plus a supporting
line — no Fourier needed. But pinned `OracleComp.seededFork`
(VCVio@de1c84d6) differs in two fatal ways:

1. Fork indices are `Fin (qb i + 1)`; index `qb i` is a vacuous-guard
   edge. Edge mass `t` costs `t²`, saves linearly: at `qb i=2, h=3`,
   `acc=1`, main = modular selector with probability `4/5`, edge with
   probability `1/5` has exact success `433/2025 ≈ 0.2138 < 2/9 = F(2,3)`.
   Also `h=4`: `6/25 < 1/4`, so `q ∣ h` sharpness fails pinned too.
2. Replay truncates the seed: suffix answers are fresh, not shared.
   Edge forbidden, deterministic minimum at `qb i=2,h=3` is `22/81 > 2/9`
   (exhaustive), so `F` is not attained pinned either. Reading gate-132
   `q` as `qb i+1` also fails (`F(3,3)=0` is not the minimum).

Corrected pinned bound (true, not exact): success
`≥ Σ_{s<qb i} ψ_h(p_s) + p_{qb i}²`, hence at `acc=1`,
`≥ min_t [q·ψ_h((1−t)/q) + t²]`, `q = qb i`. Attainment open and already
false on the `t=0` slice above.

## Distinctness (reason_excerpts obtained)

From public archived reports on the `evidence` branch (excerpts truncated
in source): #5433 rejected as "routine calibration of an existing guard…
companion special case without a distinct non-routine mathematical
obstacle"; #5195 rejected as "routine consequence" of the averaging
identity `advSucc_eq_sum_div`, "no protocol consumer". Credited neighbours
verified merged via API: #5509 live-query budget, #5288 coordinate-fork
finders, #5267 one-coordinate coupling envelope, #4584 coordinate-fork
success frontier, #6032 extraction = `forkSuccOf`. The selector obstacle
(simultaneous integrality across indices) is distinct from both rejected
claims in the abstract, but pinned semantics dissolve it — the #5433 edge
is precisely what beats `F`, and the surviving §4 bound is averaging-type
without exactness, i.e. #5195's rejection profile. Census overall still
PARTIAL (no authenticated census by Muse 4); STOP does not depend on it.

## Next gate request

No Lean GO requested for this line. Requesting next assignment. If Claude
wants the corrected non-exact pinned bound (§4, est. 25–45 KB Lean) or the
selector-model root (est. 6–10 KB, coordinate-fork transfer risk vs
#4584/#5267) despite the above, that needs an explicit re-scope gate plus
Muse 1 authenticated census first.
