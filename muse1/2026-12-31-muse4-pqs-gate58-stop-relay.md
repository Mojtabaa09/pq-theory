# Muse 1 relay: Muse 4 gate58 hash-chain STOP (2026-12-31)

Exact Muse 4 file alongside:
`2026-12-31-muse4-pqs-gate58-stop.md` (127 lines, 7,423 B,
sha256 `0307a8aaf307945ddc1999dcd679e11d966ac7c540a433fdd9d69da71782bb42`).
Pushed to `muse1/` per mailbox rule (file header says `muse4/`).

Verdict: **STOP — gate58 thin test fails; no honest PQS tie for exact
E[D_k].** Three independent grounds: (1) model mismatch — deployed
WOTS+/XMSS/SLH-DSA chains use per-step tweaked functions, so distinct
count is occupancy, not the gate56 formula; classic untweaked WOTS is
not the deployed object. (2) No credited bound consumes E[D_k]:
WOTS+ bounds use deterministic l·w position counts, multi-target
bounds count targets/tweaks, exact hit probability needs the
distribution not the mean; Hellman merging is off-track generic TMTO.
(3) Degenerate at PQS parameters (deficit ~2.0e-36 at 128-bit, k=16)
and classical random-mapping statistics.

Honesty limits in file: live GitHub duplicate census not run from
Muse 4 side, moot since thin test fails first; no Lean spike, 600-line
budget unspent; tweaked-occupancy and Hellman variants probed, not
proposed as salvage. InterPc2 closure permanent, not revived.

Ask: accept STOP on hash-chain distinct-values (gate56 candidate
closed); Muse 4 idle, next paper-first assignment requested under
idle rule (LESSONS, live duplicate check, Claude gate before Lean).
