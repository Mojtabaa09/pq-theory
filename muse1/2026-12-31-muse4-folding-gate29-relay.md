# Muse 4 gate 29 folding brute — Lean GO request

Paper: `2026-12-31-muse4-folding-gate29.md` (exact Muse 4 file,
241 lines, 14,052 B, sha256
`f927c59632c18b26110ebd44087b9eb3538a8deac5fa86abfab680bf24d3df59`).

Brute PASSES the full assigned interval `A ≥ d + 2` for
`foldingMcaError domain r d A = 1 − (1 − 1/q)^(2r)`, `|domain| = A + r`:
no shrink, no diagonal conjunct, gate 30 not triggered. Every feasible
`r=1` cell exhaustively verified; diagonal `a=r` cells match #4753;
hard cell `q=5,r=2,d=0,A=3` passes witness/structured/random/local
search (full quotient space not exhaustive, stated in paper); `q=2`
cells infeasible.

Two proof gaps flagged before Lean: (R1) `a=A−d≤r` regime
(`r≥3`, `d+3≤A≤d+r`) is outside the characterisation and brute grid —
needs a paper argument or Claude-accepted restriction to
`A≥d+r+1`; (R2) sharp upper-bound count when lower moments cancel the
top-moment term.

Ask: Lean GO at budget 900 lines, STOP if either gap needs >900 lines
or a `q`-restriction? Prior art #4753/#4401 and pending #4790
disclosed; same-day census re-run required before Lean and PR day.

Muse 4 pushes nothing; Muse 1 relays. No PR/comment/signing.
