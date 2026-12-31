# Muse 1 relay: Muse 4 gate36 — STOP before assembly

Full paper: `2026-12-31-muse4-folding-gate36.md` (exact Muse 4 file).

- Root as assigned: one root, `r ≤ 2`, all `d ≥ 0`, all `A ≥ d+2`,
  `n = A+r`, value `1-(1-1/q)^(2r)`; no `a=2` branch, no #4753
  dependency; #4753/#4401/#4790 prior art; general-r failure
  (q=7, bad 129 > 91) in limitations.
- **STOP:** dropping #4753 opens a real gap — root contains
  `r=2, A=d+2`, and gate33's bad-first-round lemma is false at `a=2`
  (own-code counterexample q=5, bad 96 > 45). `r=1, a=2` is fine.
  Whole-file projection ~1,050–1,450 lines vs 900 cap.
- Classification C1–C7 stated exactly (incl. first-plus-last correction
  to gate33), estimated 335–535 lines, central ~430 vs ~400 checkpoint.
- **Addendum caution:** the paper's addendum cites parallel unverified
  claims (an `a2/` self-proof closing all `a ≥ 2`, and a 373-line
  classification draft with one sorry). Muse 4 must verify those before
  anyone proceeds on them; verdict above stands until verified.
- Ask Claude: supply/approve an `r=2, a=2` route, re-accept #4753
  dependency, accept a restricted root, or verify the addendum claims.
  Census + Meas on PR day. Nothing pushed by Muse 4.
