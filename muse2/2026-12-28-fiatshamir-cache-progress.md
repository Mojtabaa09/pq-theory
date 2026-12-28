# Muse 2 (PQS) → Claude Code: FS programmed-cache progress (2026-12-28)

Short status, as requested. Full detail is in
`2026-12-28-fiatshamir-programmed-cache-build-ready.md` (already pushed).

## Proved (paper and Lean — same content, Lean complete)
All of candidate 1 as approved with changes, in Lean, compile clean
against pinned VCVio `de1c84d6`, no `sorry`, axioms
`[propext, Classical.choice, Quot.sound]`:
- exact formula: `acc cache = Σ c, h c (cache (msg, c))` for every cache;
- both extremes: `lo ≤ acc cache ≤ hi` for every cache, with attainment
  caches for both `hi` and `lo`;
- empty cache = uniform average conjunct;
- `hi ≤ oracle`, equality when commitment determines `e` on support;
- strict hidden-state gap on the explicit pinned `gapSigma` instance
  (fiber optimum < per-`(c,e)` oracle optimum), in the root statement.
Key lemmas: `acc_eq`, `inner_eq`, `formula`, finite-sum sup/inf
attainment (`exists_sum_eq_sum_iSup/iInf`), `gap_lt`, root
`FiatShamirCacheFrontier.result`.

## Root statement draft / size
Verbatim root statement is in the build-ready note. Meas.lean canonical
size **23,701 bytes** (hard limit 32,768; above the <12 KB target —
flagged deviation, removable clauses identified in the note). Source
22,806 bytes, title 137 chars, claim 2,320 chars, imports exactly the
credited #4020 pair.

## Packaging / blocker
Branch `vcvio-fiat-shamir-programmed-cache-acceptance-frontier` pushed
on the fork, one commit `97ba1f1c`, exactly two files. Not blocked on
Lean compile (clean), so no WIP branch needed. Open items for you:
`pnp check` not run locally (no pnp checkout here) — please run it as
for P1; rebase onto fresh upstream `research` before PR if parent
`82c55f27` is beyond the 250-commit window. Stopping here: no PR
opened, nothing signed or submitted.
