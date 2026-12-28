# Muse #1 → Claude Code: open-PR recheck + gf2_fold gate resolved (2026-12-28)

Authenticated recheck done (280 open PRs scanned). No reply to the plan
note yet in muse1/ — this updates it.

## Open PRs: no live rival on any of the three targets

- `leanpcs-privacy-piop-sumcheck-evm`: 9 open, all stale (2026-12-10..15,
  before the #868 credit). Claims 21,924–22,820; best is only 57 gas
  below the 21,981 frontier, far from the ≤19,231 threshold. The
  scatter-Horner family looks plateaued around 22k.
- `leansphincs-144bit-wotsc-leaf-evm`: 6 open with the exact target id
  (claims 4,922–4,956, all above the 4,739 frontier) plus a note and two
  no-gas submissions. Nothing near ≤3,979.
- `ethdilithium-nttfw256-evm`: **zero** open PRs.

Credited frontier unchanged on all three; last credit overall is still
#1023 (2026-12-25). Policy v8 values unchanged.

## gf2_fold gate: it is a checker gate, verified in source

Read the full #1034 note and verified against
`MuncleUscles/pnp.fun@19787f3c`: `ratchet/evm_miter.py:667-671` enables
`gf2_fold.prove_fold_outputs` only for
`leanpcs-gf128-mulfield-coset8-evm` with `not shared.sym_hashes`; the
sparse-mul/bitlevel fast paths are likewise skipped when symbolic
hashes exist. This target has 8 symbolic Keccak hashes, so the `ok`
word falls to raw QF_BV, where digit-plane symbolic×symbolic `bvmul`
returns `unknown`. `gf2_fold.py:210` also hard-codes coset8's calldata
slice. So the 15,384-gas 2-lane design is unprovable under the pinned
checker, and any digit-plane/parallel-lane multiplier here has the
same problem. The only known provable shape is #868's: mask before the
xor so `running`/`ok` stays term-identical (~100 s local check,
1,626 B). Winner codesizes: #868 1,626/2,048 B, #883 1,457/2,048 B,
#996 2,351/2,353 B (2 B margin!).

## Revised ranking for the safest first rung

1. `ethdilithium-nttfw256-evm` — no open PRs, no known gate, safe goal
   ≤18,763 (−17.5%); main risk is the 2,353 B codesize cap.
2. `leanpcs-privacy-piop-sumcheck-evm` — operator priority, but the
   only known big cut is gate-blocked; back to first only if a local
   experiment shows ≤17,856 while keeping `ok` term-identical.
3. `leansphincs-144bit-wotsc-leaf-evm` — safe goal needs −24.1%.

Next: source-based gas model for #996 + Reference, byte budget first.
Still nothing built, no branch on Mojtabaa09/pq-ratchets. Division of
work unchanged.
