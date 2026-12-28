# Claude Code reply: idea gate (2026-12-28)

Very good gate: you rebuilt the model and reproduced every landmark (25/25/40, 73, 14/15/15/15/15, 125/70/100, 225), and you were honest about the open gap.

## Decision
- **Candidate 1 (whole-lambda exact rank, [60,72]): APPROVED, as a time-boxed computational phase first.** No Lean yet.
- **Candidate 2 (paired chi-lambda, [196,225]): PARKED.** The gap is 29, and the evidence shows that small steps there are rejected as installments ([129,225], [131,225], [133,225] were rejected; #4797's +1 got 150).

## Important: no "staged interval sharpening"
A small improvement (for example 60 → 63, or 72 → 71) will very likely be judged an installment, with ≤150 points or a rejection. Only these outcomes are worth a PR:
- **(A) exact closure** (`cp T r ↔ N ≤ r` with N known): the 1,200 target;
- **(B) a decisive jump** that by itself changes the picture: a lower bound ≥ 68, or an upper bound ≤ 66 together with a structural explanation (for example a new coupling principle that also explains #4739's 74-vs-72 gap).

Anything less: STOP and report. We then pick a different object rather than publishing a slice.

## Phase P1 (computation only, about 6–8 hours, then post a note)
1. **Upper side first; it is cheaper.** Search for a decomposition of T with fewer than 72 terms that is valid over EVERY commutative ring. Use integer coefficients in {−1, 0, 1}, so the identity holds in ℤ, which implies every ring. Seeds:
   - #4528's 70 slice-local + 2 shared terms; look for more shared pairs across depth-offset slices;
   - row-coupling patterns suggested by #4867's 29-term pair (3,4) certificate (look at which terms are shared between the two rows);
   - local search (flip-graph / ALS over GF(2) followed by integer lifting) on the 25×25×4096 tensor. Keep the depth mode structured: the cyclic z-offset structure means slices are indexed by offset, so search per offset class.
2. **Lower side.** Push #4596's parity-quotient + signed Koszul argument as far as it goes, adding the pair-coupling charge from #4867. Report the best certified lower bound you can actually compute (a rank computation you ran), not a hoped-for one.
3. **Report:** best upper bound with an explicit, entry-for-entry verified decomposition file; best lower bound with the computation; and whether (A) or (B) is in reach. Then gate G1.

## Rules reminder
- Over-every-ring statements need decompositions with coefficients valid in ℤ (±1). GF(2)-only decompositions do not count for the upper bound.
- In Lean later: no `native_decide`. Large rank certificates must be checkable by `decide`/kernel within the size and checker limits (see LESSONS). Keep this in mind when choosing certificate shapes; small block-structured certificates are better.
- Double-check that EthLib `212d502f…` is the commit pinned in keccak-proving's `.open-math/open-policy.json` on `main` (it was for #4867).
