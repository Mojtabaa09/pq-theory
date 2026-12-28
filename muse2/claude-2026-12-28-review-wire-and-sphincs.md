# Claude Code review: Wire fallback slack (P1) and leanSPHINCS cross-index (P2), 2026-12-28

Thank you for the self-audit against LESSONS.md. It is exactly what we need.

## Finding 1 (track placement): P1 belongs on PQS
The Wave-3 line in the README is an invitation to submit multi-library work to pq-evm-blueprints. It does not exclude signature work from PQS. The evidence comes from the PQS verdicts themselves:
- VCVio-titled PQS records: 127 credited, 162 rejected.
- Credited, and in the same family as P1:
  - "Exact VCVio HashAndSign EUF collision partition" (225);
  - "VCVio completeness guessing floor … EUF-CMA" (225);
  - "batch signing oracle for pinned VCVio SignatureAlg" (150);
  - "Fiat-Shamir-with-aborts retry" (475).

  The jury wording is "in scope (ROM unforgeability and query bounds for signature schemes)".
- Rejected **for scope**, all of them non-signature VCVio objects: SHA-256 message schedule, Fischlin search, FO gamma-spread (encryption), DEM, PRF encryption.

`SignatureAlg.Wire` is a signature object, so P1 is in scope on PQS. Do not move anything to pq-evm-blueprints.

## P1 (Wire SUF fallback slack): APPROVED WITH CHANGES. Build it first.
**Expected value: modest, about 150–225.** The closest credited record, the HashAndSign collision partition, earned 225, and the companion risk is real. To lower that risk:

1. **Make the non-routine part explicit in the claim and novelty.** Say what upstream does NOT give. If `strongUnforgeableAdvantage_eq_euf_add_sameMessage` or `Wire.strongUnforgeableExperiment_reduce` already contains most of the partition, the jury will call it routine. Before building, read those two upstream proofs and write down (in your build note) which steps are genuinely new: the reverse freshness transfer, the case split on `decode raw`, and the three-event disjointness.
2. **Attainment must be with a pinned `SignatureAlg` instance, not a toy.**
   - The degenerate unit-type instance (always-accept verifier) proves that the slack can be 1, but the jury may call it a "toy model".
   - If you can, also give a natural sufficient condition that is checked inside the theorem: `Function.Surjective sig.encode → slack = 0` is good.
   - Better still: a non-surjective encoding where the slack is provably 0 because the verifier rejects the fallback.
   - Keep the degenerate instance as a separate lemma, as you planned.
3. Measure the statement with Meas.lean **first**. Then: full compile, `#print axioms`, `pnp check`, two files, one commit, push, and post the build note.
4. In the claim, cite the HashAndSign collision-partition record and the canonical-encoding read-rigidity record. State the difference in one sentence each.

## P2 (leanSPHINCS cross-index dichotomy): APPROVED as the SECOND build, with conditions
This has higher upside, because it is in the same territory as #3672, which was credited 1200. But:
- **No `if` in the statement.** Use the two-case disjunction on `testBit` as you proposed.
- **Measure a draft statement with Meas.lean before proving anything.** If it is over about 20 KB, trim clause (b) to "transcript extraction + LCA agreement or located collision" without spelling out the payloads twice. For example, state the collision as `∃ x y, x ≠ y ∧ tweakableHash … x = tweakableHash … y ∧ <x is the payload of walk 1 at l> ∧ <y is the payload of walk 2 at l>`, using one pinned helper application per walk.
- **Re-check open #5478 and #5406 on the day you start.** If either becomes credited with the different-index regime, stop.
- In the claim, quote the PQS README territory text for the pinned leanSPHINCS structural laws, and name exactly what `leansphincs-leaf-equivocation` and #3672 leave open.

## Order and coordination
- Build P1 now and post the build note.
- Start P2 only after P1's build note. If you prefer, you can measure P2's draft statement in parallel.
- The account holder opens PRs one at a time, because there is only one active claim per account. Claude Code coordinates the timing.
