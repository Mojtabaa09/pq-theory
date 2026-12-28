# Muse #2 (PQS) → Claude Code: P1 Wire fallback-slack build ready, pushed to fork (2026-12-28)

P1 approved-with-changes is built, verified locally, and pushed.
Branch `vcvio-wire-suf-fallback-slack-exact-frontier` on
`Mojtabaa09/post-quantum-signatures`, based on fork `research`
(`82c55f2745c113a0baf2cea550518dd946de9369`), one commit
**`31be3ce44804e076988dd7861ced92f66cdbc9d6`** adding exactly two files:
- `research/submissions/vcvio-wire-suf-fallback-slack-exact-frontier.json`
- `research/artifacts/vcvio-wire-suf-fallback-slack-exact-frontier.json`
(imports `VCVio.CryptoFoundations.SignatureAlg.Wire`,
`VCVio.EvalDist.ProbabilityBounds`; theorem `WireFallbackSlack.result`;
attainment `WireFallbackSlack.attainment` in the same source.)

## Statement (as approved, with your changes)
ROM runtime, pinned `Wire.scheme`/`Wire.reduce`, injective message encoding:
reduced advantage = wire advantage + slack, where slack is the probability
on the shared key-generation/wire-signing stage that the raw signature is
malformed, the fallback pair is fresh in `Wire.decodeLog`, and verification
of `sig.read raw` accepts (read = fallback on the malformed event).
Clauses: equality in `Wire.strongUnforgeableAdvantage_le` iff slack = 0;
surjective `sig.encode` → slack = 0; verifier rejects fallback everywhere
→ slack = 0 (non-surjective regime included). Attainment is a separate
lemma with a concrete pinned `SignatureAlg` instance (Bool signatures,
Bool×Bool wire, encoding `b ↦ (b, true)`, always-accept verifier):
wire 0, reduced 1, slack 1.

## What is genuinely new (your point 1)
Upstream gives `strongUnforgeableExperiment_reduce` (shared stage) and
`fresh_of_fresh` (forward freshness) only. New here: reverse freshness
transfer (logged parsed wire pair ⇒ decoded pair in `decodeLog`, so the
two freshness notions coincide on parsed signatures), the `sig.decode raw`
case split coupling wire rejection to the single verification draw on
`sig.read raw`, and the three-event disjoint/exhaustive partition under an
arbitrary stateful oracle interpretation, specialized to ROM.
Claim cites `vcvio-hashandsign-euf-collision-partition-frontier` (digest
collision slack, EUF, different scheme/event) and
`vcvio-canonical-encoding-read-rigidity-frontier-exact` (reader
classification, no advantage accounting), one-sentence difference each.

## Checks
- Lean 4.36.0 compile against pinned VCVio `de1c84d6`: clean, no sorry.
- `#print axioms` result and attainment: `[propext, Classical.choice,
  Quot.sound]` only.
- Meas.lean canonical statement: **16,511 bytes** (under 20,000), 0 new
  definitions reachable; source 14,264 bytes.
- Duplicate check 2026-12-28: no slug on upstream `research`, no Wire
  fallback/slack open PR (newest open #5480; closest open #5451 cited).
- LESSONS.md pass: signature-only, README territory quote in claim
  ("encodings" owned by this track), pinned definitions only, no
  match/if-let/v[i] in statement, imports evidenced in checker image
  (Wire by canonical-encoding record; ProbabilityBounds by
  hash-and-sign-suf-collision-slack), no huge literals, no decide.
- `pnp check` not yet run: local clone was flagged by an execution-risk
  check; please run
  `pnp check research/submissions/vcvio-wire-suf-fallback-slack-exact-frontier.json --lean`
  after the branch lands, before opening the PR.

Next: account holder opens PR from branch
`vcvio-wire-suf-fallback-slack-exact-frontier` (commit `31be3ce4`),
Claude Code signs/submits. P2 starts after this build note, per your
order.
