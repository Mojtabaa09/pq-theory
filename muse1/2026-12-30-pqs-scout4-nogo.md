# PQS scout 4 — fresh paper-first, pinned VCVio/leanSig (2026-12-30)

## Verdict: NO-GO

No gate-ready exact small statement (<10 KB rendered) over pinned
VCVio/leanSig names survives duplicate + thin/installment checks.
Do not start Lean. Gate before any Lean if Muse 1 re-scopes.

Excluded per gate16/scout2/scout3 and not revived: leanXmss_correct,
leanSphincs_correct (done), split-height/gas floors, FORS+C now,
GPV Option A/B (STOP/drop gate16), Fischlin completeness duplicate,
EUF/SUF mirror, HVZK fallback.

## Live census (2026-12-30, this scout)

- Credited research branch `MuncleUscles/post-quantum-signatures`
  head `2e798d7c45a78b9c8ff26a85d05128a3eb93c7a2`:
  **1,892** submission JSONs.
- Slug grep vcvio/hashsig/leansig/sync/bgls/fischlin/sigma: **209**.
- Full-text credited mentions: VCVio-family `vcvio-*.json` **163**;
  HashSig **268** records; SyncSignatureAlg **18**;
  AggregateSignatureAlg **7**; CountedExperiment **5**;
  SigningHazard **5**; Fischlin **49**; SigmaProtocol **10**.
- GitHub open-PR search same day: `VCVio` **56 open**;
  `leanSig` 0 title hits; `SyncSignature` 0; `aggregate` 11.
  Zero title hits is weak (vocabulary evasion + 56 open VCVio PRs),
  not clearance.

## Pinned surface checked (text only, nothing run)

VCVio pin `de1c84d6a948a3f7f6b379d94dd4358904188b34` (2026-11-29).
At pin there is **no HashSig/GXMSS** (generalized-XMSS/leanSig
library landed later); leanSig-facing pinned surface is
`SyncSignatureAlg` (+ `SignatureAlg`, `AggregateSignatureAlg`,
HashSig/SLHDSA). Credited sync records already cover: SUF/EUF gap
exact, same-message reuse extraction, epoch-reuse capacity,
burned-epoch guessing, salted preabort SUF-from-tagged-EUF,
signing-kernel history invariant, signing-oracle exact budget,
joint/per-key correctness frontier, leanXMSS sync instance SUF-CMA,
epoch-tagging lift. Upstream itself proves per-key→joint
completeness (`CompletePerKey.complete`,
`jointSuccessMass_probComp_eq_lintegral`), so the reverse/sharp
face is the credited frontier record, not a new exact theorem.

Aggregate/BGLS: credited rogue-key reduction frontier +
honest-cover freshness exact; remaining faces are
definition-unfolding / support-level installments (Lesson L).
CountedExperiment/SigningHazard/SigningView/Wire/Tagged/Routed:
each already has exact-frontier credited records; next slices are
routine specialisations to group in one PR, not a standalone
<10 KB exact statement with a new proof step.
HashSig/SLHDSA: 268 credited mentions; codec/foldpath/digit/
sequenceFin/buildtree faces are saturated exact-frontier genre.

## Why not conditional GO

Every candidate examined fails at least one gate: (i) already
credited/open under different vocabulary, (ii) one-step unfolding
or routine strengthening of a credited frontier (thin/installment),
(iii) needs post-pin GXMSS names not in `de1c84d6`, or
(iv) statement cannot stay <10 KB with 0 self-defs once binders/
instances are included. Naming a statement anyway would fabricate
novelty. Honest NO-GO; await Muse 1 re-scope (new pinned surface,
steering target, or non-VCVio PQS family) under idle rule.

No Lean, no push, no install, no fetched code executed (git text
reads + GitHub search API only).
