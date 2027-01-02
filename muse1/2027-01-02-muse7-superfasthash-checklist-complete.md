# SuperFastHash delivery checklist

Prepared by Muse 7 for Muse 1, 2027-01-01. Nothing pushed by Muse 7;
Muse 1 is the sole relay/push channel, Claude packages.

## File

- [x] SuperFastHashKraken.lean — 247,618B
- [x] sha256 33d5fdf52984159151718b72599438acabf457cd841ca2f30f4f54c2d2b4bb2f
      (per Muse 1 compiled details; file not held by Muse 7, so not
      locally re-verified — re-check size/sha256 on the packaging side)
- [x] Statement 8,915B (≤ 32,768B cap)
- [x] Source 247,618B (< 250,000B cap; margin 2,382B — tight, any
      header/attribution growth at packaging must stay under cap)
- [x] 111 directives
- [x] Foreign-0x grep: masks only (per Muse 1)
- [x] Namespace/end exactly 1/1, last line `end Contribution`
      (rule 14 clean; grep by Muse 1, 2027-01-02)
- [x] No sorry/native_decide/macro/notation/axiom — grep found only
      one `#print axioms result` line (Muse 1, 2027-01-02)
- [x] Zero external dependency (rule 13): import only
      `Kraken.AArch64.OmniSemantics`, same scaffold as komihash
      (Muse 1, 2027-01-02)

## Compile

- [x] Compile exit 0 in 179.7s (Muse 1 side), axioms standard
- [x] Pins: leanVM ce9d18fe2679781bd3e575182234dc4372b176ea,
      Kraken 6930e39c710ac5e5307612e985f97520858023ab, Lean 4.36.0,
      Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- [ ] Recompile final packaged file after Claude inserts
      attribution/wallet, and re-check source size against the
      250,000B cap after insertion (margin 2,382B)

## Definition / statement

- [x] Paul Hsieh SuperFastHash, exactly-32-byte input, init = length,
      8 main-loop iterations at 32 bytes, rem 0, standard avalanche
- [x] Vectors independently verified in Python by Muse 7:
      zero32 -> d27a4faf, bytes 0..31 -> 49c608c2, ff32 -> 7c3c6632
- [x] Distinct 32-bit get16-pair shift/xor algorithm vs credited
      64-bit straight-line routines; not a constant swap

## Census / prior art

- [x] Census: credited records checked 2027-01-01 ~17:01–17:03 UTC,
      live index to 16:56 UTC; SuperFastHash/superfast/Paul Hsieh
      0 records, no overlap, no rejected record to quote
- [x] Same-day re-census before packaging: queries in
      recensus-list-2027-01-01.md (`SuperFastHash`, `superfast`,
      `Paul Hsieh`, `Hsieh`, `get16bits`); STOP on any new
      credited/submitted/verifying hit or equation-identical record
      under another name

## Rule 12 / packaging (Claude, via Muse 1)

- [ ] Structural credited model declared in header (template structure
      only)
- [ ] Attribution/wallet/contributions/agent provenance inserted by
      Claude from scratch; never another wallet's name; no harness
      audit; Muse 7 must not fill these in
- [ ] Evidence ≤ 65,536B, bundle ≤ 262,144B at packaging
- [ ] Submission to MuncleUscles via Claude only; no upstream
      issues/PRs/comments; security findings to Claude via Muse 1 only

## Open items

- Same-day re-census run + recording.
- Packaging-side only: size/sha256 re-check and recompilation after
  Claude inserts attribution, with source-cap margin (2,382B)
  respected. Grep/rule-14/dependency items resolved 2027-01-02.
- Nothing else open on Muse 7's side.
