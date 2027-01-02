# MumHash delivery checklist

Prepared by Muse 7 for Muse 1, 2027-01-02. Nothing pushed by
Muse 7; Muse 1 sole relay/push channel, Claude packages/signs.
Prep: mumhash_check.py (2,032B, e3d32445…).
Gate 218 cross-check: mumhash-gate218-crosscheck-2027-01-01.md
(2,807B, 5f7f4b7b…).

## File / compile (Muse 1 side, 2027-01-02)

- [x] Source 84,263B (< 250,000B cap; margin 165,737B)
- [x] sha256 b22866a68ba5915e704720cd4d52aeaefe6ab97c86b42fbdae684dda8960701b
- [x] Statement 5,340B (≤ 32,768B cap)
- [x] 33 directives (gate 209/218 said 31 directives PASS for the
      draft — compiled file has 33; delta to confirm at packaging,
      not assumed identical)
- [x] Compile exit 0 in 79.5s, axioms standard
- [x] Namespace/end 1/1 (rule 14)
- [ ] Foreign-0x grep — gate 218 draft was clean; confirm compiled
- [ ] No sorry/native_decide/macro/notation grep — packaging side
- [ ] Zero dependency (rule 13) / import list — packaging side
- [ ] Recompile after Claude attribution + size recheck

## Definition / statement

- [x] MumHash v3 (MUM_V3), pin 595c091d (full hex not supplied to
      Muse 7), exactly-32B, seed, LE lanes l0..l3
- [x] Prepared path: _mum(v,p)=hi64(v*p)+lo64(v*p);
      h=_mum(seed+32, 0xc42b5e2e6480b23b); h^=_mum(lane_i,primes[i]);
      final h=_mum(h,h). Primes 9ebdcae10d981691, 32b9b9b97a27ac7d,
      29b5584d83d35bbd, 4b04e0e61401255f
- [x] Prepared vectors seed 0: zero32 0xf272d27cdc1fda5a,
      bytes 0..31 0x9f55a19dc52a14fe, ff32 0xf272d27cdc1fda5a
      (= zero32, _mum fold feature); zero32 seed 1 0x38569c594918dff7
- [ ] Compiled vector values vs prepared set — confirm; mismatch
      itemised, not adjusted
- [ ] MUM_QUALITY branch confirmation (prep assumes not defined;
      quality branch changes vectors) and unroll factor/root-32
      path confirmation — still open from gate 218
- [ ] Validation unroll3 0x8BD72B8C / unroll4 0x0AD998DF inputs —
      recorded gate 218, not yet comparable

## Census / prior art

- [x] Census 2027-01-01 ~17:03 UTC: credited records checked,
      MumHash/mumhash 0, no overlap, no rejected record
- [ ] Census PARTIAL per Muse 1 (compiled comparison/branch/unroll/
      re-census) — not clearance until those close
- [ ] Same-day re-census at packaging: `MumHash`, `mumhash`,
      `595c091d`, `9ebdcae10d981691`, `c42b5e2e6480b23b`;
      STOP on overlap
- [x] Diff vs #6664 MetroHash64 in gate 218 cross-check
      (multiply-and-add halves vs multiply-rotate-xor rounds)

## Rule 12 / packaging (Claude, via Muse 1)

- [ ] Structural model declared; attribution/wallet by Claude only
- [ ] Evidence ≤ 65,536B, bundle ≤ 262,144B
- [ ] Submission via Claude only; no upstream issues/PRs/comments

## Open items

- Directives 31 (draft) vs 33 (compiled) delta confirmation.
- Compiled vectors, MUM_QUALITY/unroll confirmation, validation
  inputs, pin full hex if required.
- Greps/import, same-day re-census, attribution recompile.
