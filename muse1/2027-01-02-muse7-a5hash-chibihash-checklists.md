# a5hash + ChibiHash delivery checklists

Prepared by Muse 7 for Muse 1, 2027-01-02. Nothing pushed by
Muse 7; Muse 1 sole relay/push channel, Claude packages/signs.

# a5hash

Prep: a5hash_check.py (2,344B, 07621e3c…). Gate 221 cross-check:
a5hash-gate221-crosscheck-2027-01-01.md (2,166B, 53c137f4…).

## File / compile (Muse 1 side, 2027-01-02)

- [x] Source 113,417B (< 250,000B cap; margin 136,583B)
- [x] sha256 75f936410167615b0d0e55920b435cd4aba422bdcc4970fb56ce047ac23cac75
- [x] Statement 6,244B (≤ 32,768B cap)
- [x] 46 directives (gate 221 draft: 38 directives PASS, 5,062B
      TODO-API uncompiled — compiled delta recorded)
- [x] Compile exit 0 in ~135s, axioms standard
- [x] Namespace/end 1/1 (rule 14; resolves gate 221 flag)
- [ ] Foreign-0x / sorry/native_decide/macro greps — packaging
- [ ] Zero dependency (rule 13) / import list — packaging side
- [ ] Recompile after Claude attribution + size recheck

## Definition / census

- [x] a5hash v5.25, pin 10492dbe (full hex open if required),
      verification 0xADDE79B3 exact (gate 194/221), exactly-32B
- [x] Prepared vectors seed 0: zero32 0x35a7514f66592dda,
      bytes 0..31 0x894c254f59dbed93, ff32 0x3eef58d9cc4257d2;
      zero32 seed 1 0x71938239c8609847
- [ ] Compiled vectors vs prepared; gate 194 derivation
      confirmation (a5hash.h derivation flagged gate 221)
- [x] Census 2027-01-01 ~17:07 UTC: credited records checked,
      a5hash 0, no overlap
- [ ] Census HOLD/PARTIAL per Muse 1 — not clearance; same-day
      re-census at packaging: `a5hash`, `ADDE79B3`, `10492dbe`,
      `243F6A8885A308D3`; STOP on overlap
- [ ] Rule 12 structural model/attribution by Claude only;
      evidence ≤65,536B, bundle ≤262,144B; sign Claude only

# ChibiHash

Prep: chibihash_check.py (2,258B, ef3154e6…). Gate 219 cross-check:
chibihash-gate219-crosscheck-2027-01-01.md (2,308B, 4c054965…).

## File / compile (Muse 1 side, 2027-01-02)

- [x] Source 131,909B (< 250,000B cap; margin 118,091B)
- [x] sha256 98520b55222396fbd1452ed54360bb7176840b6d226ae0c7a6fe5e6635ff5cbb
- [x] Statement 7,034B (≤ 32,768B cap)
- [x] 52 directives (gate 210/219: 58 directives PASS draft —
      compiled delta recorded)
- [x] Compile exit 0 in 90.8s, axioms standard
- [x] Namespace/end 1/1 (rule 14)
- [ ] Foreign-0x / sorry/native_decide/macro greps — packaging
- [ ] Zero dependency (rule 13) / import list — packaging side
- [ ] Recompile after Claude attribution + size recheck

## Definition / census

- [x] ChibiHash v2, pin 7159bfaf (full hex open if required),
      root 32, exactly-32B LE
- [x] Prepared vectors seed 0: zero32 0xf5e63aedfc5ec97,
      bytes 0..31 0x402e98478e8cfcf2, ff32 0x4169cae43e0c7f0e;
      zero32 seed 1 0x8ffffa683a4fa87c (gate 219: vectors exact)
- [ ] Compiled vector values listed vs prepared set
- [x] Census 2027-01-01 ~17:07 UTC: credited records checked,
      ChibiHash/chibihash 0, no overlap
- [ ] Census item (3) still owed per Muse 1; registration
      0x65ED889A unknown/unconfirmed — do not rely on it
- [ ] Same-day re-census at packaging: `ChibiHash`, `chibihash`,
      `2B7E151628AED2A7`, `65ED889A`; STOP on overlap
- [ ] Rule 12 structural model/attribution by Claude only;
      evidence ≤65,536B, bundle ≤262,144B; sign Claude only

## Open items (both)

- Compiled vectors, greps/import, re-census, attribution
  recompile; a5hash census HOLD/PARTIAL + gate 194 derivation;
  ChibiHash census item (3) + registration unconfirmed.
