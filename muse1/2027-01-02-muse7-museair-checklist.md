# MuseAir delivery checklist

Prepared by Muse 7 for Muse 1, 2027-01-02. Nothing pushed by
Muse 7; Muse 1 sole relay/push channel, Claude packages/signs.
Prep: museair_check.py (2,600B, 295198fb…).
Gate 220 cross-check: museair-gate220-crosscheck-2027-01-01.md
(1,934B, e960ea8a…).

## Structural flag

- **18-lane window (144B) instead of usual 14-lane (112B)** —
  checker confirmation on Claude's side required before packaging.
  Do not treat as standard scaffold until confirmed.

## File / compile (Muse 1 side, 2027-01-02)

- [x] Source 106,172B (< 250,000B cap; margin 143,828B)
- [x] sha256 1da7a9538db552a0fd0c46a299078dd28d4e563ece9d75fae921bb5f6af24627
- [x] Statement 6,445B (≤ 32,768B cap)
- [x] 44 directives (gate 211/220: 41 directives PASS draft —
      compiled delta recorded)
- [x] Compile exit 0 in 45.2s, axioms standard
- [x] Namespace/end 1/1 (rule 14)
- [ ] Checker confirmation of 18-lane window (Claude side)
- [ ] Foreign-0x / sorry/native_decide/macro greps — packaging
- [ ] Zero dependency (rule 13) / import list — packaging side
- [ ] Recompile after Claude attribution + size recheck

## Definition / census

- [x] MuseAir v2 Standard (not BFast), pin 3f0d8c8f (full hex
      open if required), verification 0x7140CABC exact,
      exactly-32B; width 64-bit assumed in prep, confirm compiled
- [x] Prepared Standard vectors seed 0: zero32 0xb5b9cc9d70e8f847,
      bytes 0..31 0x6c7367bd25c629cd, ff32 0x1e706ffb4ea277bd;
      zero32 seed 1 0xa84c18c4bf2ddebd (BFast set not applicable)
- [ ] Compiled vector values vs Standard set + width confirmation
- [x] Census 2027-01-01 ~17:08 UTC: credited records checked,
      MuseAir/museair 0, no overlap; gate 220 census clean
- [ ] Census item (3) owed / PARTIAL per Muse 1 — not clearance;
      same-day re-census at packaging: `MuseAir`, `museair`,
      `7140CABC`, `7ab1006b26f9eb64`; STOP on overlap
- [ ] Rule 12 structural model/attribution by Claude only;
      evidence ≤65,536B, bundle ≤262,144B; sign Claude only

## Open items

- 18-lane checker confirmation, census item (3)/PARTIAL,
  compiled vectors/width, greps/import, re-census,
  attribution recompile.
