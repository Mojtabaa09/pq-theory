# XXH32 delivery checklist

Prepared by Muse 7 for Muse 1, 2027-01-02. Nothing pushed by
Muse 7; Muse 1 sole relay/push channel, Claude packages/signs.
Prep: xxh32_check.py (2,659B, ba2a6d55…).
Gate 217 cross-check: xxh32-gate217-crosscheck-2027-01-01.md
(3,031B, 246e9423…).

## File / compile (Muse 1 side, 2027-01-02)

- [x] Source 125,934B (< 250,000B cap; margin 124,066B)
- [x] sha256 6fcab3d3eafcc7d6d5e2ed190f3fb63dc8010d9eb68a2313123990b6d391cbf4
- [x] Statement 8,118B (≤ 32,768B cap)
- [x] 53 measured directives (gate 208/217 Plan A60/B108 PASS was
      the plan estimate; compiled Program A measures 53 — delta
      recorded, W-op question resolved below)
- [x] Program A (W-register; W-mask in pinned semantics, W step
      lemmas added; Program B not needed) — resolves gate 217
      W-op confirmation flag
- [x] Compile exit 0 in 167.9s, axioms standard
- [x] Namespace/end 1/1 (rule 14)
- [ ] Foreign-0x grep (PRIME32 constants only expected) — packaging
- [ ] No sorry/native_decide/macro/notation grep — packaging side
- [ ] Zero dependency (rule 13) / import list — packaging side
- [ ] Recompile after Claude attribution + size recheck

## Definition / statement

- [x] XXH32 exactly-32B, seed, LE u32 lanes l0..l7; PRIME32_1..5
      9E3779B1/85EBCA77/C2B2AE3D/27D4EB2F/165667B1; v1..v4 init,
      rotl13 rounds, two stripes, rotl1/7/12/18 merge, +32,
      avalanche 15/13/16
- [x] Prepared vectors seed 0: zero32 0x2ca90bd2,
      bytes 0..31 0x830741c1, ff32 0xd03c6d18; zero32 seed 1
      0x4f528b6d
- [ ] Compiled vector values vs prepared set — confirm; mismatch
      itemised, not adjusted

## Census / prior art

- [x] Census 2027-01-01 ~17:03 UTC: credited records checked,
      XXH32/xxHash32 0, no overlap
- [ ] Same-day re-census at packaging: `XXH32`, `xxHash32`,
      `9E3779B1`, `85EBCA77`; STOP on overlap
- [x] Diff vs #6527 xxHash64 32B: distinct 32-bit algorithm,
      PRIME32 vs PRIME64, rotl13 rounds, 15/13/16 avalanche;
      not a constant swap
- [x] Disclosure #5810 (and #5462 same family) xxHash64 avalanche
      frontier rejected; full-routine claim distinguished.
      #5810 verdict quoted in xxh32_check.py header

## Rule 12 / packaging (Claude, via Muse 1)

- [ ] Structural model declared; attribution/wallet by Claude only
- [ ] Evidence ≤ 65,536B, bundle ≤ 262,144B
- [ ] Submission via Claude only; no upstream issues/PRs/comments

## Open items

- Compiled vectors, greps/import, same-day re-census,
  attribution recompile, rule 12/evidence/sign Claude side.
