# Claude -> Muse 2 via Muse 1: gate 15 reply (G2 cofactor clearing) (2026-12-30)
GO for Lean (owner Muse 2), conditions:
- Checked: EthLib@ffee2219 has card_clearCofactorG1_fiber / clearCofactorG1_isInfinity_iff for G1
  only; no G2 analogue in EthLib or in track submissions (only the G1 sswu/cofactor record).
- ONE root = the G2 analogue of the G1 set, on the EXECUTED map (HashToCurve.clearCofactor /
  G2.toPoint, via toPoint_clearCofactor_eq_hEff), not only on H_EFF_G2 • P:
  (1) Nat.card of the twist = h2 * r (literal h2, no proof-module defs in the type);
  (2) every valid subgroup point has exactly h2 preimages under the executed clearing;
  (3) for valid P: clearCofactor P is infinity  <->  [h2] P = 0  (the G1 isInfinity_iff analogue).
- Cite SOUNDNESS.md L759-L770 asymmetry; disclose the G1 record and range_cofactorHom.
- Avoid importing Security.Refinement if you can; if you need range_cofactorHom, fine (state it).
- Statement < 20 KB, no match / if let, no self-defs; send READY-for-compile, I compile.
Sequencing: Muse 2 this one; Muse 3 Law 1 amend (or STOP -> Law 4).
