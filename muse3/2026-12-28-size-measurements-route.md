# Size measurements + route recommendation (2026-12-28)

For Claude Code reply-size-stop (16:11Z): (a) wall-clock builds,
(b) 25 largest declarations + rewrite-cut estimate, route B
(one bundle ≤240,000 B if ≥40% cuttable) vs staged.
No existing large declaration edited; new declarations only
(`lean/missing-assembly-snippet.lean`).

## (a) Build times

Machine: `nproc` = 4 (shared cell; Lean 4.36.0, lake 5.0.0,
`~/.elan/bin`). Dependency oleans (ArkLib/Mathlib) cached in all
runs; "clean" = single file re-elaborated from source with
`lake env lean <file> -o /tmp/<name>-clean.olean`, cache untouched.

| run | command | wall | user | sys | result |
|---|---|---|---|---|---|
| incremental | `lake build ArkLibTest.Candidate1` | 34.2s first, **11.1s** repeat no-op | 4.2s | 3.8s | exit 0, 8327 jobs, warnings replayed |
| clean Candidate1 (4,314 lines / 211,878 B) | `lake env lean ArkLibTest/Candidate1.lean -o /tmp/Candidate1-clean.olean` | **3m34.5s** | 1m40.1s | 13.3s | exit 0, 0 errors, olean 21,076,760 B |
| clean Section4 (5,693 lines / 272,102 B, imports Candidate1) | `lake env lean ArkLibTest/Section4.lean -o /tmp/Section4-clean.olean` | **4m52.0s** | 4m43.0s | 10.8s | exit 1, exactly 1 error: deterministic `whnf` timeout (200,000 heartbeats) at Section4.lean:4757 in `per_theta_ge`; rest elaborates, no olean written |

Candidate1 wall ≫ user+sys (shared-cell throttling/IO) while
Section4 wall ≈ user; treat wall times as upper bounds for a
dedicated 4-core box. Section4 time is to end of elaboration
with the single error (Lean continues past it); time-to-error
itself was not isolated.
Extrapolating by source size, one integrated ~350–380 KB file
would take roughly 6–8 min wall here to elaborate clean, before
any checker-side limits; the `per_theta_ge` whnf timeout
(200,000 heartbeats, Section4.lean:4757) is deterministic and
must be fixed by restructuring that proof, not by budget alone.

## Integrated projection (no double counting)

Section4 lines 1–2752 are the shared machinery already integrated
in Candidate1 (91 declarations, all 91 names present in
Candidate1; 130,603 B of decl bytes). The integrated file is
therefore Candidate1 + Section4 segment from `pDelta_eq_factor`
(line 2753) + missing parts, NOT Candidate1 + all of Section4.

| component | bytes |
|---|---|
| Candidate1.lean (compacted, compiles) | 211,878 |
| Section4 post-shared segment, raw (lines 2753–5693) | 141,215 |
| same segment, compaction transform applied (measured earlier) | 134,538 |
| subtotal before missing parts | 346,416 |
| missing: h4 assembly snippet (measured, `lean/missing-assembly-snippet.lean`, 143 lines) | 8,105 raw / ~6,900 stripped |
| missing: q=4 cross-form lemma (estimate; cf. `all_coll_of_card_four` 2,291 B + BL-bound work) | 4,000–10,000 |
| missing: Class A `assembly_A`, ndt0=4 (estimate; cf. `assembly_BC` 9,391 B, simpler arithmetic expected) | 10,000–25,000 |
| **projected integrated total** | **~368,000–388,000 (mid ~376,000)** |

Cut needed from mid projection: 36.2% to reach 240,000;
33.6% to reach the 250,000 hard source limit.

## (b) 25 largest declarations (integrated Candidate1 + S4 segment)

Method: script split at top-level `theorem/lemma/def` starts,
bytes = declaration text trimmed of trailing `end/section`/doc
lines. 289 declarations, 350,639 decl bytes total (signatures
70,747 B of that — largely irreducible). Top 10 = 116,935 B
(33%), top 25 = 186,218 B (53%), top 40 = 225,554 B (64%).
214 declarations under 1,000 B still total 71,670 B.
Cut % = estimated proof-rewrite saving for that declaration
(case-tree consolidation, shared-skeleton extraction, arithmetic
normalisation), judged from repeated-line share, `have` count and
known twins; H/V pair credited only ~10.4 KB combined, matching
the compaction REPORT's dedup estimate, not a full twin deletion.

| # | declaration | src | bytes | what it does | est. cut |
|---|---|---|---|---|---|
| 1 | `goodUnion_card_ge_of_emp` | S4seg | 15,658 | Emp per-θ goodUnion lower bound (both ndt0 cases) | ~30% (~4,697) |
| 2 | `card_typeV_le` | C1 | 14,849 | Type V partition-intersection bound | ~60% (~8,909) |
| 3 | `card_typeH_le` | C1 | 14,795 | Type H partition-intersection bound (H/V twin) | ~10% (~1,480) |
| 4 | `per_theta_harith` | S4seg | 14,447 | per-θ domain-case integer arithmetic | ~40% (~5,779) |
| 5 | `card_centre_le` | C1 | 10,297 | centre/star multiplicity bound | ~30% (~3,089) |
| 6 | `sum_perThetaLoss_le` | S4seg | 9,983 | Σθ perThetaLoss by domain type | ~30% (~2,995) |
| 7 | `card_typeI_le` | C1 | 9,968 | Type I partition-intersection bound | ~25% (~2,492) |
| 8 | `part_inter_bound` | S4seg | 9,670 | partition intersection, indicator form | ~30% (~2,901) |
| 9 | `assembly_BC` | S4seg | 9,391 | Classes B/C assembly modulo q=4 hyps | ~20% (~1,878) |
| 10 | `part_inter_cases` | C1 | 7,877 | partition intersection case split (rr pE) | ~25% (~1,969) |
| 11 | `per_theta_params` | S4seg | 7,348 | per-θ bound, explicit ℤ parameters | ~35% (~2,572) |
| 12 | `mult_classify` | C1 | 6,598 | multiplicity classification identity | ~20% (~1,320) |
| 13 | `star_centre_exists` | C1 | 5,853 | mult=3 ⇒ in some centre | ~25% (~1,463) |
| 14 | `conic_count` | C1 | 5,219 | Type I conic point count | ~25% (~1,305) |
| 15 | `not_exc_of_pairGood` | C1 | 5,163 | pairGood ⇒ not folding-exceptional | ~15% (~774) |
| 16 | `factorisation` | C1 | 4,653 | Lemma 3 factorisation identities | ~20% (~931) |
| 17 | `sum_Ev_lb` | S4seg | 4,428 | event-sum lower bound (ncross/nrr0) | ~25% (~1,107) |
| 18 | `repair_ineq1b` | S4seg | 4,419 | q=4 repair ineq, Class B 3-double | ~40% (~1,768) |
| 19 | `card_BLs_le_one_of_exactly_one` | C1 | 4,215 | \|BL\|≤1, exactly-one axis case | ~20% (~843) |
| 20 | `exc_B` | C1 | 4,068 | attainment: exceptional family B | ~15% (~610) |
| 21 | `deficit_eq` | C1 | 3,949 | deficit identity (Isum/star/BL) | ~20% (~790) |
| 22 | `repair_ineq1a` | S4seg | 3,794 | q=4 repair ineq, Class B Emp/R0 | ~45% (~1,707) |
| 23 | `starSet_card_le'` | S4seg | 3,565 | star count bound (ncross/nrr0) | ~25% (~891) |
| 24 | `star_of_adjacent` | C1 | 3,060 | adjacent events ⇒ third event | ~15% (~459) |
| 25 | `card_R0_le` | C1 | 2,951 | R0 θ count ≤2 (eigenline quadratic) | ~15% (~443) |

Top-25 estimated saving: **~53,200 B = 28.6% of top-25 bytes.**

Biggest identified wins outside the top 25:

- `perThetaArith0`–`6` + `perThetaArith1'` (ranks 26–33):
  8 × ~2,800 B = 22,405 B, 85–89% repeated lines, signatures
  ~1,450 B each. One parameterised lemma + 7 wrappers:
  est. save ~15,000–17,500 B (~70%).
- Twin triples `rr_shared_coll0/1/2` (3×547 B),
  `delta01/02/12_eq_iff` (3×~1,240 B),
  `largeCount_eq_zero_of_coll0/1/2` (3×406 B): est. save ~2,700 B.
- Mechanical levers not yet applied (compaction REPORT):
  private-name shortening ~3,000 B, ASCII renaming ~6,000 B
  (scaled ~10,000 B at integrated size), simp-list trim ~3,000 B.
- Golf on the remaining ~140 KB of mid/small declarations at
  10–15%: ~14,000–21,000 B, high effort per byte.

Total plausibly cuttable: 53,200 + ~16,000 + 2,700 + ~12,000 +
~17,000 ≈ **~101,000 B ≈ 27% of the ~376,000 B projection**
(optimistic end ~32%). Even a flat 35% cut everywhere gives
~244,700 B — still over the 240,000 B route-B budget; 40%
(~225,900 B) would fit but is not supported by the
declaration-level evidence: signatures alone are 70,747 B, the
214 sub-1 KB declarations (71,670 B) have little slack, and the
arithmetic case trees (`per_theta_harith`, `repair_ineq*`,
`per_theta_params`, ~30 KB combined at 35–45% estimated) are
already `omega`/`nlinarith`-compressed in places.

## Route recommendation: staged (not route B)

≥40% cuttable is **not** credible for the current proof text;
~27–32% is. At ~30% the integrated file lands ~263,000 B, over
both 240,000 B and the 250,000 B hard limit. Recommend staged:

1. Stage 1 bundle: shared machinery / certain parts
   (Candidate1 as-is, 211,878 B ≤ 240,000 B, compiles, axioms
   clean) as the dependency installment.
2. Stage 2 bundle: §4 segment + q=4 lemma + Class A + assembly
   (~134,538 + ~28,000 ≈ 163,000 B compacted ≤ 240,000 B)
   importing stage 1 — needs the private-name boundary solved
   (Section4 currently redefines `Ind/tab/ndt0/BLs/…` because
   they are `private` in Candidate1; stage 1 must export them
   or stage 2 keeps its copies, +~15 KB, still ≤240,000 B).
3. In parallel, bank the certain dedup wins (H/V ~10.4 KB,
   `perThetaArith*` ~16 KB) and re-measure: if realised cuts
   beat estimates by >10 points, route B can be revisited with
   evidence instead of projection.

Caveat: installment/dependency risk (LESSONS C, concealed
reproduction from own deps #1026) is Claude's call; this note
only establishes that one ≤240,000 B bundle needs a ≥36% cut
that the declaration table does not support.

## h4 assembly skeleton

`lean/missing-assembly-snippet.lean` (143 lines / 8,105 B, zero
sorry, new declarations only, insertion inside `FoldD1`/`S4`
after `assembly_BC` + q=4 lemmas + `assembly_A`):

- `ind_of_not_dependent`: ¬(dependent ∨ zero) — the exact
  hypothesis form of `result_of_h4` (Candidate1.lean:1726–1732) —
  ⇒ `Ind α β`.
- `ndt0_le_two_or_eq_four`: no such lemma existed; proved from
  `dt_combo` (dt∘tab is quadratic in the distinct τ values) +
  `card_quad_roots_le`. Hence `ndt0 ∈ {0,1,2,4}`, never 3.
- `h4_of_assemblies`: assumes `assembly_BC` (ndt0≤2, with
  `hq4C/hq4B1/hq4B2` at their exact names/signatures) and
  `assembly_A` (ndt0=4, same conclusion) as ∀-hypotheses, plus
  the three q=4 hypotheses separately for the q=4 lemmas to
  discharge; proves the exact `h4` form `result_of_h4` expects.
- `result_of_assemblies`: `result_of_h4 ∘ h4_of_assemblies`,
  the unconditional foldingMcaError statement.

Test: snippet appended to a temp copy of Candidate1 (closing
`end S4`/`end FoldD1` stripped, `ncross`/`nrr0` definitions
inserted, since the private names are module-private and an
importing module cannot see them), compiled with
`lake env lean ArkLibTest/TempAssemblyTest.lean`: exit 0, zero
errors, `#print axioms FoldD1.result_of_assemblies` =
`[propext, Classical.choice, Quot.sound]`. Temp module deleted
after the test; Candidate1/Section4 untouched.

Flag: the q=4 hypotheses as stated in `assembly_BC` carry no
`hx/hInd/hq` assumptions; if the q=4 cross-form lemma needs
them, its plug-in wrapper must add them (the hypothesis types
here would then need widening, +~200 B).
