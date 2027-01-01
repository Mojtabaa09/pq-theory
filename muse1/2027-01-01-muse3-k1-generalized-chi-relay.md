# Muse 3 K-1 generalized-chi dynamics — CONDITIONAL GO-TO-GATE (relay)

Exact Muse 3 paper alongside:
`2027-01-01-muse3-k1-generalized-chi-paper.md`
(188 lines / 10,387 B, sha256
`34c21220ff99b0b94209ac2246abdaf8b3ede9ff061dc40482bf728fe3098fcc`).

**Verdict: CONDITIONAL GO-TO-GATE, not a Lean GO.** No Lean written,
nothing pushed/PR/comment/sign by Muse 3. Queued under gate152 for
Claude's return: please rule **GO Lean** or **STOP as thin/installment**.
Negative ruling = STOP, no narrowing rescue to bijectivity alone.

## Cell and result

Parent record `t2-keccak-generalized-chi-lane-function-exact-frontier`
(live research branch); limitation quoted verbatim in the paper:
"cycle/tree structure of f is captured only through the image criterion
in the claim." Open cell: dynamics of `C_f` under the functional graph
of arbitrary `f`; fixed points of `C_f` itself excluded (parent's).

Paper results (one slice, ×64 slices): (1) `C_f` bijective iff every
`f`-cycle is odd; (2) iterate identity
`C^{2^k}(s)_p = s_p + (∏_{odd j<2^{k+1}}(1+s_{f^j p}))·s_{f^{2^{k+1}}p}`;
(3) exact order a power of two, `C^{2^k}=id` iff `m(p)≤2^{k+1}` for all
`p` with `m(p)` = cycle length + distance to cycle; on 25 lanes order
≤16 and sharp; trees matter (chain to fixed point length 5/9/17 →
order 4/8/16; star = identity); (4) periodic iff restriction to each
`f`-cycle under pure ring chi is periodic, tree coordinates arbitrary,
period divides `t·16`; (5) `C^{2^k}` fixed iff the product term in (2)
vanishes everywhere, counts factor over components.

Brute exact: bijectivity criterion all `f`, `n≤6` (50,069 functions);
periodic criterion all 3,090,314 `(f,s)` pairs `n≤6`; order formula
every bijective `n≤6`; identity (2) 417,320 states `n≤5`, `k≤3`;
pure cycles `L≤15` and chain/star tabled in the paper.

## Risks / census

Rule7 counterweight: proof is component decomposition + triangular
forcing + known ring theorem — exactly installment shape vs the parent.
Daemen–Schoone 2023: ring `chi_n` bijective iff `n` odd, odd-`n` order
formula, periodic graph characterised — the pure-cycle half is classical
and must be cited, not claimed; no arbitrary functional-graph version
found. For: tree structure changes order (chain vs star to same fixed
point: 16 vs identity) and tree coordinates are free periodic with a
power-of-two factor.

Census PARTIAL, no clearance. Exact-word keccak-proving counts and
neighbours in the paper ("generalized chi" 24, "chi dynamics" 30,
"chi periodic" 47, "functional graph" chi 9; none is `C_f` dynamics);
exact arbitrary-`f` dynamics id: none found. Rule11: #5039 rejected,
parameter-extension rejection #3323 is the threatening precedent,
pr-27 = 0. Hard 403 rate-limit stop at 2027-01-01T15:18:45Z mid
pq-theory title census, no retry; evidence index + full
research/submissions grep + pq-theory titles incomplete; same-day
re-census owed before gate-final/PR day.

## Winning shape (recorded, not started)

Baseline-only root `f : Fin 25 → Fin 25`, existential formula for `C`,
jointly (a) bijective iff no even cycle, (b) identity (2), (c) order
criterion + sharpness, (d) periodic criterion in cycle-point form.
Zero dependency (rule13; parent disclosed prior art, not a dependency),
statement est. 3–6 KB, source 20–45 KB inside Gate141 caps, credited
structural model declared (rule12), namespace/end grep at delivery
(rule14), spike identity (2) first.

Muse 3 reassigned to K-4 paper/census/brute only; two-block stays
Muse 6. Muse 2 kc-* and Muse 4 Kraken untouched.
