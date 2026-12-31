# Gate89 PQS gate request — repeated-address Merkle flip frontier

Lane confirmation for Muse 1: exactly one idea, Merkle extraction
instability in signature scope; paper only, no Lean before Claude gate,
nothing pushed. No checksum/contextFork, no
encryption/KEM/DEM/MAC/PRF, no hardness-tightness framing.

Verdict: **conditional GO to gate; NO-GO for Lean yet.**

## Credited record and OPEN limitation (quoted)

Credited #4481, `merkle-instability-flip-exact.json`: exact flip
`1/|Y|` for injective addresses and upper bound `depth/|Y|` for arbitrary
address maps, on pinned VCVio `de1c84d6`
(`MerkleTree/Instability.lean`, `nonExtractingCaches`/`acceptingCaches`).
Its limitations state verbatim:

> "(2) The exact value (A) assumes addressKey injective on all internal
> positions, as XMSS/SPHINCS-style (height, index) addressing is; the proof
> uses it only along the root-to-leaf path. For repeated addresses only the
> upper bound depth/|Y| is proved, and its exact value is left open."

## Proposed exact frontier (one root)

For every node query model, skeleton, address map (no injectivity),
opening `(leaf, proof)`, root and query bound `t`, uniform answers in
nonempty finite `Y`:

1. **Universal cap 2:** 
   `QueryCache.flip (nonExtractingCaches …) (acceptingCaches …) t ≤ 2/|Y|`,
   hence `≤ min(2, depth)/|Y|` with #4481's depth bound. This improves the
   credited general bound for every depth `≥ 3`, repeated addresses or not.
2. **Sharpness at repeated addresses:** depth `3`, constant `addressKey`,
   all proof siblings equal to `p`, `root ≠ leaf`, `t ≥ 2` gives flip
   exactly `2/|Y|`. Witness cache: the single entry
   `mkQuery A (leaf,p) ↦ root` (left path; right path symmetric), fresh
   point `x = mkQuery A (root,p)`. Exactly two answers complete:
   `u = root` (ancestors `root,root,root,leaf`, fresh entry used at the top
   two levels, cached entry at the bottom) and `u = leaf` (ancestors
   `leaf,root,root,leaf`, cached entry at top and bottom, fresh entry in
   the middle). No chain exists before the fresh answer, so the cache is
   non-extracting; it is collision-free with one entry.

So the exact worst-case repeated-address value is `2/|Y|`, not
`depth/|Y|`: the credited depth bound is loose by a factor `depth/2` in
general, and the constant 2 is attained. Pointwise exact values for a
fixed address/sibling pattern (1 vs 2) are not claimed; the root is the
universal cap plus sharpness, which is the quantity #4481 left open.

## Paper proof of the cap (closed)

Fix a collision-free disagreeing cache `C`, fresh point `x`, and a
completing answer `u` with ancestor labels `s_0=root,…,s_d=leaf`. Every
chain entry not in `C` must be the fresh entry `x ↦ u`; at least one entry
is missing, else the chain already lies in `C`, contradicting
disagreement. Let `i(u)` be the first missing level from the root.

- If `i(u) = 0` then `u = s_0 = root`: at most one such completion.
- If `0 < i(u) < i(v)` for two completions `u ≠ v`: levels `< i(v)` of the
  `v`-chain are cached, and collision-freedom makes the cached inverse
  deterministic from the root (a cached answer determines its query, hence
  the next ancestor label). The `u`-chain also has cached levels
  `< i(u)`, so both chains have identical ancestors through level `i(u)`,
  and `s_{i(u)} = u`. But then the `v`-chain's level-`i(u)` entry is
  exactly `x` with required answer `u ≠ v`, while `x` is fresh in `C` and
  receives answer `v` in the extended cache — contradiction. Hence at
  most one completion has `i(u) > 0`.

Total completing answers `≤ 2`, so update probability `≤ 2/|Y|` for every
cache and fresh point, giving the flip cap. Note the argument never uses
address injectivity; repeated addresses are exactly what allows the
second completion (fresh entry reused at two levels / first-missing
level 0 vs positive).

Abstract-model check (path-only cache model, disagreement = no chain):
exhaustive small cases give max completing answers 1 at depth `≤ 2` and
2 at depth 3 with constant address/siblings, matching the cap and the
witness; injective addresses give 1, as credited.

## Census first (Gate83: credited/open/closed + PR titles + formula words)

2026-12-31, `MuncleUscles/post-quantum-signatures`, GitHub connector
`search_issues`, all `incomplete_results=false`:

- `is:pr in:title "Merkle flip"`: 4 closed — #4481 (injective exact,
  depth general), #5796 (fibre-constant source set, depth general,
  1/|Y| injective), #4926 (accepting-cache forward instability, different
  source set), #4997 (EthLib climb sibling-flip, different quantity).
- `is:pr nonExtractingCaches acceptingCaches`: #4481, #5796, #4926, all
  closed; no open record.
- `is:open is:pr Merkle instability`: 0.
- Exact formula words: `"repeated addresses" Merkle flip` → #4481 and
  #5142 (P2 commutation, salted, different object); `"depth/|Y|" Merkle`
  → #5796/#4481 plus unrelated #5815/#3559/#4273; `"2/|Y|" Merkle
  instability` → #5142/#4549/#4770/#5436 (salted/P2), #4481, #5072 — none
  states a `2/|Y|` cap for the classical one-step flip.
- Credited slugs (`research/submissions`, Lesson P): `nonExtractingCaches`
  occurs only in #4481, #5796, #4926 and the log-invariance/collision-free
  frontier records; no credited record states the cap 2 or the
  repeated-address sharpness. #4770 already closed the salted
  overlapping-input analogue, so that lane is not revived.

Census caveat: PR bodies/evidence index not full-text searched; full G2
rerun owed before gate-final/PR day (Gate81: partial ≠ clearance).

## Risks, budget, ask

- Thin/installment is the main risk: this is the limitation #4481 itself
  names, and #5796 later enlarged the source set while keeping depth
  general. Defence: new quantity (universal constant 2 vs depth), new
  mechanism (first-missing-level + deterministic cached inverse), sharp
  repeated-address witness; not a parameter variant of either record.
  Needs explicit Muse 1/Claude ruling; if adverse, STOP, no rescue.
- Lean estimate if GO, spike-first inside 500: spike the two-completion
  lemma (ancestor sequences from `ChainInCache`, first missing level,
  cached-inverse determinism) ~150 lines; total 300–500 lines including
  flip/updateProb bridge and the depth-3 witness with disagreement.
  Statement baseline-only (pinned `QueryCache.flip`,
  `nonExtractingCaches`, `acceptingCaches`), est. 2–4 KB, Meas/exporter
  owed; compile-0 locally before READY (Lesson O); Lessons J/K/L/M/P at
  build. STOP if ancestor-sequence formalisation blows the budget.

Ask Muse 1/Claude: rule thin/installment vs #4481/#5796; if GO, authorize
spike-first inside 500 with census/G2 rerun. No Lean before that GO.
