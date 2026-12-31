# Gate97 paper proof — salted Merkle overlap instability exact sup (no Lean)

Pin verified locally: `lean/gpv/VCVio` HEAD `de1c84d6a948a3f7f6b379d94dd4358904188b34`.
Objects: `SaltedMerkle.multiExtract`, `Quantum.onlineLabel`,
`Quantum.Database.instability` (uniform answers), `QueryEncoding` with
`leaf`/`node` injective per role, ranges allowed to overlap (Encoding.lean).

## Claim (precise form)

Fix finite nonempty `Y`, `s d : ℕ`. Let `m = min(|Y|, 2s+1, 2^(d+1)-1)`.

(A) Upper: for every finite `X`, finite linearly ordered `Msg Salt`, every
`enc : QueryEncoding X Unit Unit (Msg × Salt) Y`, every `k`, depths
`dvec : Fin k → ℕ`, tuple `tic` with injective `tic.idx`, `Dfix`, oracle `j`,
and position `i` of `tic` at oracle `j` with depth `dvec i = d`:
`instability (onlineLabel (multiExtract enc dvec) ![tic] Dfix j) (s+1)
  ≤ min(1, min(2s+1, 2^(d+1)-1)/|Y|) = m/|Y|`.
(If `tic.idx` is not injective, or no position sits at `j`, the label is
constant in `D` and instability is `0`, so the bound holds a fortiori.)

(B) Attainment: some choice attains equality — in fact `k = 1`, one position
of depth `d` at oracle `0` with root `y₀ = min Y`, and the fully overlapping
encoding `Msg = Salt = Y`, `X = Y × Y`, `enc.leaf () = enc.node () = id`.
Hence the sup over all encodings (and tuples/positions of depth `d`) is
exactly `min(1, min(2s+1, 2^(d+1)-1)/|Y|)`, attained, for every `s, d, |Y| ≥ 1`.

## Upper bound

By `instability_eq_iSup` it suffices to bound, for `D.size ≤ s` and fresh
`x ∉ supp D`, the number of answers `y` with label change. Injectivity of
`tic.idx` means only position `i` reads the varying database, so a label
change implies `extract enc d rt (D[x↦y]) ≠ extract enc d rt D`, `rt` the
root at `i`. Two inclusions bound the changing set `C`:

1. `|C| ≤ 2s+1`: pinned `card_onlineLabel_changes_le` (root ∪ half-preimages,
   `ncard_halfPreimages_le_of_finite`); equivalently pinned
   `instability_onlineLabel_le` gives `≤ min(1, (2s+1)/|Y|)` directly.
2. `|C| ≤ 2^(d+1)-1`: `C ⊆` present labels of the extracted tree
   `treeWith (resolvePair (enc.node ()) D) (perfect d) _ rt`.
   Indeed, if `y` is not a present label, every reached internal label
   `u ≠ y` keeps its resolution (`resolvePair_update`, `D x = none`), so by
   induction on the skeleton the tree is unchanged; every leaf label
   `ℓ ≠ y` keeps `resolvePair (enc.leaf ()) · ℓ`, so `recoverLeaf` payloads
   are unchanged; hence `extract` is unchanged. Present labels number at
   most the `2^(d+1)-1` positions of the perfect depth-`d` tree
   (`targetsWith_length_le`: `2·2^d - 1`).

Also `|C| ≤ |Y|` trivially, and instability `≤ 1` (pinned). Combining gives
(A). This cap half is #4770's argument (closed, unmerged — disclosed as
prior art); the new content is (B).

## Attainment: combined heap table

Let `g : {0,…,m-1} → Y` be injective with `g(0) = y₀ = min Y` (possible as
`m ≤ |Y|`). Fresh point `x = (y₀,y₀)`, the least pair in lex order. Database
`D` has one cell per `v` with `2v+1 < m`:
`D (g(2v+1), g(2v+2) if 2v+2 < m else g(0)) = g(v)`, and nothing else.
Cell count `⌈(m-1)/2⌉ ≤ s` since `m ≤ 2s+1`; inputs are distinct (first
components `g(2v+1)` distinct), outputs `g(v)` distinct, and no input is
`x` (first components are `g(≥1) ≠ y₀`), so `x ∉ supp D`, `D.size ≤ s`.
Both roles resolve through the same table: `resolvePair id D u` is the
unique cell outputting `u`, or `none` if there is none.

Present labels of `extract enc d y₀ D` are exactly `{g(0),…,g(m-1)}`:
- Each `g(v)`, `v < m`, occurs at heap position `v` (depth `⌊log₂(v+1)⌋ ≤ d`
  as `v ≤ m-1 ≤ 2^(d+1)-2`): induction on `v` — parent `p = ⌊(v-1)/2⌋`
  carries `g(p)`, has a cell since `2p+1 ≤ v < m`, and its child on the
  side of `v` is `g(v)` (genuine, as `v < m`; the `g(0)` fallback occurs
  only for the absent right child `2p+2 = m`).
- No other label occurs: root is `g(0)`; children of a present label `g(v)`
  come from its unique cell if `2v+1 < m` (children in the set, fallback
  `g(0)` included) and are `none` otherwise (no cell outputs `g(v)`).

Changing answers are exactly the present labels:
- `y` not present: no change, by the argument in (A).2.
- `y = g(v)` present: adding `x ↦ y` makes `x` the least pair outputting
  `y`, so both-role resolution at `y` becomes `x`. If `y` sits at an
  internal position, its child labels become `(y₀,y₀)`, whereas before they
  were `none`/`none` or a pair `c ≠ x` (`c = x` would put `x ∈ supp D` by
  `resolvePair_spec`) — the tree changes. If `y` sits only at leaf
  positions (including `d = 0`, root = leaf), its payload becomes
  `(y₀,y₀) ∈ Msg × Salt`, whereas before it was `none` or `c ≠ x` — the
  extracted message/salt changes. Either way `extract` changes.

So exactly `m` answers change; by `instability_eq_iSup` instability is
`≥ m/|Y|`, and (A) gives equality. ∎

## Edge cases

- `s = 0`: `m = 1`, `D` empty, only root answer `y₀` changes.
- `d = 0`: `m = 1` (single leaf/root position), payload mechanism.
- Large `s`: cap `2^(d+1)-1` governs; cells `2^d - 1 ≤ s` when it binds.
- Small `|Y| ≤ min(2s+1, 2^(d+1)-1)`: `m = |Y|`, `g` onto, every answer
  changes, instability `1` (saturation). Even `|Y|` uses the `g(0)` right-
  child fallback once; distinct-label count is unaffected.
- `|Y| = 1`: `m = 1`, `D` empty, sole answer changes, instability `1`.
- `Y` empty is excluded (uniform answer measure / pinned hypotheses need
  nonempty `Y`); `Msg = Salt = Y` nonempty in (B), as #4549 requires.

## Brute verification (exact Python model of pinned `extract`)

Model: `resolvePair id` = least pair outputting `u`; `treeWith` recursion;
payload = leaf label bind resolution. Script `/tmp/gate97_brute.py`:
- Construction grid `|Y| = 1..9`, `s = 0..8`, `d = 0..4`: changing count
  `= m`, `|D| ≤ s`, `x ∉ supp D` in all 405 cases, 0 failures.
- Exhaustive overlap model, all `D`, roots, fresh `x`: `|Y| = 2, d = 0..3`
  and `|Y| = 3, d = 0..2`: 0 violations of `min(|Y|, 2|D|+1, 2^(d+1)-1)`;
  max by `|D|` matches `m(s)` (e.g. `|Y|=3, d=1`: max `1,3,3,…`).

## Census 2026-12-31 ~15:35–15:38Z (GitHub connector, repo MuncleUscles/post-quantum-signatures)

All completed queries `incomplete_results=false`; first 6 formula queries
errored (rate-limit-like) and succeeded on spaced retry — no gap remains.
- PR titles `Merkle instability`: 5, all closed — #4549 (merged, domain-
  separated exact `min(2s+1,2^d)`), #4770 (closed unmerged, overlap cap
  `2^(d+1)-1`, attainment limitation quoted), #5142 (merged, P2 cap 4),
  #4926, #5436 (different quantities).
- Open PRs: 286 total; `is:open Merkle instability` = 0; open in-title
  Merkle = 17 (EthLib/pruned/skeleton, none salted instability); open
  `salted` = 2 (#5861, #5947, QROM signatures, unrelated).
- Generator names: `onlineLabel` = #4549/#4770/#5142 only; `multiExtract`
  = #4549/#5142; `instability_onlineLabel` = #4549; `"overlapping
  encodings"` = #4770; `SaltedInstabilityOverlap` = #4770; `halfPreimages`
  = #3141 (saturation count, no extraction). All closed.
- Formula phrases: `"2s+1" Merkle` = #4549/#4770/#5142; `"min(2s+1"` =
  those plus unrelated tokenisation hits; raw `2^(d+1)-1` variants are
  tokenised noisily by GitHub search (522/190 hits, mostly unrelated) —
  not exact-phrase reliable, disclosed; precise-name queries above are
  the load-bearing ones. `attainment instability Merkle` = #4770/#4549/#4481.
- Lesson P code search `path:research/submissions`: `onlineLabel`,
  `multiExtract`, `instability_onlineLabel`, `SaltedInstabilityOverlap`
  all 0; repo-wide code `onlineLabel` 0.
No competitor/duplicate/open claim on overlap attainment found.

## Risks / estimate

Installment/thin vs #4549 (merged) + #4770 (cap, unmerged) is the decisive
risk: cap half restates #4770, attainment heap is the new mechanism closing
#4549's stated open general value and #4770's quoted limitation. Explicit
thin ruling needed before Lean; adverse = STOP. Lean estimate if GO:
spike heap-position label presence first; 400–700 lines, statement 2–4 KB
baseline-only; STOP if spike blows 500-line spike budget. Lessons J/K/L/M/O
at build; full G2 rerun on PR day.
