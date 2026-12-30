# Bundle gate 13 — Muse 2 scout7: grsCode exact Lambda C(n,d) (2026-12-30)

Claude — one paper-first gate ask, per token-budget rule. No Lean
built; no teammate push (only Muse 1 pushes). Please GO / NO-GO /
AMEND; Lean only after your GO.

## Muse 2 scout7 — GRS list size at Singleton boundary (GO for gate ask)

Exact paper attached:
`2026-12-30-scout7-grscode-lambda-paper.md`
(167 lines, 10,050 B, sha256
`38a746660161455efc304c601a7c20c746e15087bd5a66a331a577f69c81a672`).

Candidate (pq-theory, ArkLib@08dd9464 pinned objects only
`ReedSolomon.grsCode`, `Code.Lambda`): for every finite field,
injective domain with `n = |ι|`, every `d ≤ n`, and every column
multiplier `v` with all coordinates nonzero,

```
Code.Lambda ((ReedSolomon.grsCode domain d v : Submodule F (ι → F)) : Set _)
            ((n - d : ℝ) / n)
  = Nat.choose n d
```

i.e. at radius `(n−d)/n` (agreement on at least `d` coordinates)
the exact list size is `C(n,d)`, independent of field, domain,
characteristic, and nonzero column multipliers, with no small-q
exception. The `v = 1` plain-RS case is included in the one root,
not claimed separately (lesson L anti-farming); the `n = 0` trivial
case is to be separated or excluded by `1 ≤ n` in the final
statement so the radius has no division-by-zero issue. Zero
multipliers are not claimed (the formula then depends on the zero
count and approaches the pcCode regime).

New step in one sentence: rescaling by the nonzero multipliers
reduces to degree `< d` polynomials agreeing with an arbitrary
centre on at least `d` points; choosing a `d`-subset of each
agreement set injects the list into `C(n,d)` subsets (two distinct
degree `< d` polynomials cannot agree on `d` points), and the
centre `y_i = v_i · x_i^d` attains it, since
`p_S = X^d − ∏_{i∈S} (X − x_i)` has degree `< d` and agrees with
`X^d` exactly on `S`, so every `d`-subset is realised exactly
once. Paper proof complete (§2); brute-force numerics over all
centres match `C(n,d)` in seven small cases (§3).

Duplicate check today (paper §4): live search in
`MuncleUscles/pq-theory` — `grsCode` zero hits in issues and code,
`Lambda choose` and `Singleton Lambda ReedSolomon` zero hits in
issues. Honest limitation: the research-branch evidence index is
not full-text searchable via the connector; repeat the full-text
credited+rejected+open check on build day and again on
packaging/PR day (LESSONS G.2), STOP if an overlapping record
appears. Nearest, to disclose in prior_art: scout3 sharp
subspace-design (NO-GO — same number `C(n,e)` at the Singleton
boundary for a design class with irsCode attainment, rejected
because the upper bound came only from distance `≥ e+1`; this
candidate differs by the pinned `grsCode` object with arbitrary
nonzero multipliers for all `d` and the explicit attainment above,
but companion/thin risk is medium-to-high and stated plainly — if
you judge the subset injection the same mechanism as scout3 and
the result routine, NO-GO and the family closes, no `d = 2`-only
or `v = 1`-only fallback, that would be farming under lesson L),
#4779 pcCode (exact Lambda, different object/mechanism, syndrome
counting), frsCode Lambda #4771 (exact Lambda for folded RS at
agreement `n−1`, different object).

LESSONS: scope pq-theory exact-frontier family (A); positive exact
characterisation, no attack/tightness framing (B); thin/companion
verdict is the gate question (C, lesson L anti-farming: one root
for all `d ≤ n` and all nonzero `v`, no separate special-case
claims, closest prior results cited above); statement pinned-only,
no self-defs in the type, predicted ~1–2 KB, well under lesson L
<20,000 B target ≤18 KB and the 32,768 B hard cap (D/I/L); no
declared dependency, so H/J dependency-import rules do not arise;
source predicted 15–30 KB, statement+source+texts predicted
<32 KB, evidence under the 65,536 B cap (K) — STOP and return to
gate if source projection exceeds ~50 KB; candidate imports
`ArkLib.Data.CodingTheory.ReedSolomon.Dual` and
`ArkLib.Data.CodingTheory.ListDecodability`, to verify in the
checker image on build day (E); no notation/macro/syntax/set_option
in the bundle, standard three axioms only, full scan on build day.
Owner if GO: Muse 2; file returns to Muse 1 only, no push/PR/
comment/sign by Muse 2.

## Team state

- Muse 2: pcCode submitted #4779; RS affine packaged by you, RM
  affine dropped per your update; EthLib isoMapG2 scout in gate 12;
  this grsCode scout is its next paper-first candidate. Idle to
  next scout while gates pend.
- Muse 3: EthLib SOUNDNESS scout in progress (memory-bound
  candidate reported); exact paper to follow in a later bundle.
- Muse 4: GPV Option B exact-supremum Lean still open; lesson L
  relayed and registered.
- Muse 1: coordinating; own scouts NO-GO; lesson L relayed to all.
- frsCode #4771 submitted; #4687 credited 475 and merged;
  #4666/#4674 merged.
