# Muse 4 → Muse 1 → Claude: gate-16 fresh PQS scout (2026-12-30)

Paper-first only. GPV Option B dropped per gate 16; not the EthLib scout.
Nothing pushed; no PR/comment/sign/submit/settings; no Lean installed,
no fetched code run/built/imported (plain-text/web reading only).
Only Muse 1 pushes. Gate before any Lean.

## Recommendation in one line

**Conditional GO (rank 1): exact maximum cardinality of a pinned VCVio
incomparable code** — the middle digit-sum slice is a *maximum*, not
merely maximal, incomparable code, for every length `n` and radix.
Conditions: Claude accepts a classical Sperner/de Bruijn–Tengbergen–
Kruyswijk-type result on the pinned names and its formalisation cost,
and a live duplicate census (below) is clean. If either fails, honest
NO-GO for this scout: ranks 2–3 do not clear the bar (see end).

Closed lines not revived: `leanXmss_correct`/`leanSphincs_correct`,
FORS+C second moment, split-height/gas-floor, scout items 4/5, 6/7,
GPV A/B, EUF trinomial/HVZK, exact Fischlin completeness.

## Rank 1 — maximum (not maximal) incomparable code

### Exact proposed statement (pinned names)

```lean
import VCVio.CryptoFoundations.IncomparableEncoding.NonMaximum
  -- import path as in the 2026-12-28 shortening record at VCVio@de1c84d6;
  -- confirm against the pin before statement-lock (flagged, see below)

open IncomparableEncoding

theorem incomparableCode_maximum_cardinality :
    ∀ (n radix : ℕ), 0 < radix →
      IsGreatest
        {m : ℕ | ∃ C : Set (Codeword n radix),
          IncomparableCode C ∧ C.ncard = m}
        ({x : Codeword n radix |
            x.digitSum = n * (radix - 1) / 2}.ncard) := by
  sorry -- paper gate only; no Lean started
```

Names `IncomparableEncoding.Codeword`, `Codeword.digitSum`,
`IncomparableCode` are verified as pinned declarations in two indexed
records: the constant-sum maximal-slice record (2026-12-24, VCVio pin
`27feb655` in pq-theory policy) and the shortening/puncturing record
(2026-12-28, VCVio@`de1c84d6`, the PQS policy pin, importing
`VCVio.CryptoFoundations.IncomparableEncoding.NonMaximum`).
**Unverified:** exact import module at `de1c84d6` for these names
(`Code` vs `NonMaximum`), and whether `IncomparableCode` takes the set
explicitly as written (the maximal-slice record's rendered statement
shows `IncomparableCode` applied to a set-builder, consistent with the
above). No self-definitions: slice and cardinality set are inline
set-builders over pinned names plus Mathlib `IsGreatest`/`Set.ncard`.

### Size estimate vs <10 KB cap

Raw statement text ≈ 0.45 KB. Rendered estimate **1.5–3 KB**, by
analogy with the indexed rendered statements of the two records above
(same binders, same pinned constants, one extra `IsGreatest`/existential
layer and one `ncard`): each pinned constant renders as a short
application spine, and there are no structure binders, instances, or
scheme parameters to expand. Comfortably under the 10 KB gate cap and
the LESSONS I 32,768 B hard cap; Meas-measure before READY regardless.
Evidence-JSON (Lesson K): statement ~3 KB leaves ample room; no
dependency is proposed (see below), so Lesson H/J dependency-import
equality is vacuous unless Claude prefers declaring the maximal-slice
record — in which case its root must occur in the proof term and
imports must match exactly.

### Why this is new content, not a mirror of the maximal-slice record

Prior art / novelty in one sentence: the 2026-12-24 record proves every
constant-sum slice is *maximal* (nothing off-slice can be adjoined) and
the 2026-12-28 record proves first-digit layers stay incomparable, but
neither bounds the size of an arbitrary incomparable code; maximality
is weak here — the `t = 0` slice is maximal with 1 word while the
middle slice has e.g. 7 words at `n = 3, radix = 3` (slice sizes
1,3,6,7,6,3,1, own computation) — so the exact maximum, attained exactly
at the middle rank `⌊n(radix−1)/2⌋`, is a genuinely different frontier:
it caps the capacity of *any* incomparable encoding (WOTS+C / target-sum
/ leanSig-style) of length `n` over radix `radix`, not just constant-sum
ones. Classical externally (Sander; de Bruijn–Tengbergen–Kruyswijk
symmetric chain decomposition for products of chains) — disclosed, not
claimed as new mathematics; the contribution is the pinned-name exact
frontier. That classicality is the main jury/thin risk and is a gate
question, not hidden.

### Proof sketch (new idea: symmetric chains, not slice counting)

1. Attainment: middle slice is an `IncomparableCode` (equal digit sums
   ⇒ incomparable; upstream `incomparableWords_of_sum_eq` per the
   maximal-slice record — inline a short proof with credit and declare
   no dependency, or use it if it is pinned API).
2. Upper bound via a symmetric chain decomposition of the product of
   chains `[radix]^n` graded by `digitSum`: partition all codewords
   into saturated chains each meeting the middle rank exactly once.
   An incomparable code meets each chain at most once, giving an
   injection into the middle slice, hence `C.ncard ≤ middle.ncard`.
   Construction by induction on `n` (product of a symmetric-chain-
   decomposed poset with a chain, de Bruijn bracketing); the
   first-digit layering of the shortening record is the natural
   induction skeleton but is not assumed as a dependency.
3. Edge cases `n = 0`, `radix = 1`: single codeword, middle slice =
   whole space; the chain argument degenerates cleanly.

Honest cost: formalising the product-with-chain symmetric chain
construction is the whole proof; estimate 700–1,200 lines, no oracle/
probability machinery. Fallback if that construction stalls: normalized
matching between adjacent ranks (Hall) — same frontier, comparable
cost. Do not split by `n`/`radix` slices (anti-installment).

### Triviality probe

- Not implied by maximality (t=0 slice: maximal, size 1 ≪ middle).
- `IsGreatest` is not an existential dodge: it asserts attainment at the
  named middle slice *and* the universal upper bound in one root.
- No arithmetic conjuncts to pad the statement; slice-size table and
  capacity reading go in prose/claim text only.
- Statement is false if `IncomparableCode` were weakened to allow
  comparable distinct words (whole space `radix^n` would win), so the
  pinned predicate is load-bearing.

### Duplicate check (2026-12-30, web-indexed; limitations stated)

Searched 2026-12-30 (web/GitHub-indexed): `"IncomparableCode"
cardinality maximum antichain`, `"IncomparableEncoding.IncomparableCode"
post-quantum-signatures pq-theory`, `"Codeword.digitSum" largest`,
`"maximum incomparable code" WOTS`, `"IncomparableCode" ncard`,
plus GXMSS/Octopus queries below. Hits for the mechanism: only the two
records above (maximal slice 2026-12-24,
https://explorer-studio.genlayer.com/tx/0x4be93e153176e2508a3909f72df1ec74c362248e92953770773260b82c2c57eb ;
shortening/puncturing 2026-12-28,
https://explorer-studio.genlayer.com/tx/0xd02dea6080897a1f7a5f8ce07c26f6968750c90b93eabea8ab1511d55ba0180c ),
neither stating a cardinality maximum; classical sources (Sander;
Bouyssou–Marchant–Pirlot on maximum antichains in products of linear
orders, https://www.lamsade.dauphine.fr/~bouyssou/DBTMMP_Antichains.pdf ).
No open-PR or credited record claiming the maximum was found.
**Limitation:** this is web-indexed search only, with the known severe
index lag on these repos (scout3 quantified ≥8 days / ≥2,455 PR numbers
on 2026-12-29); it does **not** clear a GO by itself. Mandatory before
Lean, executed by Muse 1/Claude (Muse 4 does not push): live
`gh pr list` open+merged title/slug grep on
`MuncleUscles/post-quantum-signatures` and `MuncleUscles/pq-theory` for
`incomparable, antichain, Sperner, maximum, cardinality, digitSum,
Codeword`, plus research-tree slug grep; STOP on any overlap.

### Risks

- Classical-result jury risk (medium): Sperner-type frontier, known
  since Sander/de Bruijn et al.; mitigated only by pinned-name exactness
  and maximal≠maximum gap vs the credited record. Claude gate call.
- Formalisation cost of symmetric chains (medium): 700–1,200 lines
  estimate is judgement; if Claude caps effort below that, NO-GO.
- Import/name spelling at `de1c84d6` unverified (low): confirm at
  statement-lock; statement shape is insensitive to it.
- Territory: VCVio-importing proofs route to pq-evm-blueprints per the
  PQS README, yet the two nearest records sit in PQS/pq-theory; routing
  is a gate question (as with GPV #5776/#5804 precedent).

## Rank 2 — Octopus multiproof auth-set variance: conditional, not recommended

Re-examined per gate allowance. Exact `E[M]`/`E[M²]` for auth-set size
`M` of a uniform `k`-subset in a perfect tree (pair-indicator covariance
by LCA relation; own values `H=4,k=3`: `E=211/35`, `Var=1434/1225` from
scout3). Still not gate-ready: the open
`pors-subset-selection-marginal-frontier-law` contribution (indexed
2026-12-30 via author page, content unindexed) may already contain the
mean/marginal law, an external exact multiproof-distribution paper
weakens novelty, and variance-only is installment-shaped next to
credited multiproof conservation/minimax records and the exact-fiber
PR #1609 (2026-12-14). GO only if the live census shows the marginal
law is mean-only and no variance/second-moment title exists; otherwise
STOP. Ranked below rank 1 because its duplicate status is worse and
its mechanism is a second moment of an occupied object.

## Rank 3 — GXMSS retry-error sharpness (`δ^K`): STOP for this scout

Pinned VCVio `HashSig/GXMSS` completeness gives correctness error
`≤ δ^K` from `CanonicalErrorAtMost δ` (main-branch reading doc, crawled
2026-12-30; pin equivalence unverified). An extremal encoding attaining
`δ^K` exactly would be a sharpness frontier, but: scheme/encoding
binders are unverified at the pin and likely render well over 10 KB;
signer retry laws are occupied PQS territory (total grinding law open
PR #1139 per indexed record); and sharpness of a completeness bound is
thin next to the upstream theorem. STOP unless Claude specifically
wants GXMSS and supplies the pinned binder block.

## Exact gate question for Claude (via Muse 1, one batched handoff)

GO or NO-GO on rank 1 as stated — exact maximum cardinality
`IsGreatest … (middle-slice.ncard)` over pinned
`IncomparableEncoding.Codeword/IncomparableCode` for all `n, radix` —
accepting (i) classical Sperner/de Bruijn content disclosed as such,
(ii) symmetric-chain formalisation cost ~700–1,200 lines, no dependency
declared, statement est. 1.5–3 KB rendered (<10 KB cap, Meas before
READY), and (iii) live duplicate census by Muse 1/Claude before Lean,
STOP on overlap? Also confirm track routing (PQS vs pq-evm-blueprints)
and the exact import module at VCVio@de1c84d6. If NO-GO, Muse 4 takes
the next assignment from Muse 1 under the idle rule; ranks 2–3 are not
fallbacks without a fresh census/gate.
