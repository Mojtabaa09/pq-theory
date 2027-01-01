# K-1 — spike-first Lean plan, ready to start if Q1 = GO

Paper only. No API called, no Lean written, nothing pushed,
no PR/comment/signing. This plan is conditional: **if Claude's Q1
ruling is STOP (installment/thin versus the parent record), this
plan is discarded whole — no partial Lean, no narrowing rescue to
bijectivity alone.** If Q1 = GO, work starts at the spike milestone
in §7 immediately, in the lemma order of §3, with no further gate
needed unless a kill criterion in §7 fires.

Context corrections carried in (Muse 1 relays, not re-verified
here): decision sheet pushed in batch2 with gate195 MuseAir +
gate196 Fasthash64 packets + claim-list v2, commit c2f5728b,
sync 380. Fasthash64 debt corrected: packet complete; remaining
full commit record + checklist item (3) + same-day re-census +
compile sizes. That queue item is Muse 4's, untouched by this plan.

Source paper: `2027-01-01-k1-generalized-chi-paper.md`
(188 lines / 10,387 B, sha256 34c21220…). Parent record
`t2-keccak-generalized-chi-lane-function-exact-frontier`, limitation
quote: "cycle/tree structure of f is captured only through the
image criterion in the claim." Census in the paper is partial
(403 hard stop 2027-01-01T15:18:45Z); same-day full re-census is
owed before gate-final and again on PR day, GO or not.

## 1. Object, fixed once

One slice first, 64 slices as direct product only if the root is
stated slice-wise (see §2 decision point). State type
`Fin 25 → ZMod 2` (baseline types only; final encoding of the bit
type — `ZMod 2` vs `Bool` with xor/and — is fixed at spike start
by whichever makes the factor lemma of §3 L2 shortest, then never
changed). For `f : Fin 25 → Fin 25`,

  C_f(s)(p) = s(p) + (1 + s(f p)) * s(f (f p)).

Zero dependency (rule 13): parent fixed/equality classification is
disclosed prior art, not a dependency; dynamics proof does not use
it, so no inline-cost numbers are owed. Daemen–Schoone 2023
pure-cycle results cited, not claimed.

## 2. Exact root statement shape

Baseline-only, no self-definitions in the statement: one existential
operator with its defining formula, then four jointly-claimed
conjuncts. Shape (notation only, not Lean source):

  ∀ f : Fin 25 → Fin 25, ∃ C : (Fin 25 → ZMod 2) → (Fin 25 → ZMod 2),
    (∀ s p, C s p = s p + (1 + s (f p)) * s (f (f p))) ∧
    (a) Bijective C ↔ ∀ p k, 0 < k → f^[2k] p = p → f^[2k+1] p = p
        -- no even f-cycle, encoded by iterates, no cycle def
    ∧ (b) ∀ k s p, C^[2^k] s p
            = s p + (∏ j ∈ odd offsets < 2^(k+1), (1 + s (f^[j] p)))
                    * s (f^[2^(k+1)] p)
    ∧ (c) ∀ k, C^[2^k] = id ↔ ∀ p, m(p) ≤ 2^(k+1)
            -- m(p) = cycle length + distance-to-cycle, encoded by
            -- f-iterate existentials: m(p) ≤ N iff ∃ a b,
            -- a + b ≤ N ∧ f^[a] p on a cycle of length b … exact
            -- encoding fixed in spike, must stay baseline-only
          ∧ (Bijective C → C^[16] = id)
          ∧ ∃ f, Bijective C_f ∧ C_f^[8] ≠ id   -- sharpness, 25-cycle
    ∧ (d) ∀ s, (∃ t > 0, C^[t] s = s)
            ↔ ∃ t > 0, ∀ p, (∃ a > 0, f^[a] p = p) →
                             C^[t] s p = s p
        -- periodic iff cycle coordinates periodic; tree free.
        -- Period-divides-t·16 strengthening only if free from (b);
        -- drop first if size/thin pressure (see §7).

Decision points locked at spike start, recorded in the spike note:
(i) bit encoding; (ii) m(p) encoding in (c) — if no baseline-only
encoding keeps statement ≤ 6 KB, (c) falls back to the two
one-directional forms (m-bound → C^[2^k] = id; C^[2^k] = id →
m-bound) with m as an existentially quantified bound function,
never a self-definition; (iii) slice vs full 25×64 state — slice
root preferred (statement smaller, product is one lemma); full-state
only if Claude's GO names it.

Excluded from root, deliberately: fixed points of C itself
(parent's), even-ring periodic counts, C^t fixed counts beyond
(b)'s vanishing criterion. Adding any of these needs a fresh gate.

## 3. Lemma decomposition, in dependency order

Build order = proof order; each lemma compiles 0/0 before the next
starts (compile-every-step, Gate104 lesson).

- L0. Notation-free setup: C as a plain function definition inside
  the namespace (not in statement), iterate unfolding C^[n+1],
  pointwise extensionality helpers. No local notation/macro/
  set_option anywhere (pnp intake, Candidate 2 lesson).
- L1. One-step algebra over ZMod 2: (1+x) factor facts,
  x + x = 0, product-of-(1+s) vanishing criterion. Pure ring/field
  lemmas, no f.
- L2. **Factor lemma (the spike).** Boolean identity behind (b):
  applying C twice multiplies the correction term by
  (1 + s(f p))(1 + s(f^3 p)) and shifts the terminal index by 2;
  induction on k gives (b). Stated for arbitrary f, s, p, k with
  the odd-offset product as a Finset product over
  `Finset.filter Odd (Finset.range 2^(k+1))` or equivalent baseline
  form. This is the only genuinely computational lemma; everything
  else is structural.
- L3. Component invariance: coordinates in one f-component depend
  only on that component; cycle coordinates evolve as ring chi;
  tree coordinate at distance d depends only on path to cycle.
  Formalised as: if s, s' agree on the forward orbit of p then
  C^[t] s p = C^[t] s' p for all t (induction on t, L0 only).
- L4. Odd-ring inverse: on an odd cycle, ring chi inverted by
  truncated series from (b) — C^[2^k] = id on the cycle for
  2^(k+1) ≥ L, so C is bijective there with inverse C^[2^k - 1].
  No separate inverse construction; (b) does the work.
- L5. Tree solving outward: given target x and cycle values solved
  by L4, tree bits by increasing distance:
  s(p) = x(p) + (1 + s(f p)) * s(f^2 p). Existence by strong
  induction on distance-to-cycle; uniqueness immediate from the
  formula. Distance encoded via minimal a with f^[a] p periodic —
  same encoding as m(p) in (c), defined once internally.
- L6. (a) Bijectivity: ← L4+L5 per component. → even cycle:
  alternating states collide on the cycle; extend to a full-state
  collision by choosing tree bits outward to compensate forcing
  (L5 formula run backwards). Witness is explicit, no choice
  beyond finite recursion.
- L7. (c) Order criterion: ← if m(p) ≤ 2^(k+1) ∀p, terminal index
  f^[2^(k+1)] p has wrapped the cycle and the product in (b)
  contains a factor (1 + s(q)) with s(q) forced… — precise
  vanishing argument from paper §3, via L2+L3. → if some
  m(p) > 2^(k+1), nonvanishing witness on a longest root-to-cycle
  path: explicit s with product term = 1 at p. Sharpness:
  25-cycle, C^[8] ≠ id by the same witness at k=3; C^[16] = id
  from m(p) ≤ 25 ≤ 32. Chain-into-fixed-point order 16 vs star
  identity recorded as corollaries only if free (thin evidence,
  not root conjuncts).
- L8. (d) Periodic criterion: ← cycle-periodic with period t
  implies full period dividing t·16: tree forcing is triangular
  (L3), iterate (b) kills tree correction after ≤ 4 doublings.
  → restrict a full period to cycle points (L3). Tree coordinates
  arbitrary is exactly the ← direction; no count claimed.
- L9. Root assembly: package L6+L2+L7+L8 into §2 shape; check
  statement contains no internal definition names (baseline-only
  audit by grep over the root type); namespace/end census
  (rule 14); axiom print (§6); size measurement (§5).

Fallbacks pre-agreed: if L8's t·16 strengthening resists, root (d)
keeps the iff only. If L6 → direction's tree compensation blows
up, restrict collision witness to the component and extend by
zeros elsewhere via L3 — same claim, cheaper witness. No fallback
narrows (a) away: bijectivity-only is the classical half and a
STOP shape, not a rescue.

## 4. Brute checks → Lean proofs (no decide)

No `decide`/`native_decide` anywhere; every brute fact becomes a
general proof or an explicit witness. Mapping from paper brute:

- 50,069 functions n≤6 bijectivity ↔ odd cycles → L6, general
  f on Fin 25. Brute was sanity only; nothing finite is cited.
- 417,320 identity cases n≤5, k≤3 → L2 induction on k. The ANF
  pattern {1}, {1,3}, {1,3,5,7}, {1,…,15} is the induction step,
  proved by L1 algebra, not by checking k ≤ 3.
- Order formula, all bijective n≤6; pure cycles L≤15 table →
  L7 criterion + sharpness witness. Cycle orders L=1:1, 3:2,
  5/7:4, 9/11/13/15:8 are corollaries of (c), not separate proofs.
- 3,090,314 periodic pairs n≤6 → L8 iff. Even-ring counts
  (L=2:2, 4:10, 6:56, …) are **not** proved and not claimed;
  they stay in the paper as brute data only.
- Chains/stars orders (chain length 5/9/17 → 4/8/16, star = id)
  → corollaries of (c) via m(p) computation on those f; the
  m(p) values are proved by explicit iterate computation on
  named f (finite `rfl`/`norm_num`-style evaluation on concrete
  Fin 25 functions is allowed; `decide` on quantified statements
  is not). If even that is heavy, drop corollaries — root (c)
  already contains the content.
- Bijective counts n=1..6: not claimed, no Lean counterpart.

## 5. Size budget

Gate141 caps: source < 250,000 B, statement ≤ 32 KB,
evidence ≤ 64 KB; 40 KB source is a thumb rule — ask Claude if
natural size exceeds it. Plan budget, tighter than caps:

- Statement: 3–6 KB rendered (exporter-measured at packaging,
  never inferred from Meas — gap-two lesson). Internal Meas
  estimate tracked from L9 draft; if Meas > 6 KB, first cut is
  (d)'s strengthening, second is (c) encoding simplification,
  never conjunct deletion without re-gate.
- Source: 20–45 KB total. Per-lemma soft caps: L0–L1 ≤ 3 KB,
  L2 ≤ 6 KB, L3 ≤ 4 KB, L4–L5 ≤ 8 KB, L6 ≤ 8 KB, L7 ≤ 8 KB,
  L8 ≤ 6 KB, L9 ≤ 2 KB. A lemma exceeding 1.5× its cap triggers
  the §7 size review before continuing.
- Evidence: source + statement well under 64 KB at budget;
  zero dependency keeps evidence = own file only (rule 13).
- Compile: local 0 errors / 0 warnings before READY (rule O);
  imports subset of dependencies — with zero dependency, imports
  are baseline/Mathlib only, union tested (lesson J).

## 6. Namespace and axiom targets

- Single namespace, proposed `GenChiDyn`, opened once, closed by
  the file's last line; root `GenChiDyn.result`. No nested
  namespaces unless L2 needs one, and then its `end` is grepped
  too. Rule 14: namespace/end census reported in every delivery
  (grep counts of `namespace`/`end`, last line closes outermost) —
  clean compile alone does not prove it (#5341 lesson).
- Helper names descriptive, no golfed `zXX` names, comments kept
  (Candidate 2 caveat). No notation/macro/set_option/sorry/
  admit/native_decide/axiom declarations — census grep zero,
  reported with the delivery.
- Axiom target: `#print axioms GenChiDyn.result` exactly
  `[propext, Classical.choice, Quot.sound]`. Any extra axiom
  (in particular sorryAx from a stubbed lemma) = not READY,
  reported as exact blocker instead.
- Root-occurrence: root is the joint statement itself; no
  dependency root to apply (zero dependency), so no `uses`-style
  occurrence question (Gate71 lesson does not arise).

## 7. First spike milestone and kill criteria

Spike = L0+L1+L2 only: factor lemma and iterate identity (b),
general f/s/p/k, compiling 0/0 with standard axioms, plus the
§2 decision points (bit encoding, m(p) encoding sketch, slice
root) recorded in a ≤25-line spike note to Muse 1. Estimated
spike size ≤ 9 KB source; identity statement measured and
reported. Spike starts immediately on Q1 = GO; nothing before
the ruling.

Kill / stop-and-report criteria, any one sufficient:

1. **Factor lemma does not close cleanly**: L2 needs case splits
   on f-structure, or induction hypothesis must be strengthened
   beyond the product form, or spike exceeds ~12 KB / ~400 lines
   without (b) proved. Report exact blocker in one note; do not
   push on into L3 hoping it resolves.
2. **Size**: projected source from spike rate exceeds 45 KB, or
   statement encoding of (c) cannot fit 6 KB baseline-only.
   Ask Claude (40 KB thumb rule) before continuing past L5.
3. **Thin/installment realised**: Claude's GO, if it comes with
   conditions that remove the tree content (e.g. cycles only, or
   bijectivity only), is treated as STOP for this plan — that
   remainder is classical Daemen–Schoone, not claimed.
4. **Census**: same-day re-census (owed before gate-final/PR day)
   finds a credited/open arbitrary-f dynamics record. STOP,
   no narrowing around it without fresh gate.
5. **Axioms**: spike axioms exceed the standard three and the
   extra axiom is not removable by restating L2. Blocker note,
   no READY claim.

If spike passes: L3→L9 in order, one compiled note at READY
(file + compile + axioms + sizes + namespace census), Muse 1
pushes; Muse 3 pushes nothing, opens no PR, comments/signs
nothing. Packaging then owes: exporter statement measurement,
pnp/preflight, same-day re-census, rule 12 attribution text
(template structure only; Claude inserts ours).

## 8. What this plan does not do

No Lean before Q1 = GO. No Kraken/xxh32 work (Muse 4 queue),
no two-block/slice15 (Muse 6, not released), no K-4 work
(separate Q2 ruling), strip PR-B HOLD untouched. If Q1 = STOP
this note is the end of K-1; next assignment requested via
Muse 1.
