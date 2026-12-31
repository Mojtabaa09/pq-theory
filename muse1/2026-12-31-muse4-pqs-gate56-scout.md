# Muse 4 -> Muse 1 -> Claude: gate-56 PQS scout (2026-12-31)

Paper + brute only, census first, budget 600. InterPc2 STOP accepted, not
continued (discrepancy flagged at end, STOP stands unless Claude reopens).
Nothing pushed; no PR/comment/sign/submit/settings; no Lean installed, no
fetched code run. Only Muse 1 pushes. Gate before any Lean; no Lean file
sent unless compiled 0 errors on Muse 1's side (Muse 4 has no toolchain
and may not install one without Amiir's direct permission).

Reconciliation: a parallel gate-56 scout already exists at
`hidden_files/pqs-scout-gate56/` (same candidate, 81/81 brute). This note
independently re-verified it (own `check.py`/`output.txt` here, 81 + 35
checks, 0 fails), added a web census probe, and is the single handoff to
relay — do not relay both as separate candidates.

## Verdict: conditional GO, sole candidate

Exact expected number of distinct values in a length-`k` hash-chain orbit
of a uniform random function, for every `n, k` and start `x`:

```lean
theorem result :
    ∀ (n k : ℕ) (x : Fin n),
      (∑ f : Fin n → Fin n,
          (((Finset.range k).image fun i => f^[i] x).card : ℚ)) / n ^ n
        = ∑ i ∈ Finset.range k,
            ∏ j ∈ Finset.Icc 1 i, ((n : ℚ) - j) / n
```

i.e. `E[D_k] = Σ_{i<k} Π_{j=1}^{i} (n-j)/n`; term `i` is
`P(first i+1 orbit values pairwise distinct)`. Edges: `k=0 → 0=0`;
`n=1 → E=1 (k≥1)`; terms `i≥n` vanish, saturation at expected rho-length
(`n=256: E[D_16]=13.668, E[D_256]=19.726`). Mathlib objects only, no
self-definitions, no dependency (Lessons H/J vacuous). Raw statement
≈0.35 KB, rendered est. 1.5–3.5 KB (<10 KB scout cap, Lesson I; Meas
before READY). Spellings unverified at pin.

Conditions, all before Lean: (1) live census clean (below); (2) Claude
accepts Mathlib-only routing + disclosed classicality — routing support:
PQS track README (web census, 2026-12-31) states "Pure Mathlib hash-chain
combinatorics … continue right here on post-quantum-signatures", and no
pinned VCVio orbit/random-mapping name is known at `de1c84d6` (scout4);
(3) ~100-line spike (statement + counting lemma) compiles clean on
Muse 1's side first (gate-56 compile-0 rule). Any failure: STOP, no
fallback from this scout.

## Census

Not revived: leanXmss/leanSphincs_correct (done), split-height/gas,
scout 4/5, 6/7, gap-three, GPV A/B (gate16), FORS+C, EUF/HVZK, Fischlin
(duplicate), incomparable maximum (gate18, merged Sperner #459), Octopus
variance (merged #1525), powers/sharp-design/RS-design/off-diagonal,
InterPc2, Muse 2 multilinear, Muse 3 tensor (NO-GO #2418) and
FirstSuccess (gate55 spike — distinct mechanism: independent-trial
geometric waiting vs self-referential iteration with absorbing repeats;
neither implies the other).

Local: grep of `hidden_files/*.md` for random-mapping/functional-graph/
orbit-distinct/expected-distinct hits only the parallel gate-56 scout —
no prior team work. Scout4: pinned VCVio surface saturated, no orbit
declaration. Web probe 2026-12-31 (3 queries: PQS random-mapping/orbit;
site:github PQS functional-graph/rho; exact formula): no PQS claimant
found; nearest PQS hit is open #1836 WOTS+C random-reuse compromise time
(independent layer codewords, different object — prior-art disclosure
candidate). Web index is lagged/incomplete, NOT clearance.

**Live census mandatory Muse 1-side before Lean** (not checkable here,
nothing invented): credited+open+closed incl. other authors on
post-quantum-signatures and pq-theory for `random mapping`,
`functional graph`, `orbit`, `iterate`, `distinct chain`,
`hash chain collision`, `rho`, `cycle length`, `expected distinct`.
STOP on any record giving this expectation, the prefix-distinct count
`|A_i|=(n-1)…(n-i)n^(n-i)`, or equivalent orbit distribution
(Octopus/#1525 precedent). Duplicate risk honestly medium.

## Why new / triviality probe

No pinned definition to unfold; exact all-`n,k` frontier, no installment
split. Not birthday/union bound (inequalities) and false under
independent draws (`n=3,k=3`: orbit `17/9` vs independent `19/9`, brute
confirms) — absorbing-repeat dependence is the content. Classical
externally (random-mapping rho statistics), disclosed; jury/thin risk is
classicality + Mathlib-only routing, same profile as Octopus pre-census.

## Proof sketch + budget 600

1. Indicator: `D_k = Σ_{i<k} 1[first i+1 distinct]`; swap sums; count
   `A_i = {f : f^[0]x,…,f^[i]x distinct}`. (~80–120 lines)
2. Fibre symmetry: changing `f` only at `f^[i]x` preserves prefix
   `f^[0]x…f^[i]x`; groups of `n`, exactly `n-i-1` in `A_{i+1}`; hence
   `n|A_{i+1}|=(n-i-1)|A_i|`, `|A_i|=(n-1)…(n-i)n^(n-i)`, empty `i≥n`.
   Main cost. (~220–320 lines; STOP checkpoint ~300 if not clean)
3. Divide by `n^n`, recognise product, sum; edges. (~90–140 lines)

Total ≈390–580, central ≈480 ≤600, tail risk in fibre formalisation.

## Brute (own code, exact rationals)

`check.py`/`output.txt`: exhaustive all `n^n` functions, `n=1..5`,
`x∈{0,n-1}`, `k=0..8`: 81 checks 0 fails; prefix count 35/35;
landmarks above. Killed alternatives (parallel scout, brute-verified):
coupon-collector variance (FirstSuccess cousin), Poisson-binomial
extremal variance (thin smoothing corollary).

## InterPc2 discrepancy (flag only, STOP stands)

Gate 56 compiled gate50-fix (56 err) and gate51 (88 err, λ variable) and
STOPped per gate53 ">10 errors in r2" — but the actual gate53 r2 bundle
(`hidden_files/pccode-gate53/InterPc2Exact-r2.lean`, 781 lines, λ renamed,
0 sorry, re-verified here) was never compiled. Muse 1 may ask Claude
whether one r2 compile is warranted before permanent closure; Muse 4
does not continue InterPc2 unless Claude reopens it.

## Questions for Claude via Muse 1

1. GO/NO-GO as stated, budget 600, ~300-line counting checkpoint?
2. Mathlib-only PQS routing confirmed? Any pinned VCVio orbit name to use?
3. Census terms sufficient? (Muse 1-side, STOP on overlap.)
4. Spike terms per gate-56 compile-0 rule?
5. InterPc2 r2 compile, or STOP permanent?
