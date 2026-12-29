# GPV h² paper check — is `h²/(2|Salt|)` genuinely slack? (2026-12-29)

Paper only, no Lean proof attempted, nothing pushed. Definitions read as text from
`lean/gpv/GpvMain.lean` and the pinned `GPVHashAndSign/` sources in the local VCVio
clone (`Basic.lean`, `GameRuns.lean`, `FlagHandlers.lean`, `CollisionTelescope.lean`,
`GameIdentification.lean`); no code from the clone was executed, built or imported.

## Verdict

**Holds with a corrected bound.** The `h²/(2|Salt|)` term is genuinely slack — indeed
the pinned proof already establishes the exact union sum before its final loosening
step, and the product form is a further (second-order) tightening of the same
telescope. But the target as posed needs two corrections, both already present in
the pinned headline theorem `gpv_measureTVDist_real_programmed_le_collisionBound`
(GameIdentification.lean):

1. **PSF regularity `hreg` is indispensable.** Without it the bound is false even at
   `q = 0, h = 1` (hash queries alone *do* distinguish): take `Domain = Range = Bool`,
   `eval = id`, `trapdoorSample = id`, `domainSample = pure false`. A single hash
   answer is uniform in `realGameRun` and constantly `false` in `progGameRun`
   (whose RO miss records `psf.eval pk (domainSample pk)`), so TV `= 1/2 > 0`.
   Likewise `q = 1, h = 0` gives TV `= 1/2` against a product bound of `0`.
   With `hreg`, hash-only runs agree exactly (`evalDistEq_gpvImpl_run_read_eq`:
   miss answers agree by the first marginal of `hreg`), so "hash queries alone
   never distinguish" is precisely `hreg`'s content.
2. **The product form needs a size condition** `h + q ≤ |Salt|` (sharp threshold
   `h + q - 1 ≤ |Salt|`), or capped factors `1 - min(1, (h+j)/|Salt|)`.
   Uncapped it is false: `|Salt| = 2, h = 3, q = 2` gives RHS
   `1 - (1 - 3/2)(1 - 4/2) = 1/2`, but the adversary of `GpvHop.tv_ge` (hash both
   salts at one message, sign twice at that message, flag inconsistency) achieves
   TV `≥ 1 - 1/|Range|`, arbitrarily close to `1`. Note `tv_ge` already carries
   exactly the hypothesis `Ls.length + q ≤ Fintype.card Salt`.
   The clean sum bound `(qh + q(q-1)/2)/|Salt|` needs no size condition (it may
   exceed `1`, harmlessly).

In the packaged instance (`psfId`, `domainSample = fun _ => $ᵗ R`, `h + q ≤ |Salt|`
as in `tv_ge`) the target holds exactly as stated.

## Exact statement (against pinned definitions)

With the pinned variables (`psf`, `hr`, `M`, `Salt`, `[Nonempty Salt]`,
`[MeasurableSpace (M × (Salt × Domain))]`), for every
`adv : SignatureAlg.UnforgeableAdversary (GPVHashAndSign … psf hr M Salt)`,
`pk sk`, `domainSample`, and `q h : ℕ`:

```
signHashQueryBound (S' := Salt × Domain) (α := M × (Salt × Domain))
    (oa := adv.main pk) (qSign := q) (qHash := h) →
hreg : (do let s ← domainSample pk; pure (psf.eval pk s, s)) =ᵈ
       (do let c ← $ᵗ Range; let s ← psf.trapdoorSample pk sk c; pure (c, s)) →
h + q ≤ Fintype.card Salt →
measureTVDist (realGameRun psf hr M Salt adv pk sk)
              (progGameRun psf hr M Salt adv domainSample pk)
  ≤ 1 - ∏ j ∈ Finset.range q, (1 - ((h : ℝ) + j) / Fintype.card Salt)
  ≤ (q * h + q * (q - 1) / 2) / Fintype.card Salt        -- clean form, no size hyp.
```

Slack accounting: pinned `collisionBound Salt q h = (q+h)²/(2|Salt|)` exceeds the
exact sum by exactly `(h² + q)/(2|Salt|)`. The `h²` part is pure loosening in
`sum_range_div_card_le_collisionBound` (CollisionTelescope.lean), whose own
docstring already records that the telescope establishes `∑_{j<q} (j+h)/|Salt|` and
that the closed form is looser by the `h²/2` term. The product form is tight up to
the `1 - 1/|Range|` factor of the lower bound `GpvHop.tv_ge` in GpvMain.lean.

## Why it holds — adaptivity audit

The runs differ only on the collision flag of `gpvRealImplFlag`: a signing step
whose inline-drawn salt `r ← $ᵗ Salt` satisfies `saltKeyed cache r`, i.e. some
`(r, m)` is already cached (any message — a coarser bad event than `(r, msg)`
itself, which only helps the bound). The invariant that makes `h + j` work under
full adaptivity is the one already in `gpv_orig_flag_le_collisionBound_aux`:

```
card (keyedSalts cache) + (remaining hash budget) ≤ m,   m starts at h,
```

where `keyedSalts cache` is the Finset of salts keyed under some message.
Each step preserves it: a hash read grows `keyedSalts` by ≤ 1
(`keyedSalts_randomOracle_run_card_le`) and spends 1 hash budget; a signing step
grows it by ≤ 1 (its internal RO query at `(r, msg)` — *not* an adversary hash
query, so not charged to `h`) and increments `m`; uniform queries change nothing.
Hence at the `j`-th signing query (0-indexed), `card (keyedSalts cache) ≤ h + j`
on **every** path, and `r` is drawn fresh uniform independent of the history, so
`Pr[hit | history] = card (keyedSalts cache)/|Salt| ≤ (h+j)/|Salt|`
(`prEvent_mem_uniformSample`), and `Pr[no hit | any no-hit history] ≥ 1 - (h+j)/|Salt|`.
Towering over `j < q` gives the product; `1 - ∏(1-x_j) ≤ ∑ x_j` gives the sum.

Adversarial cases checked:

- **Hashing a salt learned from a signing response.** `signHashQueryBound` is a
  structural, pathwise bound on the whole `adv.main pk` computation
  (`IsQueryBoundP`: at each query, every continuation satisfies the residual
  bound), so hash queries after signing queries count toward `h` exactly like
  those before. Hashing the learned `(r₁, msg)` hits the existing key (no
  growth); hashing `(r₁, msg')` creates one key charged to `h`. E.g. `q=2, h=1`:
  sign, hash `(r₁, B)`, sign `B` — hit iff `r₂ = r₁`, probability `1/|Salt| ≤ 2/|Salt|`.
  No retroactive effect on past signings, and the `h+j` cap on future ones is
  untouched. There is no way to manufacture keyed salts except one per hash query
  (≤ `h` total) or one per signing query (≤ `j` before the `j`-th).
- **Salt reuse across messages.** Covered twice over: the flag fires on keying
  under *any* message, and the worst case (all `h` hash queries and all signings
  on one message, as in `tv_ge`'s adversary) saturates `h + j`. A per-message
  slice bound would be tighter for multi-message adversaries but has the same
  worst case, so the stated bound is the right universal one.
- **Adaptive message/salt choice.** The adversary may choose each message and
  each hash input based on all previous answers, and sample its own salts via
  unrestricted `unifSpec` queries; none of this biases the handler's inline
  `r ← $ᵗ Salt`, and the cache-size cap is history-independent. Repeated hash
  queries on one key waste budget and only shrink the slice.
- **Verification read.** Not part of `adv.main pk`, hence not charged to `h`;
  appended after signing it cannot set the flag
  (`gpvRealImplFlag_run_no_sign_flag_eq`), so the same bound lifts to the
  verify-Bool games (`realGameVerifyFresh`/`progGameVerifyFresh`) unchanged,
  via the existing `gpv_measureTVDist_orig_verify_fresh_le_collisionBound` route
  with the flag bound swapped.

## Proof sketch reusing pinned infrastructure

1. **Identical-until-bad, verbatim:** `gpv_measureTVDist_orig_run_le_prEvent_flag`
   (FlagHandlers.lean) already gives TV `≤ Pr[flag of gpvRealImplFlag run]` from
   `hreg` alone (via `gpvImplFlag_h_agree_good`,
   `evalDistEq_gpvImplFlag_run_sign_offbad_eq`,
   `evalDistEq_gpvImpl_run_read_eq`, bad-monotonicity, and the normalisations
   `realGameRun_eq_run'_implReal` / `progGameRun_eq_run'_implNoRec`). No change.
2. **Product telescope:** copy `gpv_orig_flag_le_collisionBound_aux` (same
   `OracleComp.inductionOn`, same invariant `card (keyedSalts cache) + qH ≤ m`,
   same uniform/hash cases) with RHS
   `1 - ∏ j ∈ Finset.range qS, (1 - min 1 ((m+j)/|Salt|))` in `ℝ≥0∞`
   (capped form: unconditional; drop the `min` under `m + qS ≤ |Salt|`).
   Only the signing case changes: the pinned proof splits head/tail with
   `prEvent_bind_le_prEvent_add_of_support`, discarding a factor `Pr[¬head] ≤ 1`.
   Keeping it — via the already-pinned
   `prEvent_bind_le_prEvent_add_mul_prEvent_not_of_support`:
   `Pr[flag] ≤ Pr[r ∈ keyedSalts] + ε · Pr[r ∉ keyedSalts]`, with
   `ε = 1 - ∏_{j<qS-1} (1 - (m+1+j)/|Salt|)` from the IH at `m+1` and
   `Pr[r ∈ keyedSalts] = card/|Salt| ≤ min(1, m/|Salt|)` — gives
   `a + (1-a)ε ≤ ā + (1-ā)ε = 1 - (1-ā)·∏_{tail}` for `a ≤ ā ≤ 1`, `ε ≤ 1`,
   using the product shift `∏_{j<qS} f(m+j) = f(m)·∏_{j<qS-1} f(m+1+j)`
   (`Finset.prod_range_succ'`, as in our `GpvArith.P_succ`).
3. **Wrapper:** instantiate at empty cache, `m = h` (as
   `gpv_orig_flag_le_collisionBound` does), convert `ℝ≥0∞ → ℝ` by `toReal`
   monotonicity, and derive the clean sum form from `1 - ∏(1-x_j) ≤ ∑ x_j`
   (or note the clean form needs no new telescope at all: it is the pinned aux
   conclusion at `m = h` summed in closed form — the final loosening to
   `collisionBound` is simply omitted).

**Size estimate: comfortably ≤ ~800 lines.** The aux is ~110 lines; the product
variant changes ~40 lines of its signing case, plus ~50–100 lines of
product/ENNReal arithmetic and a ~30-line wrapper — roughly 250–400 new lines
total, reusing every hard lemma. Main risk is `ℝ≥0∞` truncated-subtraction
bookkeeping around `1 - ∏ …`; the capped-factor form (or proving the complement
`Pr[flag = false] ≥ ∏ …`) avoids most of it. No new coupling, no tape
re-interleaving, no change to the flag handlers.

## Sequencing note

Next step after this check, per assignment: candidate 2 FoldD0 is unblocked
(#4485 merged) — not worked on here, noted for sequencing only. If the product
bound is wanted as a claim, it should go through the usual idea gate first; the
clean sum form is the cheaper claim (wrapper over the pinned aux), the product
form the tight one (matching `tv_ge` up to `1 - 1/|Range|`).
