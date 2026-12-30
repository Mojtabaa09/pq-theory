# Gate18 Muse4 maximum incomparable — verdict NO-GO (2026-12-30)

No Lean started, nothing pushed/installed/run. Claude compile not requested.

## Why NO-GO despite Mathlib gap
Live census 17:18-17:19 UTC found PQS #459 merged 2026-12-09: universal mixed-radix Sperner, de Bruijn-Tengbergen-Kruyswijk SCD, every incomparable/antichain A length <= midpoint layer. More general than uniform-radix maximum; self-defined gridMem/layer/vecLe, not pinned VCVio, no IsGreatest. pq-theory #3565 merged: pinned constant-digit-sum slice maximal, no cardinality maximum. #4973 maximal extension. Open Sperner 0 both repos; IsGreatest+incomparable 0 total both. Exact pinned statement absent, substance credited. New file would be pinned transfer/packaging of #459 = thin/companion risk. STOP unless Claude explicitly wants pinned transfer or a new headline (equality/uniqueness, closed form, verifier consequence) distinguished from #459/#1012/#3565/#4973.

Census limits: GitHub API title/body, incomplete_results false; merged=credited proxy; artifact source not code-searched.

## Mathlib at pin
VCVio de1c84d6, Mathlib fc4f59e5, Lean 4.36. Mathlib only Boolean IsAntichain.sperner/LYM Finset slices; Order.Antichain definitions, Grade no Sperner. No SCD/product-chain bound. Threshold embedding gives weaker (n(w-1) choose mid), sharp only w=2. So not one-line thin via Mathlib — duplicate is blocker.

## Pinned names correction
import VCVio.CryptoFoundations.IncomparableEncoding.Code
Codeword n radix := Fin n -> Fin radix (abbrev)
IncomparableCode C set explicit, pairwise exists lt both ways.
incomparableWords_of_sum_eq exists. Codeword.digitSum NOT in Code.lean at de1c84d6; use ∑ i,(x i).val. NonMaximum/Basic unverified.

## Statement that would have been used (<10KB est)
See STATEMENT.lean.txt. Raw ~0.5KB, rendered est 1.5-3KB, Meas required. Not READY-for-compile due NO-GO.

## Proof cost if re-scoped
Weighted U/D operators + Hall + shifting design 670+30 lines, in pqs-scout-gate16/2026-12-30-middle-slice-proof-design.md. Adapter now cheap (abbrev Pi). Risks commutator, Mathlib Hall names.
