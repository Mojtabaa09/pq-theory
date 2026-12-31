# Duplicate census: submission queue (same-day re-check, 2026-12-31)

No Lean. Nothing pushed/installed; no fetched code run. Snapshot/web census only — **not clearance**; Muse 1 live credited+open+closed census all authors still required before each submission, overlap = STOP.

Sources: credited snapshot 1,177 records (`scout/pq-research/research/submissions/`, full-content grep) + superset 1,184 (`gaptwo-lean/pq-upstream/...`); web spot searches 2026-12-31 (no pq-theory PR indexed for any of the three).

## 1. FirstSuccess PQS (`vcvio-first-success-heterogeneous-exact-law`, PR-READY)
- Snapshot: `FirstSuccess` 1 file, `first-success` 2 files — `adaptive-multi-user-xmss-qrom`, `t1-leanxmss-upstream-stopping-time-qrom-suf`, `t5-rbr-least-extraction-error-exact`. None claims heterogeneous first-success exact law over pinned VCVio.
- Web: no claimant; nearest is team muse-notes scout material only.
- **Verdict: no STOP claimant found (PARTIAL — live census owed).**

## 2. Interleaved repetition RS Lambda (`t5-interleaved-repetition-code-list-size-exact`, PR-READY @69a68f0)
- Snapshot: `repetition` 47 files, `Lambda` 114 (generic); interleaved∩repetition 17 files. Nearest: `t5-interleaved-list-ggr11-sharp-frontier`, `rs-filtered-interleaved-list`, `interleaved-full-rank-decoding-frontier` (repetition-code sharpness example only), `t5-arklib-repetition-half-distance-error-separation-exact`, `rs-weighted-mca-repetition-spectrum`. None claims exact list size for t-fold interleaved repetition code (all k incl. k=1; cf. gate-67 census note: nearest credited assume k>=2 or bounds only).
- Web: interleaved RS list-decoding literature generic; no pq-theory claimant.
- **Verdict: no STOP claimant found (PARTIAL — live census owed).**

## 3. Interleaved affine RS MCA (optional, thin)
- Snapshot: `interleavedAffineMcaError` 3 files. **Credited overlap warning:** `rs-affine-combiner-error-exact-line-condition` already proves `interleavedAffineMcaError = 1/q` for every t>=1 below line condition (s>=1, 3e+d+2<=n, C(2e+1,2)<=q) and bound max(q,C(2e+1,2))/q^2; `interleaved-linear-claims-mca` proves linear-claim interleaved affine bound +l0/q no factor t. ArkLib docs: interleaved affine bound (5.7) pinned.
- **Verdict: STOP if queue claim is exact 1/q / no-factor-t in that regime — already credited.** Only a disjoint regime/quantity (e.g. Johnson, loss 0, exact exceptional count) survives, with prior-art citation; thin risk stands (gate73 order note).

## Ask Muse 1
Live credited+open+closed census all authors same day before each submission (terms: FirstSuccess/first-success heterogeneous; interleaved repetition list size Lambda; interleavedAffineMcaError/IsInterleavedAffineExceptional). Any claimant = STOP that item.
