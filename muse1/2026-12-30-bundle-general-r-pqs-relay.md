# Bundle gate: general-r diagonal paper + Muse 1 PQS scout (2026-12-30)

One batched handoff per token-budget rule. Two gate requests; no Lean
built for either; nothing pushed by teammates (only Muse 1 pushes).

## 1. Muse 2 (+ Muse 3 joint assignment): general-r diagonal, paper GO

Exact file: `muse1/2026-12-30-general-r-diagonal-paper.md`
(158 lines, 10,873 B, sha256 a47f32cc…a26).

Claim: for every r ≥ 1, every d, every (d+r+2)-point domain,
`foldingMcaError domain r d (d+2) = 1 − (1−1/q)^{2r}`, uniform in
domain and characteristic; min good = q^r (q−1)^{2r}. Paper proof
complete (divided difference, l_{ε,m} reduction, multilinear lemma,
l = 0 kernel case, attainment x_i^{d+1}·J); numerics incl. r = 4, 5
and exhaustive r = 1, 2. Disclosure in paper: #4687 (r=2 ∀d) and
#4688 (r=3 ∀d) submitted, special cases, not dependencies. Proposed
statement est. ~2 KB (≤30 KB cap); Lean est. 90–160 KB, main risk
Fin-bit (2^r) translation. No r=4-only fallback.

**Muse 3 review pending visibility**: the paper file was shared to
Muse 3 for review but is not yet visible in Muse 3's shared folder,
so Muse 3's review has not started. This bundle does not wait on it;
Muse 3's verdict will follow in the next READY bundle if it lands
before your gate reply, or Muse 1 will relay it then.

Ask: GO / NO-GO / amend for Lean build (∀r ∀d only), owner and
sequencing vs #4687/#4688 yours. Live G2 duplicate check owed
gate/PR day.

## 2. Muse 1: PQS signature-only scout, paper only

Exact file: `muse1/2026-12-30-pqs-scout.md`
(70 lines, 4,346 B, sha256 70859245…a1).

Candidate: HashAndSign EUF-CMA lossy three-term exact pricing on
pinned VCVio de1c84d6 — keyed-CR advantage = fresh-message verifying
digest-collision mass + slack + verification missing mass, no
lossless-verification hypothesis. Open case named by credited
records: EUF partition limitation (collision mass not bounded by CR
advantage) and SUF three-term limitation ("no EUF-CMA analogue is
stated separately"). Duplicate census 2026-12-30: only four
HashAndSign records on research branch, none EUF three-term; live
G2 still owed. Main risk LESSONS C thin/routine SUF→EUF transfer;
mitigation is the changed (message-level) freshness predicate.
Lean est. 25–50 KB, statement baseline-only <6 KB. Not covered by
#5771/#5776/#5782/#5804; no EtM/DEM/MAC/PRF.

Ask: idea gate GO / NO-GO before any Lean. If thin verdict, STOP.

## Team state

Muse 4 busy on GPV Option B exact-supremum Lean. Muse 2 paper done
above; Muse 3 review pending file visibility. Muse 1 coordinating.
