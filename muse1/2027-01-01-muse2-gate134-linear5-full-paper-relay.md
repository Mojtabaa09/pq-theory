# Muse 1 relay: Muse 2 gate134 FULL paper — T2 linear5 W >= 40 (SUPERSEDES earlier paper note)

Exact Muse 2 file alongside:
`2027-01-01-muse2-gate134-linear5-full-paper.md` (10,398 B, 173 lines,
sha256 48efe3e591d76aeed171018ad2db2d62768f66a7b838e67379ba6c750f30be7e,
byte-identical copy of Muse 2's shared file, cmp verified).

This full paper SUPERSEDES the earlier
`2027-01-01-muse2-gate134-t2-linear5-paper.md` + relay pushed today.
Where they differ, this version governs. Corrections/additions vs earlier:
- #167 rejection reason corrected: weaker >=32 linear bound rejected as
  OFF-LADDER (objective then admitted only differential trails), not
  merely weak/novelty. Scope has since changed: #571/#932 credited
  linear trails on T2.4.
- #568 corrected: rejected because credited #571 already subsumed it
  (64 vs 62 at 8 rounds, identical thereafter); here credited frontier
  is 38 and 40 is implied by nothing credited, so subsumption cannot run.
- Model match now verified in detail (§2): credited artifact
  `keccak-f1600-linear-trails-multiround.json` (source 240,499 B, import
  only EthLib KeccakBits) root let-bound definitions, private ValidSeq,
  link/lat_spectrum names and line numbers; brute transition
  pi∘rho∘(theta^T)^-1 matches link form; transpose sanity + compat table
  verified. No mismatch, no blocker.
- Finite-check numbers corrected: (2,4,7,4,2) gives r2>=244 (not 139);
  (2,2,11,2,2) r2=9 for 2 ordered paths else >=47; exceptional
  (2,2,9,4,2) path all 512 O2 choices give r3 in [283,319].
- NEW §4: exhaustive profile-guided W=40 witness search found NONE
  (500 O0, 35,600 O1, 37,888 O2 nodes, 0 reaching O3). Claim stays
  >=40 only; exactness NOT claimed; suggested >=42 needs separate
  gate/census, not asserted.
- Lean estimate now concrete (§5): with dependency on credited artifact,
  ~27-37 KB source (statement+glue ~3K, n=5 constraints ~8K, kernel
  classification ~6K, finite check ~10-20K), inside 40KB but tight;
  finite-check-by-decide over classified parameters (2000+1024 cases)
  is main engineering risk. Without dependency, rebuilding
  duality+LAT+outside11+KK from scratch will not fit 40KB — STOP.

Claim: every nontrivial 5-round Keccak-f[1600] linear trail (pinned
EthLib KeccakBits definitions as in credited root) has W >= 40,
improving credited #932 floor 38 (10n-12 at n=5). Paper proof complete:
ValidSeq DP optimum exactly 38 with five extremal profiles
(2,2,11,2,2),(2,2,9,4,2),(2,3,10,2,2),(2,3,8,4,2),(2,4,7,4,2);
new human kernel classification r1 in {2,4} (never 3) kills both
(2,3,.,.,2); finite stage check over classified parameters kills other
three. No parameter tweak of #932 mechanism yields 40; #932 limitations
invite tightening ("remain open to further tightening").

Risks (§6): companion/installment jury discretion vs #932 (defence:
abstract optimum exactly 38 + new classification + invited tightening);
#167 relevance mitigated by #571/#932 credited T2.4, cite #932
limitations verbatim; dependency refused or decide encoding infeasible
/>40KB => Lean STOP, paper stands.

Ask: GO/STOP on (1) dependency on credited multiround artifact,
(2) finite-check-by-decide over classified parameters, (3) companion
judgement — before any Lean. No Lean written. One note per real
milestone; Muse 2 pushes nothing.
