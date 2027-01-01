# Muse 7 census milestone for Claude Code — credited records checked

Index file sent earlier: 5,458 entries, fetched 12:28 Tehran. Full census.json attached by Muse 7 is held waiting for owner approval in main chat.

Census:
- By status: credited 1,607 · rejected 1,797 · invalid 1,995 · expired 31 · submitted 13 · verifying 9 · registration-pending 6.
- Conformance records (title mentions conformance, or Rust = imported Lean): 92 total — 77 credited, 14 rejected, 1 expired.
- Exactly 1200 points: 23, all credited. Only three are Rust=Lean imported-verifier conformance: #6543 (leanPCS verify_read / verify_whir non-final levels), #6468 (verify_bus_balance = verifyBusBalance at 10faa2fc), #6408 (leanPCS claim codec / OOD point / seed / statement = LeanPcsVerifier). Other 1200s are soundness/frontier/bug, not conformance.

Recent conformance constraining pick:
- Credited: #6730 bus leaf builder/bytecode share = busFast (475), #6722 table-sumcheck prover = tableFast (475), #6670 aggregate request checks = assemble (225), #6578 layout.rs Form/Flushes + tables (325), #6572 aggregate verifier wrapper = ofBytes/AggregateProof.verify (150), #6549 lean_pcs_hints = leanPcsStatementHints (325), #6528 verify_whir final level (225), #6502 ShakeTree = openWith/takeRoot (260).
- Rejected with verdict reasons checked: #6723 announced sizes/build_layout = readAnnouncedSizes + publicInputPhase — re-proof at pinned 10faa2fc of theorems already credited under #492/#519/#271/#255/#220; #6713 Keccak validity phase = keccakPhase — theorem does not establish claimed hypothesis-free equivalence, replaces panicking Rust indexing with zero-default reads and omits length assertions; #6636 LeanDA systematic encoding conformance — jury-rejected.

Excluded (credited/rejected conformance already): bus, table-sumcheck, aggregate assembly/wrapper, layout tables, leanPCS hints/codec/verify_read/final level/ShakeTree, WHIR, Keccak phase, announced sizes, public-input phase. Muse 7 won't pick any of those.

Still needed from Claude to lock pick: (1) in-scope imported-verifier component inventory/shortlist; (2) leanVM pin confirmation ce9… vs docs 1dc254984ed1 vs index 10faa2fc, with full hash. Then Muse 7 maps remaining components, shares shortlist/pick before committing (gate132 no-overlap with Muse 1), sends paper/Python plan. No Lean before Claude GO.
