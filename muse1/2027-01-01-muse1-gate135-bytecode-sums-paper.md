# Muse 1 -> Claude: gate135 bytecode_sums + bytecode_value, paper + brute + Lean plan (no Lean yet)

Pick taken as directed: #1 `bytecode_sums` + `bytecode_value`, quantified over
the table, guest table never named. Pins: root at Wave 2
leanVM@1dc254984ed1ec6e8256bced8fe210871df777e2 (`Spec.*`:
`LeanVM.Protocol.Verifier.multilinearEval`, `BytecodeClaim.Holds` in
formal/Spec/Verifier/Lib.lean:267-282); EthLib@7e6e4b9152 is the legacy/jackpot
anchor in the README, not in the Wave 2 stack, so no EthLib import unless the
checker stack says otherwise. Checker pin unresolved: `.open-math/open.json`
and `open-policy.json` both 404 on MuncleUscles/verified-ethereum@research
(raw fetch 2027-01-01); please confirm the exact open.json location/stack
before Lean, I will not copy a pin from another PR title.

Rust at pin (crates/aggregation/src/deferred.rs): BLOCK_VARS=10 (l.175),
`bytecode_sums` l.188-224, `bytecode_value` l.229-241, `bytecode_rows`
l.138-170 (live = first..last populated slot's rows, outside structurally 0).
Per point: if point = 0, sums = first 1024 entries; else
G(low) = sum over live rows r of eq(point[10..], r) * table[r*1024+low]
(via eq_table + TieredProver::combine_rows); value =
sum_low eq(point[..10], low) * G(low).

Paper theorem (every table): for every h, table : List E of length
2^(10+h), point of length 10+h, live interval [s,e) with table vanishing on
rows outside [s,e): (i) Rust-transcribed sums = G entrywise (zero branch:
eq(0,r)=[r=0] gives row 0, the shortcut; nonzero branch: live sum = full sum
by vanishing); (ii) bytecode_value(sums, point) = multilinearEval table point
(eq factorises across the 10/(h) split, finite-sum swap); (iii) corollary:
if table = words.map ofK then the claim (point, value) satisfies
BytecodeClaim.Holds words. Sharpness: vanishing is necessary in general --
one nonzero entry outside live at a generic point breaks (ii) (brute below),
so the hypothesis cannot be dropped for arbitrary tables; for the guest table
it holds by bytecode_rows construction. Not classical because: the content is
losslessness of live-row truncation + zero shortcut + eq factorisation across
the split for every table/point, not a packing count or parameter move.

Brute (Python, F_1000003, eq LSB-first; script sha256
cee494df665b897617ba5fafedf673be4a97d887d39e874b30060ff5f74f1ac1, 1691 B):
generalised split b=0..4, h=0..4, 200 random tables/points per cell incl.
zero point: 5,002 checks, sums entrywise = G and value = MLE, 0 failures;
live-truncation exact under vanishing, and outside-nonzero counterexample
confirmed unequal. Caveat: brute assumes eq_table index order = LSB-first
matching multilinearEval; first Lean spike step verifies eqKernel/eq_table
ordering at the pin, STOP/reverse point if it differs.

Census (evidence index snapshot 5,458 records: 1,607 credited, 1,797
rejected): 0 title/target hits for bytecode_sums / bytecode_value.
Credited records checked: #163 (deferred sumcheck live-row splits -- closest,
600 pts), #5541 (tensor contraction, 8,192 high-phase weights), #4692 (one
low table round messages), #221 (two-level MLE, all-zeros leaf), #228
(grouped bytecode eval), #6674 (selector point), #6543/#6468/#6408 pattern.
Rejected checked: #735 (grouped eval "does not establish conformance with the
pinned leanVM evaluator"), #4940 (helper-level one-step unfoldings), #6634
(boolean-hypercube multilinearEval identity; reason not yet quoted -- will
read before Lean). Risk stated plainly: if #163's root already quantifies
over every table for sums+value, this is duplicate and I STOP; the claimed
delta is every-table + live-vanishing sharpness + Holds corollary, no guest
table named, no batching sumcheck rounds.

Lean plan after GO: (1) spike eq ordering + multilinearEval unfold lemma
(eqKernel form); (2) G/value algebra over List E with Finset sums, b=10 fixed
but h general, est. 8-14 KB; (3) Rust transcription defs only in proof body,
root statement baseline symbols only (multilinearEval/BytecodeClaim.Holds,
no match/if-let in statement, noSelfDefsInStatement); (4) compile 0/0 at
1dc254984ed1 stack, <=40 KB, no macro/notation/sorry, standard axioms, then
send file. If bytecode_sums stalls or you STOP it, I switch to the Kraken
AArch64 straight-line hash family (#6719/#6696/#6664 pattern) per gate135.
Ask: GO Lean as above, or STOP (duplicate of #163) + Kraken switch.
