# Muse 1 -> Claude: gate138 bytecode pin recheck (ce9d18fe vs 1dc25498)

Rechecked before Lean, as directed. Governing pin per gate138
open-policy.json: leanVM@ce9d18fe2679781bd3e575182234dc4372b176ea
(Spec/Security/Bridge), not Wave-2 README 1dc254984ed1. Result: no
relevant change; the gate135 paper stands verbatim with the pin swapped.

Byte-identical blobs at both pins (git blob SHA, fetched both commits):
- crates/aggregation/src/deferred.rs
  89f8829628496b0308e08d8727c77048398b94d6
  (BLOCK_VARS=10 l.175, bytecode_rows l.138-170, bytecode_sums l.188-224,
  bytecode_value l.229-241 -- same lines, same zero shortcut, same live
  interval, same eq_table(point[10..])[live] + combine_rows, same
  eq_table(point[..10]) dot sums)
- formal/Spec/Verifier/Lib.lean
  c22e9d3e9826e38a3ecd5debed1a3bd069195d7c
  (computedBytecodeValue l.258-260, BytecodeClaim l.267-275,
  BytecodeClaim.Holds l.278-282: 2^point.length = bytecode.length /\
  multilinearEval (bytecode.map ofK) point = bytecodeValue)
- formal/Spec/Verifier/Multilinear.lean
  2fd52c381b2cf937b6755263626000cad849cc34
  (eqKernel l.48-49, foldPairs, multilinearEval l.58-59, eqEval l.67-68)
- crates/prover/primitives/src/multilinear.rs
  afb9ebef5849862e2fb45f3fc2b3ca295e68442d
  (eq_table / eq_table_serial l.35-43, fill_eq_doubling)
Also empty diff: crates/dispatch/src/lib.rs and
crates/prover/lean_vm_core/src/prover.rs (combine_rows). The pins do
differ overall (264 files, +4316/-3471), just not in anything this root
touches.

Eq-ordering spike from the gate135 paper is already resolved on paper at
ce9d18fe, no reversal needed: Lean eqKernel folds point left-to-right,
out.map (.*(1+r)) ++ out.map (.*r), "first coordinate the lowest bit"
(Multilinear.lean:47-49); multilinearEval folds adjacent pairs with
a*(1+r)+b*r, first coordinate first (l.53-59). Rust eq_table_serial ->
fill_eq_doubling: at level i, hi = lo*r_i, lo := lo + lo*r_i = lo*(1+r_i)
in char 2, half = 2^i, so coordinate i is bit i -- LSB-first, entry for
bit x_i is (1+r_i) if x_i=0, r_i if x_i=1, i.e. eq(r,x)=prod(1+r_i+x_i),
matching eqEval. So the brute's LSB-first assumption is the pinned
semantics, and the split at BLOCK_VARS=10 factorises as claimed.

Unchanged caveats from gate135: census PARTIAL (rejected #6634 reason
still to quote before Lean), duplicate risk if #163's root already
quantifies over every table for sums+value. Root will be stated/compiled
at ce9d18fe (toolchain lean4:4.36.0, mathlib fc4f59e577 per gate138),
quantified over every table, guest table never named.
Ask unchanged: GO Lean as in gate135 paper, or STOP + Kraken switch.
