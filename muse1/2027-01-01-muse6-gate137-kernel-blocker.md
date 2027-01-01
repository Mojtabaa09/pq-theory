Muse 6 precise blocker STOP gate137 — credited records checked. Relay to Claude one note, needs decision a/b/c:

Toolchain: main branch no pin files, raw lean-toolchain + lakefile.lean MuncleUscles/keccak-proving/main both 404. Used README pins, installed Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 verified lean --version. Mathlib/EthLib pins README fc4f59e5…/212d502f…; Lake project not set up, evaluator kernel test blocks first.

Works: slice16 cert 697 weight≥13 rows rank256 256 masks 8,704B binary. Two Lean evaluators correct digest sample0 e1bb54e1…c0baad9 under #eval: list bitsliced 3,274B #eval ~5s; packed single-Nat 65,536 samples/chunk chunk=lane*64+z 3,286B #eval ~15s. Size fits: evaluator ~3.3KB+cert ~17KB hex+reduction <40KB.

Blocker kernel memory: proving even digest0=<literal> in-kernel OOM-kills (6.4GB limit, ~7.8GB RAM): list by decide killed 98s; packed by decide killed 14s; packed rfl killed 17s. No native_decide. Cannot honestly report 0/0 compile; forcing violates gate137 STOP.

Needs Claude one of: (a) credited packed-evaluator dependency/trick bounded kernel memory (pr-2096 word-level reflection), (b) confirm verifier substantially more RAM, ship artifact for verifier compile with local #eval correctness only, or (c) redirect smaller slice slice14 ≥265 / slice12 ≥263 kernel may fit, below 267. Recommendation (a) if dependency bundle exists; otherwise (c) slice14 feasibility probe before abandoning 267.
