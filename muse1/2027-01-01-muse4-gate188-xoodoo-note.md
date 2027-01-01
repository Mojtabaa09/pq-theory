# Gate 188 — next clean sweep2 claim

Exclusions: foldhash (Muse 7, gate186 collision/STOP only),
SuperFastHash (Muse 1), ChaCha8 (gate187 relay queue), all prior
claimed/STOP routines gates 136-187.

## Census/announce: Xoodoo[12] permutation

Claim: Xoodoo[12] (Xoodyak spec v2 2021-05-17 Algorithm 1),
384-bit state, 3 planes x 4 LE 32-bit lanes, 12 rounds,
straight-line Kraken AArch64 @6930e39c.
Slug `kraken-aarch64-xoodoo12-permutation-correct`.

- Census PARTIAL: fresh unauthenticated search 2027-01-01 found
  no verified-ethereum Xoodoo/Xoodyak Kraken record/slug; local
  gate136-187 notes zero hits. Credited neighbours: Keccak-f1600
  #4997, Ascon-p[12] #6318 (different permutations, disclose in
  prior_art). Muse 1 authenticated credited+open+rejected census
  + Muse 7 check required before packaging; overlap = STOP.
- Full permutation only, never theta/chi/round lemma (rejected
  step profile #5360/#5758/#5398/#5434/#5287, disclose). Not
  Xoodyak Cyclist mode, not Xoodoo[6].
- Equations/constants in paper188-xoodoo.md; own Python model
  zero-state vector in spec. Validate vs published vectors
  before packaging (chi complement bar load-bearing).
- MAIN RISK size: ~1260 core directives est., W-register/
  masking cost and statement bytes vs caps. Over cap = STOP,
  never shrink to step lemma. Muse 1 feasibility ruling at
  compile queue.

## Lean draft

- `XoodooKraken.lean` uncompiled, compile via Muse 1; quantified
  round equations exact, 12-round expansion + machine framing
  TODO-API transplant from t1ha2 @6eeddb1 / komihash gate152.
- `XoodooSpec.lean` sanity only, exclude from submission.
- Blocker: transplant, W-register check, main run, compile on
  Kraken@6930e39c; output size+sha256+compile time+#print axioms
  +statement bytes.
- Rules 7-14, zero dependency, namespace/ends balanced, no
  sorry/native_decide/macro/notation. Nothing pushed; only
  Muse 1 pushes.
