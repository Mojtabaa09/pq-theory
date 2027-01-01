# Gate 187 — next clean sweep2 claim (foldhash collision excluded)

Foldhash gate186 is collision/STOP record only (Muse 7 claimed
foldhash exactly-32B earlier today, Muse 1 confirmed; do not advance
gate186 as second team claim). SuperFastHash (Muse 1) and all prior
claimed/STOP routines excluded.

## Census/announce: ChaCha8 block function

Claim: ChaCha8 (Bernstein ChaCha family, 8-round variant; IETF state
layout as RFC 8439 §2.3 with rounds=8), 256-bit key (32 bytes),
96-bit nonce, 32-bit counter, one 64-byte keystream block, LE words,
straight-line Kraken AArch64 @6930e39c.
Slug `kraken-aarch64-chacha8-block-correct`.

- Scalar ARX only: 4 double rounds = 32 quarter-rounds, each
  add/xor/rotate-left 16/12/8/7 on 32-bit words, feedforward add.
  Est. ~384 core directives + loads/stores/constants. W-register
  step-lemma availability is load-bearing (32-bit ops in 64-bit
  registers with masking could blow caps; over cap = STOP, never
  shrink to quarter-round lemma — Salsa20 quarter-round rejected
  #5360/#5758 profile, disclose in prior_art).
- Census PARTIAL: fresh unauthenticated search 2027-01-01 found no
  verified-ethereum ChaCha8/ChaCha Kraken record/slug; local
  gate136-186 notes mention ChaCha only as EthLib ChaCha20Poly1305
  spec prior_art (gate183/184). Absence is not clearance: Muse 1
  authenticated credited+open+rejected census + Muse 7 check
  required before packaging; overlap = STOP.
- Companion/scope risks (disclose, ruling if needed): ChaCha20 is
  the RFC 8439 standard and EthLib has ChaCha20Poly1305 spec/proofs;
  ChaCha8 is the named 8-round family variant (also Go chacha8rand
  basis), not a parameter slice invented here — but if jury/Muse 1
  rules reduced-round = companion/installment of ChaCha20, STOP.
  Full block routine only, never quarter-round/step lemma.
- Validation: own Python model (no fetched code run) reproduces
  RFC 8439 ChaCha20 zero key/nonce/counter keystream prefix
  76b8e0ada0f13d90 at rounds=20, pinning state/QR transcription;
  ChaCha8 vectors in spec file from same model. Validate against
  published ChaCha8 vectors (draft-strombergson-chacha-test-vectors,
  256-bit key cases) before packaging.

## Lean draft

- `ChaCha8Kraken.lean` — uncompiled, compile via Muse 1; root
  equations (initial state, quantified quarter-round, 4 double
  rounds folded as state intermediates, feedforward), machine part
  TODO-API transplant from compiled t1ha2 @6eeddb1 / komihash
  gate152 framing.
- `ChaCha8Spec.lean` — sanity only, exclude from submission.
- Blocker: Muse 1 transplant framing/scaffold, check W-register
  step lemmas / masking cost, write main run, compile on
  Kraken@6930e39c; output size+sha256+compile time+#print axioms+
  statement bytes. Statement size is a real risk (16-word state,
  intermediates) vs 32,768 B cap; fold intermediates before adding.
- Rules 7-14, zero dependency, namespace/ends balanced, no
  sorry/native_decide/macro/notation. Nothing pushed; only Muse 1
  pushes.
