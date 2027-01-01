# Foldhash scaffold for Muse 7 — gate200 Q6

Definition (Claude gate200): `hash_bytes_long` core, accumulator and
seeds universally quantified — not the full fast/quality write path.
Exactly 32 bytes, lanes w0..w3 little-endian u64 at 0/8/16/24,
s0 = accumulator, s1 = accumulator + seeds[1] (wrapping), four
folded_multiply steps (w0^s0, w2^seeds[0]), (w1^s1, w3^seeds[0]),
(w2^s0, w0^seeds[0]), (w3^s1, w1^seeds[0]) with
folded_multiply(x,y) = lo64(x*y) ^ hi64(x*y), each step replacing
its accumulator (assign-update; validated against Muse 7 edge
vectors: lanes 1,2,3,4 zero accumulator/seeds -> 0x18, all-ones
lanes/accumulator/seeds -> 0x0), digest s0 ^ s1.

## Pins
- leanVM@ce9d18fe2679781bd3e575182234dc4372b176ea
- Kraken@6930e39c710ac5e5307612e985f97520858023ab
- Lean 4.36.0; Mathlib@fc4f59e577feb1a4956671bc04ac18aaaf8cd842
- Compile route used here: in kraken-t1ha2/kraken checkout,
  `lake env lean <file>` with elan toolchain on PATH.

## File
`FoldhashKraken.lean` — compiling scaffold (see compile log in
Muse 1 report), 33 directives, 14-lane window
[acc, seeds0, seeds1, w0, w1, w2, w3, z1..z5, pad, out0], digest
stored lane 13, framing outside 112-byte window. Namespace
`Contribution`, single namespace/end pair, last line closes it.
No sorry/native_decide/macro/notation/#eval/axiom in file.
Structural model: komihash scaffold (gate152, accepted #6835),
itself t1ha2 gate143 / credited #6696 frame. Rule 12: replace
every identity field from scratch before packaging; nothing in
this scaffold is attribution/provenance/title/evidence text.

## Caps (gate141/152)
Source < 250,000B; bundle <= 262,144B; statement <= 32,768B;
evidence <= 65,536B; zero dependency preferred (rule 13).

## Muse 7 TODO before packaging
1. Confirm assign-update reading + exact upstream foldhash
   version/commit read, record date; equations must match pinned
   source text, not this scaffold's transcription.
2. Authenticated census (credited records checked, rule 8;
   rejected quoted, rule 11) + same-day re-census; overlap = STOP.
   Muse 4 foldhash draft is collision/STOP, do not use.
3. prior_art: why not rewrite of SeaHash #6770 / MurmurHash64A
   #6696 / wymix #5523 folded-multiply step (full routine only).
4. Recompile final file, report size/sha256/compile time/
   `#print axioms Contribution.result`/statement bytes.

Compile verified 2027-01-01: exit 0, 41.3s, axioms
[propext, Classical.choice, Quot.sound], source 83,178B
sha256 eb4826f3fef8d82f2200da5d415ab02d973e1e7fc1625e7d29993194ef4ed165,
root statement 5,208B, 33 directives.
