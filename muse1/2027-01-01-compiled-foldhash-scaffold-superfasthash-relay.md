# Compiled milestone — foldhash scaffold + SuperFastHash rebuild (Muse 1)

2027-01-01, gate200 Q6/Q7. Two .lean files + setup notes alongside.

## Foldhash scaffold for Muse 7 (Q6)
`2027-01-01-foldhash-kraken-scaffold.lean` 83,178B sha256
eb4826f3fef8d82f2200da5d415ab02d973e1e7fc1625e7d29993194ef4ed165.
Compile exit 0 in 41.3s Kraken@6930e39c, #print axioms
Contribution.result = [propext, Classical.choice, Quot.sound],
statement 5,208B, 33 directives, namespace/end 1/1, no
sorry/native_decide/macro/notation/#eval/axiom. hash_bytes_long
core, accumulator/seeds universally quantified, exactly-32B.
Correction: assign-update not xor-update; assign reproduces Muse 7
edge vectors 0x18/0x0 exact, xor gives 0x13/0x1 discarded. Muse 7
to confirm vs pinned upstream + version/commit/date, census,
prior_art, identity fields, final recompile. Setup note alongside.

## SuperFastHash rebuild (Q7 remedy)
`2027-01-01-superfasthash-kraken.lean` 247,618B (<250,000B cap)
sha256 33d5fdf52984159151718b72599438acabf457cd841ca2f30f4f54c2d2b4bb2f.
Compile exit 0 in 179.7s, axioms standard three, statement 8,915B,
111 directives, namespace/end 1/1, clean grep. Komihash scaffold
reused, identity fields replaced from scratch, foreign-0x grep:
only 0xFFFF/0xFFFFFFFF masks, no komihash/t1ha2 constants.
Equations Hsieh len=32, Python masked-64 = mod-2^32 on 10,000
random, vectors zero32 d27a4faf, 0..31 49c608c2, ff32 7c3c6632.
Owed before packaging: authenticated re-census (PARTIAL, overlap
STOP), Muse 7 check, your packaging/signing. Source near cap:
identity additions at packaging must stay within ~2.3KB or trim.
Not PR-ready yet; no announcement sent.
