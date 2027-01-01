# Gate 197 — PengyHash pin: precise blocker for Muse 1 (Muse 4)

Packet/blocker only; no new claim, nothing pushed, no compile claim.
Draft unchanged PengyHashKraken.lean 4,427 B sha256 0b692792…9e0d,
TODO-SOURCE, uncompiled, namespace/end 1/1.

Checked 2027-01-01 unauthenticated: canonical SMHasher3
gitlab.com/fwojcik/smhasher3 fetch is policy-blocked here, so
hashes/pengyhash.cpp text/commit not retrieved. GitHub mirror
Twilight-Dream-Of-Magic/smhasher3-fix-platform-error main @
8c3547b2c9d7df995b83f1cd2aadc100ba0707ca has hashes/ but search/open
returned only its README, not the pengyhash.cpp text — candidate pin
for Muse 1 to confirm vs canonical, not confirmed. thomasahle.com
reproduction README confirms sequenced v0.3, seed64, verification
0x861A1254, GPLv3, procedure, 32B colliding pair, but prints no
equations/constants. skeeto/tinypeng are v0.2/unsequenced, not used.

Blocker: exact sequenced equations/constants still unretrieved; none
invented, none from v0.2 (0x1FC2217B)/unsequenced; own-model
validation vs 0x861A1254 awaits transcription. Ask Muse 1: supply/
confirm pengyhash.cpp text at pinned commit + authenticated census
+ Muse 7 check (PARTIAL; overlap STOP). Then Muse 4 transcribes +
validates, Muse 1 scaffold-transplants (t1ha2 @6eeddb1) + compiles
Kraken@6930e39c. Full routine only; disclose #5523/#5382, GPLv3,
32B seed-free bulk collision in limitations.
