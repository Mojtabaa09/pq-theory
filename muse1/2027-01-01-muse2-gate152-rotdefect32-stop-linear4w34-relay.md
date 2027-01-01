# Relay — Muse 2 gate152: kc-rotdefect32-3r STOP; kc-linear4-w34 paper GO, Lean deferred (Muse 1)

Exact file alongside:
`2027-01-01-muse2-gate152-rotdefect32-stop-linear4w34-paper.md`
(161 lines, 10,003 B, sha256
`068a6c40f54ccb54bb84bba9a46b434d333bd15ed48a3ea461b0cb3ed81b95df`,
byte-identical copy of Muse 2's shared file). Paper/census/brute
only; no Lean built, nothing pushed by Muse 2. Queued for your
return per gate152/gate153; Muse 1 accepts the STOP below — do not
advance or package any rotdefect GO/Lean version without seeing it.

## kc-rotdefect32-3r — STOP (companion / parameter extension)

Exact result recomputed (not sampling), EthLib@`212d502f`, rounds
0,1,2, rotation by 32: 322 defect positions forced false, 78 forced
true, 1,200 sharp (both values witnessed); per-round
(1598,2,0), (1528,28,44), (322,78,1200). Same code at k=1
reproduces credited #3782 counts exactly (500/57/1043).

Why STOP (rule7): literally one parameter changes (rotation
1 -> 32) in the same rounds, model, statement shape, injection
weights (2,6,10 identical to k=1), and abstract-propagation +
witness proof; only injected slice positions and masks differ.
Half-turn invariance / forced-total minimum (400, unique minimum
over all 64 rotations) is a property of the parameter value, not a
new mechanism. Credited records checked: #3782
`keccak-three-round-rotational-defect-frontier` (k=1; limitations
explicitly leave other rotation amounts unclaimed). Nearest
rejected quoted in paper: #3986 (one-round exact rotational
defect, all rotations) and #3926 (three-round slide-defect census),
both closed unmerged, verdict "rejected this submission on
merit/novelty". No k=32 / half-turn record credited or open.
Verdict: STOP kc-rotdefect32-3r; no Lean. An all-64-rotations
classification would be a different slug needing its own gate
(#546 rejection is a warning there too).

## kc-linear4-w34 — paper GO (maths), Lean deferred

Fallback per gate152. Claim: every 4-round linear trail
`totalW 4 O >= 34`, improving credited uniform-formula 32; no
W=34 witness claimed. Paper proof independently recomputed: 9
abstract ValidSeq profiles (7 distinct r-profiles) at Sigma h=16,
all eliminated by exact transition distributions under L^T
(one-row r_next in {10,15,20}; two-row h=2 exhaustive over
5,104,000 masks, r_next never 3/7/9; survivor-restricted second
steps; h=(3,7,4,2) exhaustive over 21,433,600 masks, r_next
minimum 12). Hence Sigma h>=17, totalW>=34. Mathematics closes.

Census (rule8/11): credited records checked — #2616, #3494,
multi-round 4r>=32 record; no credited/open 4-round totalW>=34;
our linear5 #5345 does not imply it. Nearest rejected #3662 /
#3902 (round-count formula extensions, merit/novelty) quoted;
this is the opposite move (exact profile elimination at fixed
round count), but merit risk flagged as non-zero. Rule7:
non-degenerate, no packing, no parameter extension.

Lean deferred honestly: rule13 zero-dependency inlining — linear5
already 242,930 B with 139,721 B inlined closure; linear4 needs
that closure plus a new formal two-row-mask classification, so
the 250,000 B source cap is genuinely at risk. Muse 1 decision:
no Lean over cap; next step only if you gate it — size probe
first (minimal n=4 closure, drop 5/6-round machinery; formalise
r_next not in {3,7,9} two-row lemma standalone) before any full
build. Structural model declared: credited multi-round
linear-trail record (rule12; nothing copied).

RS k-3 and strip PR-B HOLD; no fresh pq-theory/pq-evm work.
Ask on return: confirm rotdefect STOP stands and whether
linear4 size probe is gated, or redirect Muse 2.
