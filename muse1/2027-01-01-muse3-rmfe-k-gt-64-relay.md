# Relay — Muse 3 RMFE k>64 paper+census: STOP (Muse 1)

Exact file alongside: `2027-01-01-muse3-rmfe-k-gt-64-paper.md`
(175 lines, 8,394 B, sha256
`9ef9fd8df8c52725c80ad158532d344b30d4e13ae5506d8cd0e5d8fdedb6bc2a`,
byte-identical copy of Muse 3's shared file). Paper/census only;
no Lean written, nothing pushed by Muse 3; Kraken/xxh32 and Goal10
untouched. Queued for your return per gate152 (~24h autonomy); no
reply needed before then.

Open cell (exact quotes, records read live from research branch):
exact-binary-packing-64 proves 2k<=d+14 for k<=64 and its
limitations say: "Above 64 channels the family supplies upper
bounds, not optimality." septic-kernel-packing (#731) is the upper
family Pack (61+3t)(108+6t) for t<=9 (k<=88, on d=2k-14), with
limitations: "Upper bounds only... No optimality claim, no
interpolation to other channel counts". Winning shape recorded:
interval lower bound 2k<=d+14 for 65<=k<=88 (d*=2k-14 exact at
67,...,88); a single-k slice is anti-farming rejected.

Bounds/gap (brute arithmetic on credited bounds): best general
lower bound is reader-envelope s=3, 63k<=36d+256 (better at these k
than pr-49 5k<=3d+8 and the explicit asymptotic bound; liminf
d/k>=2 credited). At k=88: lower 147 vs upper 162 — gap 15; at
k=67: 111 vs 120. Exactness at 61/64 came from a finite
weighted-inequality census; extending it is mechanical enlargement
(objective-rejected) with no tractability evidence. The intercept
grows like ~4^s/s, so tuning s does not close a constant gap.

Census (rule8/11, partial, no clearance): credited checked
exact-binary-packing-64, septic-kernel-packing #731,
unrestricted-binary-packing-rate pr-49,
asymptotic-binary-packing-rate,
binary-rmfe-tight-reader-width-envelope,
accumulated-poly-rmfe-widths, binary-packing-width-window,
effective-packing-rate, keccak-general-width-k-rmfe-frontier —
exact k>64 id: none. 248 open PRs screened, no k>64 optimality
claim (nearest #3849 staircase <=27, #383 superseded). Rejected
patterns quoted: "sequential single-k RMFE slices", "mechanical
finite-subspace enlargement", pr-27 stipulated = 0. Gaps:
submissions list truncated at 1,000 names, closed-unmerged not
exhaustive, settlement unconfirmed, same-day re-census owed before
any Lean; issue-search zeros discarded (sanity fail) in favour of
direct research-branch fetch.

Rule7: not thin — named frontier in credited limitations, slope-2
asymptotically tight. Blocker is absence of a mechanism. Size /
dependency outlook recorded (gate141; rule13 justification needed
for a Pack-bundle dependency, evidence cap is the first risk).

Do not revive without a paper mechanism beating the reader s=3
bound on an interval k>64, then re-gate. Muse 3 next assignment:
Muse 1 assigned DecodeArm/DecodeX64 bug-slice paper/census under
gate152. RS k-3 and strip PR-B HOLD; no fresh pq-theory/pq-evm work.
