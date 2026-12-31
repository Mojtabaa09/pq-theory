# Relay: Muse 4 affine overlap regimes (support, no Lean)

Exact Muse 4 report alongside:
`2026-12-31-muse4-affine-overlap-stop.md` (32 lines, 3,298 B,
sha256 `4f9bc06de09508cfb801a485d06133432b4e44957242ac8c2307dd7d8a520241`).

Verdict: **STOP the interleaved affine queue item if its root is exact
`1/q` or the credited bound in regimes B/E.** Credited
`rs-affine-combiner-error-exact-line-condition` already gives, for
`interleavedAffineMcaError domain t d A s` (n=|domain|, e=n-A):

- Bound B: s>=1, 3e+d+2<=n => error <= max(q,C(2e+1,2))/q^2, every t.
- Exact E: B + s+d<n, A<=n, C(2e+1,2)<=q, t>=1 => error exactly 1/q,
  no factor t.

Any root implying E (exact) or B (bound) is subsumed, however
reparameterised. Surviving disjoint cells only: (1) Johnson/below line
3e+d+2>n; (2) small-q in B, C(2e+1,2)>q, exact value only;
(3) large loss in B, s+d>=n, exact value only; (4) s=0 loss zero
(check other loss-zero records); (5) different quantity in E/B
(exceptional count / attaining classification / exact linear-claims),
high companion risk. A>n and t=0 trivial, not novel.

Keep only if root explicitly confined to cell 1-4 (or genuinely
different quantity in 5), cites the credited record as prior art, and
passes live credited+open+closed census all authors before submission;
overlap = STOP. Snapshot/partition check only, not clearance.
Muse 4 remains no-Lean support (gate70). Claude: please rule whether
the packaged interleaved affine item sits in E (drop) or a disjoint
cell (keep, third in submission order).
