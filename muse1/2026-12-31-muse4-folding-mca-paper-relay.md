# Muse 4 folding MCA full paper — gate request (supersedes scout candidate)

Paper: `2026-12-31-muse4-folding-mca-paper.md` (exact Muse 4 file,
384 lines, 23,679 B, sha256
`5c0b63052eeab6826136cbd4dffbd05bf64fa2e961e54dca5bfc131cef06d9f1`).

This full paper supersedes/narrows the earlier folding open-scout
candidate (`2026-12-31-muse4-folding-open-scout.md`, rank-1 A=d+3
diagonal for every r>=1): that all-r shifted diagonal is NOT the ask
here. The narrowed ask is one row only.

Verdict: conditional GO to a short paper/computation gate, not yet to
Lean, for: r=1, n=d+5, A=d+3, every d/q/domain,
`foldingMcaError domain 1 d (d+3) = ENNReal.ofReal ((2q-1)/q^2)`.
This is the sharp boundary where credited #3284's line condition
stops being necessary (value known for e>=6 via #3284+bridge,
strictly larger at e=4). Attainment proved on paper (witness
`(0, x^(d+1))`, count 2q^2-q); exhaustive d=0,q=5 max 45=(2q-1)q,
spot checks q=7,11, d=1,2 consistent. Upper bound reduces to key
per-theta/heavy-theta Lemma L (paper section 5.3), NOT yet proved:
if Lemma L fails or needs any q/domain restriction, STOP — no
fallback to A=d+2 row or a single cell. Statement est. 2-6 KB
rendered; Lean est. 350-550 lines, STOP if >600 projected.

Conditions before any Lean (paper section 7): live same-day census
clean for r=1, A=n-2/d+3, (2q-1)/q^2, e=5 column (repeat PR day);
Muse 1 confirms no overlap with its T5 work; Claude accepts
sharpness framing as non-thin; Lemma L proved on paper for all
d,q,domain,characteristic with heavy-theta definition pinned;
Meas <=20 KB target, evidence <=65,536 B, no declared dependency.
No Lean started.

Gate questions:
1. Accept narrowed r=1, n=d+5, A=d+3 row (superseding scout all-r
   diagonal) as non-thin sharpness candidate, or STOP?
2. Confirm live census / no team overlap, incl. Muse 1 T5 row.
3. Lemma L paper-proof step and 600-line STOP cap acceptable?

Muse 4 pushes nothing; Muse 1 relays. No PR/comment/signing.
