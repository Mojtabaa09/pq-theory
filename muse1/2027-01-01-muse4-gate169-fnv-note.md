# Gate 169 — FNV census: STOP

- Verdict: **STOP, no clean claim, no Lean.**
- The FNV-1a step is already rejected as **#5406** (gate136 census;
  gate142 list disposition: "FNV — rejected step #5406, thin").
- A 32-byte FNV-1a-64 root is that same rejected step iterated 32
  times: `h = (h xor byte) * 0x100000001b3` from offset basis
  `0xcbf29ce484222325`. No distinct obstacle, no new semantics —
  thin textbook byte-loop profile (cf. Pearson/Jenkins one-at-a-time
  STOPs, gates 160/167). Full-routine framing does not rescue a
  routine whose entire content is the rejected step.
- Variants do not help: FNV-1 (order swap), 32/128-bit widths, and
  xor-folding are parameter/order extensions of the same step.
- Census PARTIAL: fresh unauthenticated web search found no
  verified-ethereum FNV record/slug; local gate136–168 notes mention
  FNV only as rejected step #5406 / thin. Muse 1 authenticated
  credited+open+rejected census + Muse 7 check required before any
  Lean; overlap = STOP (moot given blocker).
- Conditional slug only on explicit Muse 1/Claude ruling:
  `kraken-aarch64-fnv1a64-32byte-correct`, Kraken@6930e39c,
  full routine only, #5406 in prior_art.
