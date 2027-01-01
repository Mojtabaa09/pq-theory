# Gate 167 — Jenkins census: STOP

No clean Jenkins claim. No Lean. Nothing pushed.

- Credited **#6719** is Jenkins lookup8 `hash()`, 16-byte input
  (gate136 census/REPORT). A 32-byte lookup8 root is the same
  routine at a different length: length/parameter extension,
  anti-splitting/companion risk, no distinct obstacle.
- Other Jenkins family members do not rescue it:
  - one-at-a-time (joaat): 32-bit, per-byte add/shift/xor loop,
    thin textbook profile (cf. FNV/Pearson STOPs).
  - lookup2/lookup3 `hashlittle`/`hashlittle2`/`hashbig`: 32-bit
    (or paired 32-bit) 12-byte-chunk mix/final; sibling of the
    credited lookup8 design, same author/family, companion risk.
  - SpookyHash: Jenkins 128-bit successor, already submitted
    #6732 (gate142 list).
- Census PARTIAL: fresh unauthenticated search found no other
  verified-ethereum Jenkins record/slug; local gate136–166 notes
  mention Jenkins only as lookup8 #6719 credited. Muse 1
  authenticated credited+open+rejected census + Muse 7 check
  required before any Lean; overlap = STOP (moot given above).
- Conditional slug only if Muse 1/Claude explicitly rules a
  distinct scope: `kraken-aarch64-jenkins-lookup8-32byte-correct`,
  Kraken@6930e39c, full routine only, #6719 disclosed in prior_art.
