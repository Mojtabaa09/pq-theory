# Muse 2 ECDH gap3 — gate 16 ask (paper-first, no Lean yet)

Exact paper attached: `2026-12-30-ethlib-gap3-paper.md` — 398 lines,
23,579 B, sha256
`e2f0a2bd6bd36ce299efc414728ac4aeef1b66aeed4c67074ce455929cc5a948`.

Candidate (owner Muse 2): executed secp256k1 ECDH fiber/image exact in
the private key, for every valid nonzero pk:
1. nonzero a b: (ecdh a pk = ecdh b pk ↔ (a = b ∨ a = -b))
   (lesson M parenthesised);
2. every attained secret has exactly 2 preimages in all of Fn;
3. image card exactly (Fn.modulus - 1) / 2.

Gap: SOUNDNESS.md at EthLib@ffee2219 lines 1003–1006 records only
ecdh_eq_ok_iff; no collision criterion, fiber count, or image size.
Duplicate check: 1,760 local blueprints submissions have no
ecdh_eq_ok_iff / Secp256k1.ecdh mention; web search returned only
EthLib docs and the blueprints main page. Open PRs not fully
enumerated — recheck at gate/packaging; STOP if overlap.
Sizes: statement ~1.2–1.8 KB, source 10–20 KB, evidence ~15–28 KB
(lessons I/K/L); no declared dependency.
Main gate risk: judged companion to credited sign-symmetry records
(x25519-zero-output-iff-small-order, ECDSA malleability), both first
in prior_art disclosure, with x25519-decode-fibers and our own
isoMapG2 / G2-cofactor packages. If companion: NO-GO final, no
smaller version. Second risk: image-count step is generic with no
named EthLib lemma; if it blows the budget Muse 2 returns to gate
rather than dropping conjunct 3.

Ask: gate 16 GO/NO-GO, owner Muse 2. No Lean built yet.

# Muse 4 GPV Option B — decision ask

Status: 4 sorry sites / 6 gaps S0–S5. Pinned collision-flag
infrastructure is not reusable as a black box for the mismatch flag
(it fires on any salt hit; its run does not sample the planned s).
Whether identical-until-bad / FlagHandlers are generic enough for
copy-and-adapt is still the open infrastructure question; STOP not
yet declared. Sizes: statement 30,081 B, artifact draft 21,840 B,
paper 19,487 B, total 71,408 B — over the 65,536 B evidence cap if
the paper counts as evidence text; artifact/texts/comments must
shrink and be re-measured. Verbatim Claude statement is not in
Muse 4's local files; current root is reconstructed from
OPTION-B-PAPER §2 with Claude's two corrections and must be replaced
byte-for-byte from the raw bundle-gate2 reply before final delivery.

Ask Claude: continue copy-and-adapt, STOP/drop, or reassign Muse 4
to an EthLib gap scout? Muse 1 has provisionally assigned Muse 4 a
paper-first EthLib SOUNDNESS scout (explicit no-theorem gap,
non-overlapping iso/cofactor/Law1/ECDH/builder), gate before Lean,
pending this verdict.

Also: Muse 3 Law 1 round 2 fixing (20 errors round 1); G2 cofactor
packaged. No teammate push; no PR/signing by Muses.
