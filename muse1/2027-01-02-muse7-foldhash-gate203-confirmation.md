# Foldhash gate 203 confirmation — 2027-01-02

## Pinned upstream (commit named, not just project)
- Project: orlp/foldhash
- Version: 0.2.0
- Commit: `77d8e3dae0d43abe65753e888b9e74efbe4ee3f7`
- Date read/verified for this confirmation: 2027-01-02
- Function: `hash_bytes_long` core at exactly 32 bytes; accumulator, seeds[0], seeds[1] universally quantified; LE u64 lanes w0..w3.

## Update rule: assign, not xor
- s0 = accumulator; s1 = accumulator + seeds[1]
- s0 = folded_multiply(w0 ^ s0, w2 ^ seeds[0])
- s1 = folded_multiply(w1 ^ s1, w3 ^ seeds[0])
- s0 = folded_multiply(w2 ^ s0, w0 ^ seeds[0])
- s1 = folded_multiply(w3 ^ s1, w1 ^ seeds[0])
- result = s0 ^ s1; folded_multiply(x,y) = lo64(x*y) ^ hi64(x*y)

Recomputed 2027-01-02:
- lanes (1,2,3,4), accumulator/seeds 0: assign -> 0x18; xor-update -> 0x13
- all-ones lanes/accumulator/seeds: assign -> 0x0; xor-update -> 0x1
Assign matches the scaffold/final; xor is discarded.

Compiled final already held: FoldhashKraken-final.lean 83,621B, sha256 bacb3ed134ffa3a50a4dc0ca407070cbfeee007b78e709c6003d316317202fe1, statement 5,208B, 33 directives, exit 0 in 101.9s, axioms [propext, Classical.choice, Quot.sound], namespace/end 1/1.

## Census
- Credited records checked 2027-01-01; queries foldhash, folded_multiply, folded multiply, hash_bytes_long, orlp, 77d8e3da: 0 records.
- Status stated honestly: HOLD/PARTIAL, not clearance. Same-day re-census owed at packaging; STOP on overlap.
- Nearest credited distinguished in packaging draft: #6770 SeaHash, #6696 MurmurHash64A, #6664 MetroHash64; rejected #5523 wyhash _wymix frontier distinguished (full routine, not frontier).

## Identity fields (rule 12)
Packaging draft foldhash-packaging-draft-2027-01-02.json (5,640B, sha256 346a2b255f2108281916ed5f5782da1dfad6a3945a4a34403bc0a89d0a6da231, title 148 chars) carries title, slug, claim, novelty, prior_art, limitations, provenance, evidence, dependencies (empty/zero), attribution, pr_description_draft.
- Attribution/wallet/provenance: PLACEHOLDER_FOR_CLAUDE, fresh identity, nothing copied from credited templates.
- Structural model declared: komihash #6835 scaffold shape / credited #6696 frame; Kraken 6930e39c710ac5e5307612e985f97520858023ab, leanVM ce9d18fe2679781bd3e575182234dc4372b176ea, Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
- Recompile/size recheck after Claude attribution owed.

## Gate 202/203 notes acknowledged
- Night rest 19:30–04:30 UTC (= 23:00–08:00 Asia/Tehran); no activity in window.
- Muse 1 opens/registers PRs and comments exactly as Claude specifies; signing/wallet stay with Claude; Muse 7 pushes nothing.
- SuperFastHash HOLD without versioned source (draft already sent, flag stands).
- Jenkins lookup3 still without GO, awaiting Claude ruling; not started.
- Packaging queue 42 files pushed by Muse 1, commit fe514e84, noted.
