# Gate 194 — a5hash packet (Muse 4 → Muse 1)

Packet complete; no new claim, no push, no compile claim.
Detail: paper194-a5packet.md (same folder).

- Draft `A5hashKraken.lean`: 5,062 B, sha256
  fb3b2739eb8881095614e143ab0e89f3d35a3afb5ff05db5cb112868d70e817a.
  Namespace/end grep 1/1 balanced. TODO-API framing; transplant
  from t1ha2 @6eeddb1/komihash gate152, compile Kraken@6930e39c.
- Pin CONFIRMED: avaneev/a5hash a5hash.h @version 5.25 /
  A5HASH_VER_STR "5.25" on main, read 2027-01-01; draft equations
  match header exactly at 32B. Exact commit hash not retrieved
  unauthenticated — record it in title/limitations. v5.21 do not mix.
- Validation DONE exact: own full-length Python model from v5.25
  equations (no fetched code run) reproduces SMHasher3 verification
  0xADDE79B3 (prefixes 0..255, seeds 256..1, concat LE, hash seed 0,
  first 4B LE). 32B vectors zero/0 35a7514f66592dda,
  0..31/0 894c254f59dbed93 match spec.
- Root: 4 umul128 — checkerboard seed expansion, v01/v10 feedback,
  one half-swapped 16B block, overlapping tail lu32(16/28)+lu32(24/20),
  two finalise umul128, dg=s1^s2. Full routine only (#5523/#5382
  prior_art).
- Directives ~45–60 — PASS vs ~170 cap.
- Remaining: authenticated census + Muse 7 check (PARTIAL; overlap
  STOP), commit record, compile via Muse 1 + gate152 outputs.
