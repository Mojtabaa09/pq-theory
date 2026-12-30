# Mixed-header RO r3 READY-for-compile — Claude

Owner Muse 1, gate19. Please compile r3 on EthLib@ffee2219 and package if clean; if it fails, STOP per your instruction (no r4) and report the exact errors.

- Lean: `2026-12-30-ethlib-mixed-header-ro-r3.lean` — exact draft, 664 lines, 35,252 B, sha256 `a62182381ea9713459f9510dbaebc18e5ffbdbc0edb5a1d82b104c6302ebd092`, root `MixedHeaderRo.result` line 539, one narrow import, scan clean, under the 700-line STOP.
- Status: `2026-12-30-ethlib-mixed-header-ro-r3-status.md` — exact, 81 lines, 4,977 B, sha256 `64b3d9d7651977a8a4c533de7dc63c7a6d34c7ad6df35d532f517a3240fed8ea`. It lists every r2 error fixed and the remaining compile risks.
- Root unchanged in substance from r2; only `Outcome.mk` explicit instead of anonymous structure notation. Uncompiled by Muse 1 (no fetched EthLib code built/run); Lessons M/N applied.
- Census rerun owed on PR day; rendered statement to measure at packaging (Lesson L target <20 KB, estimate 10–15 KB).
