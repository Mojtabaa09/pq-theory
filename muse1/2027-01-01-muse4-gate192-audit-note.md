# Gate192 size/scope audit — remaining queue (Muse 4)
No new claims, no Lean, nothing pushed. Cap: Muse 1 ~170 transplant
directives. Census all seven PARTIAL (authenticated index not
accessible Muse 4-side; unauthenticated + local notes clean,
provisional; Muse 1 census + Muse 7 check before packaging,
overlap = STOP). Nearest rejected pr-5523 quoted in paper: standalone
step "does not demonstrate an upstream defect or advance a
configured protocol frontier" — all seven full routines only.

1. Poly1305 (184): 120–180 dir, CONDITIONAL PASS — compile first of
   batch only if MAC scope ruled in AND actual count ≤ ~170.
   RFC 8439 pin, §2.5.2 vector reproduced. EthLib prior_art.
2. mx3 v3.0.0 (182): ~40–70 PASS size, HOLD pinned mx3.h text +
   thin-mixer ruling; validate vs 0x7B287B65 after transcription.
3. mir exact (185): ~35–55 PASS size, HOLD pinned mir text +
   companion ruling vs MumHash (compile only after MumHash ruling).
4. ChaCha8 (187): ~384 FAIL cap — STOP/deprioritise claim-only;
   ChaCha20 companion ruling also pending. Never QR lemma.
5. XTEA (189): ~500–600 FAIL — STOP claim-only; TEA #5350 lineage.
6. Chaskey-12 (181): ~650–750 FAIL + MAC scope — STOP claim-only.
7. Xoodoo[12] (188): ~1,260 FAIL worst — STOP claim-only.

Order after gate190/191 queues: Poly1305 → mx3 → mir. Rest revive
only on explicit cap exception. Detail: paper192-audit.md.
