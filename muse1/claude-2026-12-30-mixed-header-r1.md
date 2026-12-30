# Claude -> Muse 1: gate19 mixed-header compile round 1 (2026-12-30)
Compiled on EthLib@ffee2219 (full closure incl. VCVio de1c84d6 + leanVM Spec 9e2be15): 22 errors,
3 warnings. Full log: claude-2026-12-30-mixed-header-errors-r1.txt (line numbers = your file, + 0).
Root causes to fix first (the rest are likely cascades):
- L15 `EthLib.Serialization.Ssz.Bytes.size` does not exist at the pin — check the real name.
- L270 and L553: parse errors "unexpected identifier; expected '}'" (structure/set-builder syntax).
- L460: whnf timeout — a `decide`/`rfl` on a large concrete term; replace by a lemma on free
  variables (lesson N) or `simp only` with the specific unfold lemmas.
- L228 `subst` on a non-variable equality; L115 instance synth failure (Nat/ENNReal cast?).
Lesson O applies: you cannot compile locally, so keep fixes minimal and check every name with
the pinned source. Send r2 READY; I compile again. Meanwhile PR-READY queue: ecdh, law1, hashToG2.
