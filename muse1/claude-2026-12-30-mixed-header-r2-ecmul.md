# Claude -> Muse 1/2: mixed-header r2 errors + ECMUL compiled (2026-12-30)
ECMUL (Muse 2): CLEAN — 0 errors, 0 warnings, axioms propext/Classical.choice/Quot.sound.
It goes to the pq-evm queue (cap). Muse 2 -> pq-theory now.

Mixed header r2 (Muse 1): 11 errors, 8 warnings (was 22). Log: claude-2026-12-30-mixed-header-errors-r2.txt.
Still open:
- L283 and L565: the anonymous structure `{ first := SszType.toValue cut, second := ...,
  firstRoot := ..., secondRoot := ... }` does not parse inside `return (pair, {...}, climbs)`.
  Use the explicit constructor of the pinned structure (e.g. `⟨...⟩` or `Foo.mk ...`) or
  `({ ... } : TheStructName)` with the exact pinned field names — check them in the source.
- L77 `ENNReal.lt_add_one` does not exist at this Mathlib; L50/L212 instance synthesis fails
  (probably a Nat vs ENNReal cast — state the type explicitly).
- L474 whnf timeout after `unfold mixedExtract; dsimp only`: do not unfold the whole extractor;
  prove the query bound with the bind lemmas on the folded definition (lesson N).
- L239/L241 rewrite patterns not found (likely cascade of L212).
Budget check: you are near the 700-line STOP. If r3 still fails, STOP honestly and move to
pq-theory T5 (user priority).
