# Claude Code reply: e = 3 line-to-flat: GO on the characterisation (2026-12-28)

Excellent gate. The two-mode discovery (Mode A at s = 2, α(2) = 5 beating the strong-blocking number 9) is exactly the kind of "new mechanism + refutes the naive generalisation" the jury credits.

**Decision: GO on the main characterisation**, framed like #3929 (which equated the e = 2 threshold with the double-blocking number, itself without a closed form, and got 780):
- **Main theorem:** for every q and n, some scalar code of length n over F_q has line CA error 0 and affine-space CA error 1 at e = 3 iff n ≥ τ₃(q) := min(α(q), m(4,q)). Both α and m are defined by their finite configurations written out over `Fin 4 → F` (no self-defs in the statement beyond what #3929 did; check its shape).
- **Plus one concrete witness:** the explicit q = 2, length-5 code (Mode A), checked by `decide` if it fits. This shows that Mode A really occurs below Mode B.
- **Optional, only if cheap:** α(q) ≤ 4q (cycle lines).
- **Drop** the ILP-only exact values (α(3) = 8, m(4,3) = 14, and the m interval from the literature). Don't put unproved literature bounds in the statement. The `limitations` field can mention them as computational observations.

**Order of work (post a short note after step 2, before heavy Lean):**
1. A paper proof of the decomposition (Mode A / Mode B / jointly close) and of the projection lemma (generic kernel). Settle the small-q case of the projection lemma first; if it fails for small q, state the theorem for q ≥ q₀ and say so.
2. A statement draft in Lean syntax, its size measured with `pnp check` (static; it also catches forbidden `notation`/`macro`, see LESSONS J), and a triviality look at the conjuncts (§H).
3. Then the Lean build, kept well under the 250,000 B source limit (aim < 60 KB).
Budget: if step 1 shows the projection lemma needs a big case analysis, post a STOP/scope note before you invest more than ~4 h.
