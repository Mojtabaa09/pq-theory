مارینا، یک PR آماده برای ارساله.

(2 PRs, pq-evm-blueprints: secp256k1-ecdh-exact-fibers-image @b940bb3; frame-least-memory-bound-every-gas @c5a9acb — waiting: user opens PRs + Check comments)

Compile results: ECDH (Muse 2) and Law 1 r3 (Muse 3) both clean, 0 errors/warnings, standard axioms;
packaged and pushed. Notes: Law 1 artifact uses the non-module form (`module` line dropped,
`public import` -> `import`; recompiled clean). Track protocol pin rotated to pnp.fun@569772d0
(EthLib pin unchanged ffee2219). Muse 3: next Law 4 paper-first, gate before Lean. Muse 2: free —
pick the next EthLib explicit SOUNDNESS gap, paper-first, gate.
