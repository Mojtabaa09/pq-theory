# SuperFastHash rebuild — gate200 Q7

Claim: `kraken-aarch64-superfasthash-32byte-correct`, exactly-32B.
Paper/census: `../gate152-superfasthash-paper.md` (PARTIAL census,
authenticated re-census owed at packaging, overlap = STOP).
Remedy (Claude gate200): rebuilt on our komihash scaffold
(accepted #6835), every identity field replaced from scratch
(rule 12). Foreign-0x grep before delivery: only 0xFFFF (m16)
and 0xFFFFFFFF (m32) occur; no komihash/t1ha2 constants remain.

Equations (Hsieh reference C, normative source; no pinned
upstream Lean spec claimed): h=32; 8 rounds over 16 LE halfwords
a_i=low16(word_i), b_i=high16(word_i): h+=a_i; tmp=(b_i<<11)^h;
h=(h<<16)^tmp; h+=h>>11, mod 2^32; avalanche h^=h<<3; h+=h>>5;
h^=h<<4; h+=h>>17; h^=h<<25; h+=h>>6. Lean file simulates
mod-2^32 in 64-bit registers with m16/m32 mask lanes; Python
masked-64 model matched mod-2^32 model on 10,000 random inputs;
vectors zero32 d27a4faf, bytes 0..31 49c608c2, ff32 7c3c6632.

Generator: `gen_transplant.py` (shared with foldhash scaffold).
New step lemma `s_eor_lsl`. 111 directives.

Compile verified 2027-01-01: exit 0, 179.7s, axioms
[propext, Classical.choice, Quot.sound], source 247,618B
(< 250,000B cap) sha256
33d5fdf52984159151718b72599438acabf457cd841ca2f30f4f54c2d2b4bb2f,
root statement 8,915B, 111 directives.
