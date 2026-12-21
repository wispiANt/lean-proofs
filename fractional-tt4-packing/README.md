# Fractional packings of transitive 4-tournaments

**Theorem.** Every tournament on n vertices has a fractional packing of transitive 4-tournaments (TT4) of
total weight at least (3/4)·(C(n,2) − t₇(n)), where t₇(n) is the number of edges of the balanced complete
7-partite graph. For n ≤ 16 the minimum over n-vertex tournaments is exactly C(n,2) − t₇(n).

A fractional packing puts a weight ≥ 0 on each TT4 so that the TT4s through any arc carry total weight at
most 1.

**What is formal.** Lean proves, for every n and every tournament on n vertices:
- the main bound ν₄*(T) ≥ (3/4)(C(n,2) − t₇(n)) (`FracTT4.nu4Star_ge`);
- for n ≤ 16, the exact minimum f(n) = C(n,2) − t₇(n): the lower bound for every T, and a tournament
  attaining it (`FracTT4.nu4Star_ge_exact`, `FracTT4.nu4Star_exact_attained`, `FracTT4.f_exact`);
- the eight-vertex local lemma behind the main bound (`FracTT4.local8`).

**What is informal.** For each tournament, the integral and fractional TT4 packing numbers differ by o(n²) by Kabiya–Yuster, Corollary 2.2, a specialization of Nutov–Yuster, Theorem 1.2. Corollary 2.3 gives the corresponding comparison of the minima. Thus every n-vertex tournament has at least (3/56)n² − o(n²) arc-disjoint TT4s. The transfer is not formalized. This improves the lower bound 113/3000 of Kabiya
and Yuster (*Packing transitive triples in a tournament*, Annals of Combinatorics 12 (2008), Proposition 4.3)
to 3/56 ≈ 0.0536. The upper bound 1/14 is unchanged. Yuster (2004, §4) gives the blow-up of the unique TT4-free seven-vertex tournament (the quadratic-residue tournament). Kabiya–Yuster (2008, §4.1) observe that it also bounds fractional packings. We formalize that construction as the upper-bound half of the exact result.
We conjecture that 1/14 is the answer (Conjecture F4 in `informal-proof.md`).

**Proof idea.** Take an optimal fractional TT4 cover (LP duality), delete a seven-set of minimum inside
weight, and induct. The eight-vertex local lemma gives at least 3/4 in link weight from each remaining vertex
into the deleted set. The local lemma, and a charged form of it used for
the exact values, are proved by exact rational LP certificates for all 58,368 marked eight-vertex cases,
checked in the Lean kernel.

As of 2026-12-08, our search found no earlier proof of an asymptotic arc-disjoint TT4 packing lower bound of at least 3/56, or of the exact minimum fractional TT4 packing number for n = 9 or 11 ≤ n ≤ 16. Novelty is not established; this is not a claim of priority.

This is the TT4 member of the same family as `fractional-tt3-packing` (transitive triples).

**Files.**
- `Challenge.lean`: the statements.
- `Solution.lean`: the statements proved by the library.
- `FracTT4/Defs.lean`: the definitions of `Challenge.lean`.
- `FracTT4/Recurrence.lean`: LP duality, the deletion recurrence and the main bound.
- `FracTT4/Eight.lean`, `FracTT4/Exact.lean`: every 8-tournament has a TT4; the QR₇ blow-up upper bound.
- `FracTT4/Local8/`, `FracTT4/Charged8/`: the two local lemmas (checker, soundness, coverage tables,
  certificate shards). `FracTT4/DualCert.lean`: the decidable certificate form of the local lemma.
- `FracTT4/Main.lean`: the five theorems.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

AI agent sessions (Claude Opus 5.5 coordinating GPT-6.2 Sol) found the proof, wrote the
informal write-up and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof, and another audited the Lean statement. See `formalization.yaml`.

[Repository root](../)
