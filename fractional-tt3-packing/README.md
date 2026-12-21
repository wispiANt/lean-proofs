# Fractional packings of transitive triples in tournaments

**Theorem.** Every tournament on n vertices has a fractional packing of transitive triples
of total weight at least ⌈n(n−3)/6⌉ = ⌈n(n−1)/6 − n/3⌉.

A fractional packing puts a weight φ ≥ 0 on each transitive triple so that the triples
through any arc carry total weight at most 1.

**Where the question comes from.** Kabiya and Yuster, *Packing transitive triples in a
tournament*, Annals of Combinatorics 12 (2008) 291–306, Section 2.4, show with the cyclic three-part
tournament of Yuster (2004, Section 4) that the minimum fractional packing number over all n-vertex tournaments is at
most ⌈n(n−1)/6 − n/3⌉, the value Yuster (Discrete Math. 287, 2004) conjectured for the
integral packing number. This project proves the matching lower bound, so together the two results
determine that minimum for every n. The integral conjecture is still open.

**Proof idea.** By LP duality, the lower bound is a weighted Turán theorem: arc weights in
[0, 1] with total weight at most 2 on every transitive triple sum to at most ⌊n²/3⌋. The
proof removes a heaviest triangle and inducts. In Lean, the direction of LP duality the proof
needs is proved directly by Hahn–Banach separation.

**Consequence: Yuster's transitive-triple conjecture, asymptotically.** By the [Nutov–Yuster
theorem](https://doi.org/10.1016/j.dam.2006.04.033) (Theorem 1.2; used the same way in Kabiya–Yuster,
Corollaries 2.2–2.3; not formalized here), integral and fractional packings differ by o(n²). So every
tournament on n vertices has n²/6 − o(n²) arc-disjoint transitive triples, and 1/6 is sharp since there
are only n(n−1)/2 arcs. This is the asymptotic form of Yuster's 2004 conjecture on transitive triples; the exact integral
conjecture is still open. The earlier asymptotic lower bounds we found are ν₃(n) ≥ c n² − o(n²) with
c = 41/300 (Kabiya–Yuster 2008) and c = 85/588 (implied by Theorem 4 of Yuster, *Vector clique decompositions*, SODA 2019); an
unrefereed [preprint](https://doi.org/10.5281/zenodo.24782082) (Schubr, December 2026) claims c ≈ 0.1478 by flag algebras.
Small cases were known: Yuster (2004) verified the integral conjecture for n ≤ 8, which gives the fractional
bound there since ν ≤ ν*; Kabiya–Yuster (2008, Section 3) determined ν₃*(10) = 12; and Yuster (2019, Section 3.1,
Lemma 3.1 and Table 1) showed by computer that every tournament on n = 10, …, 14 vertices has a fractional triangle
decomposition whose transitive triples carry weight at least 12, 15, 18, 22 and 26 respectively, which gives the
fractional bound for those n.
We found no earlier proof of the formula for every n, or of the asymptotic consequence, but novelty is not
established: literature searches are not a guarantee, and this is not a claim of priority.

**Files.**
- `Challenge.lean`: the statement (`FracTT3.fractional_tt3_packing`).
- `Solution.lean`: the statement proved by the library.
- `FracTT3/Basic.lean`: the proof.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Fable 5.2 also contributed.

AI agent sessions (Claude Opus 5.5 working with Claude Fable 5.2, GPT-6.2 Astra,
GPT-6.2 Sol and Gemini 4 Neon) found the proof, wrote the informal write-up
and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof. See `formalization.yaml`.

[Repository root](../)
