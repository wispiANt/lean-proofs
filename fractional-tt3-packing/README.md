# Fractional packings of transitive triples in tournaments

**Theorem.** Every tournament on n vertices has a fractional packing of transitive triples
of total weight at least ⌈n(n−3)/6⌉ = ⌈n(n−1)/6 − n/3⌉.

A fractional packing puts a weight φ ≥ 0 on each transitive triple so that the triples
through any arc carry total weight at most 1.

**Where the question comes from.** Kabiya and Yuster, *Packing transitive triples in a
tournament*, Annals of Combinatorics 12 (2008) 291–306, Section 2.4, show with a cyclic three-part
tournament that the minimum fractional packing number over all n-vertex tournaments is at
most ⌈n(n−1)/6 − n/3⌉, the value Yuster (Discrete Math. 287, 2004) conjectured for the
integral packing number. This project proves the matching lower bound, so together the two results
determine that minimum for every n. The integral conjecture is still open.

**Proof idea.** By LP duality, the lower bound is a weighted Turán theorem: arc weights in
[0, 1] with total weight at most 2 on every transitive triple sum to at most ⌊n²/3⌋. The
proof removes a heaviest triangle and inducts. In Lean, the duality step is proved
directly by Hahn–Banach separation.

**Context.** Using the [Nutov–Yuster theorem](https://doi.org/10.1016/j.dam.2006.04.033)
(not formalized here), the result gives n²/6 − o(n²) arc-disjoint transitive triples in
every tournament.

**Files.**
- `Challenge.lean`: the statement (`FracTT3.fractional_tt3_packing`).
- `Solution.lean`: the statement proved by the library.
- `FracTT3/Basic.lean`: the proof.

**AI disclosure.** AI agent sessions (Claude Opus 5.5 working with Claude Fable 5.2, GPT-6.2 Astra,
GPT-6.2 Sol and Gemini 4 Neon) found the proof, wrote the informal write-up
and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof. See `formalization.yaml`.
