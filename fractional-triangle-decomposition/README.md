# Fractional triangle decompositions of tournaments

**Theorem.** Every tournament on n ≥ 3 vertices has a fractional triangle decomposition
in which the transitive triples carry weight at least n(n−3)/6. Equivalently, the cyclic
triangles carry weight at most n/3.

A fractional decomposition puts a nonnegative weight on each triangle, transitive or
cyclic. The triangles through each arc must have total weight exactly 1.

**Where the question comes from.** Yuster, [*Vector clique decompositions*](https://arxiv.org/abs/1902.00682)
(SODA 2019), asks in Conjecture 1 (Section 3.1) whether full triangle decompositions can be
asymptotically all transitive. Yuster's Table 1 reports the lowest optimal transitive weights found in its
search. Together with Lemma 3.1, these give lower bounds of 12, 15, 18, 22 and 26 for all tournaments of
orders 10, 11, 12, 13 and 14, respectively.

**Proof idea.** In the LP dual, arc weights can be negative, but each triple has weight
at least 0 and each transitive triple at least 1. Remove a triple of minimum weight.
Each outside vertex contributes at least 1 on its three arcs to that triple: if the
minimum is below 1, the triple is cyclic, and a 4-vertex tournament has at most two cyclic
triangles. Induct on the remaining vertices. In Lean, the needed direction of LP duality
is proved directly by Hahn–Banach separation.

**Consequence: Yuster's Conjecture 1.** The fractional transitive proportion is at least
(n−3)/(n−1), which tends to 1. Yuster's Theorem 1, part 2 (p. 4; tournament case in
Section 2.5, proved there by a short sketch following the graph case; not formalized here) transfers this limit to integral decompositions.
Every tournament on n ≡ 1 or 3 (mod 6) vertices therefore has a full triangle decomposition
with only o(n²) cyclic triangles.
We found no earlier proof of Conjecture 1 or of the fractional bound for every n, but novelty is not established: literature searches are not a guarantee, and this is not a claim of priority.

**Sharpness and relation to packing.** For 3 | n, split the vertices into three equal
parts and orient arcs between parts cyclically, as in Yuster (2004, Section 4).
Each transitive triple uses an internal arc, and there are only n(n−3)/6 such arcs.
The regular 5-vertex tournament has optimal transitive weight D* = 5/3, so the bound
cannot be rounded up in general. This strengthens [fractional-tt3-packing](../fractional-tt3-packing/)
at the unrounded bound by requiring a full decomposition, not just a packing.

**Files.**
- `Challenge.lean`: the statement (`FracDec.fractional_decomposition`).
- `Solution.lean`: the statement proved by the library.
- `FracDec/Basic.lean`: the proof.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statement, fractional bound and its application.

No human mathematical review is claimed.

[Repository root](../)
