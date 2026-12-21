# A counterexample to the k = 4 case of Yuster’s directed cycle conjecture

**Theorem.** There is a finite loopless digraph $D$ with $\tau_4(D)>2\nu_4(D)$. Here $\tau_4$ is the fewest arcs that meet every directed 4-cycle, and $\nu_4$ is the most pairwise arc-disjoint directed 4-cycles. Each cycle has four distinct vertices. Opposite arcs are allowed; parallel arcs in the same direction are not.

**Source.** This disproves the case $k=4$ of Conjecture 1.5 in R. Yuster, [*Packing and covering a given directed graph in a directed graph*](https://arxiv.org/abs/2312.01901), SIAM Journal on Discrete Mathematics 38(1) (2024), 43–54. Adding isolated vertices preserves both numbers, so there are counterexamples at every sufficiently large order. We found no earlier disproof of this case; this is not a claim of priority.

**Proof idea.** The counterexample has $2^{40}5^{72}$ vertices arranged in layers over a finite-field vector space. Explicit weights upper-bound the size of any packing. For the cover bound, retained paths force certain closing arcs to be deleted; a mixing estimate controls the remaining arcs between clusters. See the [informal proof](informal-proof.md) for the construction and inequalities.

**Files.**
- `Challenge.lean`: the conjecture and its negation, with a deliberate `sorry` at `YusterC4.disproof`.
- `Solution.lean`: the proved `YusterC4.disproof`.
- `YC4.lean` and `YC4/`: the proof library. `YC4/Statement.lean` repeats the Challenge definitions so the proof does not import the deliberate hole.

The Lean theorem proves the negation of the universal inequality. The isolated-vertex argument is given in the informal proof, not formalized separately.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

AI agent sessions (Claude Opus 5.5 working with GPT-6.2 Astra
and GPT-6.2 Sol) found the proof, wrote the informal write-up
and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof. See `formalization.yaml`.

[Repository root](../)
