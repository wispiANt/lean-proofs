# Rainbow diamonds at maximum degree six

**Theorem.** Every finite simple graph of maximum degree at most six has a proper edge colouring with at most 21 colours in which every diamond is rainbow. A diamond is a copy of the four-vertex complete graph with one edge omitted. The omitted pair may also be adjacent in the host graph. The bound is sharp: the 21 edges of the complete graph on seven vertices must all receive distinct colours.

**Source.** This proves the degree-six case of Conjecture 1.4 in R. Wang, [*Proper edge coloring with rainbow diamonds*](https://arxiv.org/abs/2606.06831v2), arXiv:2606.06831v2. Wang proves the cases of maximum degree at most five with the degree-dependent bound. We found no earlier proof of the degree-six case; this is not a claim of priority.

**Proof idea.** Use Wang's counting and greedy extension argument (Lemma 3.1, the colour count before Lemma 3.2, and Lemma 3.2) after deleting a vertex. If the test fails everywhere, every vertex has degree six. Counting shared neighbours outside each neighbourhood leaves only four types of neighbourhood. Applying the same constraints at adjacent vertices leaves two possible connected graphs, complete multipartite graphs that can be coloured with 9 and 12 colours. See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the statement, `Diamond6.rainbow_diamond_degree_six`.
- `Solution.lean`: the proved statement.
- `Diamond6.lean` and `Diamond6/`: the proof library, including a kernel-checked classification of the possible neighbourhoods.

The Lean statement uses a fixed 21-colour palette for the whole range of maximum degrees at most six. It does not formalize sharpness or Wang's smaller bounds at smaller degrees.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

AI agent sessions (Claude Opus 5.5 working with GPT-6.2 Astra
and GPT-6.2 Sol) found the proof, wrote the informal write-up
and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof. See `formalization.yaml`.

[Repository root](../)
