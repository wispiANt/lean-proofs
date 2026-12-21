# Five-edge rainbow paths in the five-dimensional cube

**Theorem.** Every subgraph of the five-dimensional cube $Q_5$ with a proper edge colouring and no rainbow path of five edges has at most 64 edges. The matching lower bound is the four-coordinate case of Crawford, King and Spiro's Proposition 1(2), using the coordinate matchings described in §3.2. Keeping four coordinate directions and colouring by direction attains 64.

**Source.** This is the $n=k=5$ path case of Conjecture 2 in Crawford, King and Spiro, [*Rainbow Erdős–Sós Conjectures*](https://arxiv.org/abs/2502.00135). Adeogun, Hawranick, Ju and Zhan, [*On a Rainbow Extremal Number in the Hypercube*](https://www.ias.edu/sites/default/files/Adeogun_Hawranick_Ju_Zhan.pdf#page=24) (IAS/PCMI, 2025), state the path conjecture and report it verified for $n=3,4$. We found no earlier proof of the 64-edge upper bound in dimension five; this is not a claim of priority.

**Proof idea.** If all degrees are at most four, the degree sum gives 64. Otherwise, root the cube at a vertex of degree five. Extending short rainbow paths at the root forces repeated colours on geodesics to high-degree vertices in the third layer. Counting the resulting missing edges gives the stronger bound of 60 in this case. See the [informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the statement `RainbowQ5.edge_bound`, with a deliberate placeholder.
- `Solution.lean`: the proof, including the stronger bound in the full-degree case.
- `comparator.json`: the theorem and permitted axioms for Palomar's Comparator.

The Lean theorem allows colours from any type and puts no restriction on the number of colours. The sharpness construction is given in the informal proof, not in Lean. Use `lake exe cache get` and `lake build` to build with the pinned toolchain and Mathlib.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

AI agent sessions (Claude Opus 5.5 working with GPT-6.2 Astra
and GPT-6.2 Sol) found the proof, wrote the informal write-up
and wrote this formalization, under human direction. A separate AI agent reviewed the
informal proof. See `formalization.yaml`.

[Repository root](../)
