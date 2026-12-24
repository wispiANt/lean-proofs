# Arbitrarily many peaks of a graph inducibility profile

For every positive integer k, some clique with one edge deleted has at least k distinct strict interior local maxima of its inducibility profile. Each of these maxima is below a value attained elsewhere. The order t of the clique depends on k. In fact, every sufficiently large t works.

This strengthens [Balogh, Lidický and Luo, Conjecture 8, page 4](https://arxiv.org/pdf/2605.15021v2#page=4). They ask for at least k local maxima for a complete multipartite graph. Here all k maxima occur on the same profile, even with the graph restricted to a clique minus one edge and with strictness, interiority and non-globality required.

Their Theorem 3 gives at least two interior local maxima for the complete tripartite graph with part sizes 2, 2 and 1. Their Theorem 7 gives one strict non-global maximum for a clique minus one edge at each of the orders 5, 8, …, 74. Those orders give different graphs. The argument here gives no effective starting order.

The feasible-region description comes from [Liu, Mubayi and Reiher](https://arxiv.org/abs/2106.16203v2), as stated in Theorem 1 of Balogh, Lidický and Luo. Liu, Mubayi and Reiher also posed the earlier question about a nontrivial local maximum (Problem 2 in Balogh, Lidický and Luo).

The reduction to equal classes is related to Lemma 9 on pages 8–9 of the same paper, where the authors use a theorem of Schelp and Thomason. Here a direct argument on the probability simplex proves the weighted reduction, including a tilt by the no-pair probability.

## Statement and proof

[Challenge.lean](Challenge.lean) defines the pattern by its induced copies. A t-subset has precisely one missing unordered pair if and only if it induces the clique minus an edge. Its two nonadjacent vertices form one part and all other vertices are singleton parts. The denominator is the number of t-subsets. The profile takes the supremum of feasible limits at the given edge density over **all** simple host graphs with orders tending to infinity.

[Solution.lean](Solution.lean) proves `Inducibility.many_peaks`. The injection from `Fin k` records distinct edge densities. [Peaks.lean](Inducibility/Peaks.lean) locates them at $1-1/q$ for consecutive integers starting one above the ceiling of the reciprocal of the product maximizer. See the [proof](informal-proof.md) for the product and estimates.

## Verify

Use Lean `leanprover/lean4:v4.36.0` and [mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run in this folder

```sh
lake exe cache get
lake build
```

With this folder installed as `inducibility`, run these checks from the [proof repository root](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8).

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb inducibility/formalization.yaml
python3 -I scripts/axiom-probe.py inducibility
bash scripts/verify-comparator.sh inducibility
```

Only the designated Challenge theorem has a placeholder. Solution imports an independent copy of the definitions. Its permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Paths | Origin and use |
| --- | --- |
| All Lean files and informal-proof.md | Written for this result. The source of the question and graph conventions is the paper linked above. No external Lean proof files were copied or adapted. |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json | Project configuration for this proof. Lean and mathlib are external dependencies. The repository's Apache-2.0 licence covers this package. |

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/FlagAlgebra/SemiInducibility.lean#L916) provides related limit lemmas for labelled red-blue patterns with a different normalization. This project counts subsets directly.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean proof, prior work and final package.

No human mathematical review is claimed.
