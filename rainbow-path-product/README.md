# Edge products without a rainbow path on four vertices

For **2k graphs with k positive**, the clique construction suggested by [Frankl, Győri, He, Lv, Salia, Tompkins, Varga and Zhu](https://arxiv.org/pdf/2204.07567v3#page=10) is asymptotically optimal for the product of edge counts **exactly when k ≥ 4**. The second closing problem on p. 10 of arXiv v3 leaves the objective implicit. The [journal version](https://doi.org/10.37236/11676) (§4, p. 10) explicitly asks about the product of edge densities. For fixed n ≥ 2 the normalization is common to all systems.

Take m simple graphs on the same n vertices. Edges may belong to several graphs. A rainbow path uses four distinct vertices and assigns its three consecutive edges to three distinct graphs containing them. Write M for the maximum edge product among systems without such a path. Set Dᵢ = 2eᵢ/n² for edge count eᵢ.

For fixed even m ≥ 2 and also for every fixed m ≥ 7, M/n^(2m) tends to (d/2)^m. Here d is 4/m² through six colors and 1/(2m−1) from seven onward. The table compares limiting geometric means of the densities. The seven-color column extends the example beyond the question.

| m | 2 | 4 | 6 | 7 | 8 |
|---|---|---|---|---|---|
| Optimum | 1 | 1/4 | 1/9 | 1/13 | 1/15 |
| Suggested construction | 1/3 | 1/7 | 1/11 | 1/13 | 1/15 |

At two colors the prohibition is vacuous. At four, Theorems 7 and 8 on p. 8 of arXiv:2204.07567v3 give the limit 1/4096. [Babiński and Grzesik](https://arxiv.org/pdf/2211.02308v2#page=2) settle the minimum edge count in Theorem 1. The paired cliques used here for six graphs and the shared independent set for larger systems occur in the examples following their Theorem 3. In particular, the six-color example already refutes unrestricted optimality. For n divisible by three, give each of three disjoint equal cliques two colors. Each graph has (n/3)(n/3−1)/2 edges, so its density tends to 1/9, exceeding 1/11. This product comparison follows from their construction. Their minimum bound alone leaves the product upper bound open to unequal densities. Priority for the general product result is unknown.

## Statements and proof

[Challenge.lean](Challenge.lean) contains standalone definitions and five intentional proof placeholders. [Solution.lean](Solution.lean) imports the proofs through [Question](RainbowP4/Question.lean), [Product](RainbowP4/Product.lean) and [Defs](RainbowP4/Defs.lean). See the [informal proof](informal-proof.md) for the palette counts and the extra parity argument at seven colors.

| Target in RainbowP4 | Conclusion |
|---|---|
| proposed_free | The construction is admissible for every m and n. |
| question | For k ≥ 1 and m = 2k its edge product divided by M tends to one iff k ≥ 4. |
| maxEdgeProduct_tendsto | The normalized maximum has the limit above. |
| product_theorem | For positive n and even m ≥ 2 or any m ≥ 8, a maximizing system exists and its density product differs from d^m by at most 4m/n. |
| seven | For m = 7 and n positive the corresponding estimate is 28/n about (1/13)^7. |

The error is additive. There is no classification of finite maximizers or sharp product claim here for three or five colors.

Related Lean work includes [PaperLib’s `SimpleGraph.RainbowFree`](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Combinatorics/ExtremalGraphTheory/RainbowSubgraph.lean), which specializes to this prohibition on a four-vertex path, and [Formal Conjectures’ `rainbowEx`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/Arxiv/2312.15956/RainbowTuranDensity.lean), which optimizes the minimum edge count.

## Verify

Use Lean v4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the [repository root](https://github.com/wispiANt/lean-proofs) with Python, PyYAML, Ruby, Elan and bubblewrap available, run

```sh
p=rainbow-path-product
ruby scripts/validate-formalization.rb "$p/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$p" && lake exe cache get)
scripts/check-challenge.sh "$p"
(cd "$p" && lake build)
python3 -I scripts/axiom-probe.py "$p"
scripts/verify-comparator.sh "$p"
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The five targets are listed in [comparator.json](comparator.json).

## Provenance and review

| Files | Origin and changes | License |
|---|---|---|
| Challenge.lean, Solution.lean, RainbowP4/ | Project proofs and definitions with public module headers. No external proof code copied. | Apache-2.0 |
| lakefile.toml, lean-toolchain, comparator.json, docs and metadata | Project configuration and writing following the [repository layout](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter). | Apache-2.0 |
| lake-manifest.json | Lake dependency lock from the pinned configuration. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is imported as a dependency. | Apache-2.0 |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The mathematical argument for even m received an internal check. Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization. Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Only a comment changed in the Lean files. The comment in RainbowP4/Product.lean now restricts the neighbor bound to the relevant color and core. No human review is claimed.
