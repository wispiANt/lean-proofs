# Spanning biclique colorings requiring 2k − 1 components

This candidate formalizes the following result. For every sufficiently large k, **cov(2,k) = 2k − 1**. Here cov(2,k) is the least number of monochromatic connected components sufficient to cover the vertices of every finite spanning k-colored biclique with nonempty shores. A single threshold works for all residues.

There is also an explicit progression. Put **s = 8¹⁰⁰, R = 11¹⁰⁰, r = 100sR**. For every natural number **M ≥ 100r²**, let **k = rsM**. There are finite nonempty shores and a coloring of every cross edge with k colors in which every vertex sees every color and the minimum number of monochromatic connected components covering all vertices is **2k − 1**.

If the formalization faithfully captures the intended problem, these examples disprove the bound proposed by András Gyárfás and Jenő Lehel in the formulation of [Chen et al., Conjecture 2, p. 2](https://arxiv.org/pdf/1212.6861v1#page=2) and [Hawranick and Luo, Conjecture 1.3, p. 2](https://arxiv.org/pdf/2603.04704v1#page=2). Via the [informal hypergraph translation](informal-proof.md), which is outside the Lean proof, the word construction also refutes [Conjecture 5, p. 16](https://arxiv.org/pdf/1212.6861v1#page=16) and [Aharoni et al., Conjecture 1.2, p. 2](https://arxiv.org/pdf/2309.03735v2#page=2). On the explicit progression, `progression` and `universal` together give cov(2,k) = 2k − 1 in [Hawranick and Luo, Question 1.9, p. 3](https://arxiv.org/pdf/2603.04704v1#page=3). Question 1.9 asks for all k ≥ 4. The two constructions leave the remaining values of k ≥ 4 undetermined.

## Statements

[Challenge.lean](Challenge.lean) gives the definitions and five statements. [Solution.lean](Solution.lean) supplies their proofs. See the [argument](informal-proof.md) for the construction and counting estimates.

| Declaration in Biclique | Meaning |
|---|---|
| universal | Given opposite endpoints and a finite palette, at most 2k − 1 components suffice, even without spanning. |
| words | Two nonempty finite indexed families have one symbol per color, agree in exactly one coordinate across shores and have matching support. Every set of tagged symbols meeting all words has at least 2k − 1 elements. |
| progression | A spanning coloring attains the bound for every M in the stated range. |
| counterexample | The unrestricted universal 2k − 2 bound for k ≥ 2 is false. |
| eventual | There exists K ≥ 4 such that for every k ≥ K the least universal spanning budget is 2k − 1 and a finite spanning example attains it. |

A component is a pair of a color and a Mathlib connected component of its graph on the disjoint sum of the shores. A finite set of these pairs covers when the union of their supports is the entire vertex set. Different components of one color may be chosen and supports may overlap. Duplicating a selected component has no benefit. The lower bound applies to every such cover. The upper bound supplies one of exactly the asserted size in the construction.

## Earlier work

Gyárfás records the joint conjecture with Lehel on [p. 40 of his 1977 thesis](https://users.renyi.hu/~gyarfas/Cikkek/11_Gyarfas_ParticiofedesekEsLefogohalmazokHipergrafokban.pdf). Enlarging each connected monochromatic subgraph to its component preserves the cover. Pages 40–42 already give the elementary endpoint bound and a permutation example requiring 2k − 2 components without the spanning requirement. [Chen et al., Theorem 1 and §2](https://arxiv.org/pdf/1212.6861v1) prove the conjectured bound for 2 through 5 colors and give the reduction to spanning colorings with biclique components.

[Gyárfás and Király, §4](https://arxiv.org/pdf/1604.02791) distinguish the spanning maximum from the unrestricted one. [Hawranick and Luo, Theorems 1.7–1.8](https://arxiv.org/pdf/2603.04704v1) give the spanning value k for k = 2, 3. Their higher-uniformity theorem requires at least three parts. The lower bounds here concern the two-part case. A Ryser example with one intersecting family of rank k and transversal number k does not supply the pair required here. Duplicating that family leaves its transversal number unchanged.

## Provenance

| Files | Source and changes |
|---|---|
| Challenge.lean, Biclique/Defs.lean, Biclique/Graph.lean | Adapted from [wispiANt's Király development](https://github.com/wispiANt/lean-proofs/tree/2cce1fa4abad69b4cf955fde1b9b732e72d99967/kiraly/Kiraly), Apache-2.0. Retain mono, Component, Covers from Defs and transfer from Lower in namespace Biclique. Generalize Spanning, replace the lower-bound statement with Sharp, and add the exact-cross construction and endpoint argument. |
| Component representation | The earlier model follows [Google DeepMind's Liu–Yang formalization](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2609.17567/Papers/arxiv_2609_17567/MonochromaticCover.lean#L95-L104), CC0 1.0. Here colors are arbitrary and covers use Finset. The related `hasMonochromaticCover_three_of_pseudorandom` and `three_component_bipartite` concern two colors and include the three-component upper bound for large balanced complete instances. They supply no lower bound here. No proof code from that project is imported. |
| Lake files and comparator.json | Adapted from the [same Király project](https://github.com/wispiANt/lean-proofs/tree/2cce1fa4abad69b4cf955fde1b9b732e72d99967/kiraly), Apache-2.0, with new package and targets. Its setup derives from [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter). |
| Biclique/SeedDefs.lean | Generated by this project's generate.py from the pairs on seven points and two private tiles per point. Reproduce with `python3 generate.py > Biclique/SeedDefs.lean`. Lean checks the finite identities in SeedBasic and SeedData. |
| Biclique/Seed*.lean, Loom, Product, Serial, Hall, Graph and Defs | The two constructions share wispiANt’s seed, substitution, matching and graph proofs. Defs includes both the progression constants and Budget. Half adapts the serial estimate. |
| Biclique/Assembly.lean, LayoutAssembly.lean, Construction.lean and Biclique.lean | The progression and eventual proofs have separate assembly modules and one library entry point. Four counting helpers in Count and Cases have a progression_ prefix to distinguish them from the variable-width versions. |
| Remaining Lean files | Proofs for the two constructions. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0, supplies graph connectivity, Hall's theorem and finite counting tools. |

The substitution adapts [Aharoni et al., §5.2](https://arxiv.org/pdf/2309.03735v2#page=10) with a residual estimate. The transfer uses the path invariant in [OpenAI, proof of Corollary 1.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Balanced-Counterexamples-to-Rysers-Conjecture-at-Prime-Orders-September-27-2026/paper.pdf), applied to cross pairs.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization. Expert mathematical review is needed before publicly claiming a disproof of the 1977 conjecture.

No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In this directory run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) on Linux with Bubblewrap, Python with PyYAML and Ruby run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb biclique/formalization.yaml
python3 -I scripts/axiom-probe.py biclique
scripts/verify-comparator.sh biclique
```
