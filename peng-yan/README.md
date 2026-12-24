# Peng–Yan and colour diversity at the Dirac threshold

The Hamilton cycle conjecture holds, and the proposed minimum-degree strengthening fails. The balanced bipartite perfect matching question also has a positive answer. Both existence results allow equality in the degree condition.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## The questions

[Danni Peng and Zhifei Yan, *Near rainbow Hamilton cycles in dense graphs*](https://arxiv.org/abs/2411.18743v1), 27 November 2024, [Conjecture 5.5, p. 11](https://arxiv.org/pdf/2411.18743v1#page=11). The [Journal of Graph Theory version](https://doi.org/10.1002/jgt.70136) appeared online on 13 September 2026. The statements, numbering and pagination here follow arXiv v1. We have not checked the journal text for changes.

> Every proper edge-colouring of a Dirac graph on $n$ vertices contains a Hamilton cycle with at least $n/2 - o(n)$ distinct colours.

[Their suggestion on p. 12](https://arxiv.org/pdf/2411.18743v1#page=12)

> It is even possible that the following stronger version of Conjecture 5.5 holds: every proper edge-colouring of a Dirac graph contains a Hamilton cycle with $\delta(G)$ distinct colours.

[Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang and Zhifei Yan, *Colour diversity in spanning structures under Dirac-type conditions*](https://arxiv.org/abs/2602.23801v1), 27 February 2026, [Conjecture 1.2, p. 2](https://arxiv.org/pdf/2602.23801v1#page=2)

> Every proper edge-colouring of an $n$-vertex graph with $\delta(G) \geq n/2$ contains a Hamilton cycle with at least $n/2 - o(n)$ distinct colours.

[Theorem 1.3, p. 2](https://arxiv.org/pdf/2602.23801v1#page=2)

> Let $1/2 < c \leq 1$ and let $n$ be sufficiently large. If $G$ is an $n$-vertex graph with $\delta(G) \geq cn$, then every properly edge-coloured $G$ contains a Hamilton cycle with at least $cn - O(\sqrt n)$ distinct colours.

[Theorem 1.6, p. 3](https://arxiv.org/pdf/2602.23801v1#page=3)

> Let $1/2 < c \leq 1$ and let $n \in \mathbb N$ be sufficiently large. Every properly edge-coloured balanced bipartite graph $G$ on $2n$ vertices with $\delta(G) \geq cn$ contains a perfect matching with at least $cn - O(n^{2/3})$ distinct colours.

[Section 5, p. 13](https://arxiv.org/pdf/2602.23801v1#page=13)

> We believe that the conclusions in Theorems 1.3 and 1.6 hold already at $c = 1/2$. It would be interesting to settle this case.

## Results

[Challenge.lean](Challenge.lean) states the three questions independently of the proofs. [Solution.lean](Solution.lean) proves the following statements.

| Declaration | Conclusion |
| --- | --- |
| `pengYan` | For every $\varepsilon>0$, all sufficiently large properly edge-coloured Dirac graphs have a Hamilton cycle with at least $(1/2-\varepsilon)n$ colours. The threshold is uniform in the graph and palette. |
| `Obstruction.counterexample` | For every size cutoff there is a properly edge-coloured complete graph beyond it in which every Hamilton cycle uses strictly fewer than $\delta(G)$ colours. This rules out both equality and an “at least” reading. |
| `matchingEndpoint` | For a properly edge-coloured balanced bipartite graph with $n$ vertices **per side** and minimum degree at least $n/2$, there is a perfect matching using at least $n/2-Cn^{2/3}$ colours. One may take $C=4$ and $n_0=1$. |

The graphs are finite, simple and undirected. A Dirac graph has minimum degree at least half its order. The degree thresholds use real division, so a threshold of $5/2$ requires degree at least three. In `pengYan` we can label the vertices by `Fin n` and the colours used by `Fin k` because both sets are finite. Relabelling preserves properness and the number of distinct colours, including the closing edge.

For the cycle let $n$ count all vertices and assume $n\ge3$. For the matching let $n\ge1$ count one part. Write $D=\delta(G)$ and suppose $2D\ge n$. For each integer $1\le t\le n$ the proofs give a structure with colour count $H$ satisfying

$$tD\le(t+1)H+2t^2+t.$$

In both settings one can therefore attain $H\ge D+1-\sqrt{8(D+1)}$. The supporting lemmas [`hamiltonSqrt`](PengYan.lean) and [`perfectMatchingSqrt`](Perfect.lean) prove this estimate. Neither is a separate comparator target. The estimate gives both Section 5 bounds at equality, with the matching error improved to $O(\sqrt n)$. The named targets state the $o(n)$ cycle conjecture and the requested $O(n^{2/3})$ matching error. The conjecture follows for $n\ge\max(3,\lceil8/\varepsilon^2\rceil)$. See [the proof](informal-proof.md) for the exchange arguments and rounding.

## Prior work

Peng and Yan's [Corollary 1.3 (p. 2)](https://arxiv.org/pdf/2411.18743v1#page=2) gives $n/4-o(n)$ under a fixed positive degree margin. They also observe on [p. 12](https://arxiv.org/pdf/2411.18743v1#page=12) that the conjecture holds for minimum degree at least $7n/8$. Their result requiring an upper bound on each colour class is a different hypothesis. Cheng et al. establish the two strict-margin estimates quoted above. For cycles we retain [their rigidity argument](https://arxiv.org/pdf/2602.23801v1#page=5) and sum [their recurrence](https://arxiv.org/pdf/2602.23801v1#page=6) with the actual colour deficit, then repair a cyclic order without a degree margin. For matchings they also maximize colour diversity in a [partial matching](https://arxiv.org/pdf/2602.23801v1#page=9) and complete it [by swaps](https://arxiv.org/pdf/2602.23801v1#page=12). Here we fix the active rows, track which colours can be omitted and allow swaps through inactive rows, so completion works at equality. The packing question in [Conjecture 5.1](https://arxiv.org/pdf/2602.23801v1#page=13) remains outside these results.

In arXiv v1, Peng and Yan [recall on p. 1](https://arxiv.org/pdf/2411.18743v1#page=1) a path obstruction that also rules out their [p. 12 suggestion](https://arxiv.org/pdf/2411.18743v1#page=12). They credit [Maamoun and Meyniel (1984), pp. 213–214](https://doi.org/10.1016/0012-365X%2884%2990073-6) with properly coloured complete graphs without a rainbow Hamilton path. We have not checked the original 1984 text. A Hamilton cycle using at least $n-1$ colours would yield such a path by deleting one edge of the repeated colour, or any edge of a rainbow cycle. [Akbari, Etesami, Mahini and Mahmoody (2007), p. 34](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p033.pdf#page=2) explicitly record the exclusion of both $n-1$ and $n$ colours and discuss the binary-vector colouring in [Lemma 1, p. 40](https://ajc.maths.uq.edu.au/pdf/37/ajc_v37_p033.pdf#page=8). We verify Maamoun and Meyniel’s [endpoint-sum construction](https://arxiv.org/pdf/2608.06369v1#page=1) directly. The novelty of the two positive endpoint results and of their formalizations is unknown.

For sufficiently large complete hosts, [Bowtell, Montgomery, Müyesser and Pokrovskiy](https://arxiv.org/pdf/2608.06369v1#page=2) obtain at least $n-2$ colours on a Hamilton cycle in $K_n$, and [Montgomery’s Latin array theorem](https://arxiv.org/pdf/2310.19779v1#page=3) gives at least $n-1$ colours on a perfect matching in $K_{n,n}$ by filling the last pair. The obstruction above makes the cycle guarantee sharp in general. Both independent results concern complete hosts.

In [Section 4, p. 9](https://arxiv.org/pdf/2601.16084v1#page=9), Ding, Hu and Jiang cite [Luyi Li and Xueliang Li (2022)](https://doi.org/10.1016/j.tcs.2022.01.012) on rainbow edge-pancyclicity under strong edge colouring. For sufficiently large $n$, [Ding, Hu and Jiang, Theorem 1.4](https://arxiv.org/pdf/2601.16084v1#page=2) characterize the exceptions to rainbow Hamiltonicity at minimum degree at least $n/2$ under the same assumption. Strong colouring requires each colour class to be an induced matching. Here each colour class need only be a matching. For example, a four-cycle with two alternating colours satisfies the latter condition alone.

Coulson and Perarnau prove rainbow results at the degree threshold for [cycles](https://arxiv.org/abs/1809.06392v1) and [perfect matchings](https://arxiv.org/abs/1711.02916v2) with a small global bound on each colour class. Properness alone allows an entire perfect matching to have one colour.

## Prior formal work

[Google DeepMind’s formalization of Cheng et al.](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2602.23801) defines `PengYanConjecture` and proves an equivalent formulation in `pengYanConjecture_iff_forall_fintype`. Its `exists_isHamiltonianCycle_colorCount_ge` and `exists_isPerfectMatching_colorCount_ge` assume fixed $c>1/2$. Their thresholds depend on the margin, so substitution cannot give the endpoint.

## Provenance and modifications

The code is distributed under [Apache 2.0](LICENSE). The two papers quoted above are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Copyright © 2024 Danni Peng and Zhifei Yan and © 2026 Xinbu Cheng, Xinqi Huang, Hong Liu, Bin Wang and Zhifei Yan for their respective works. Statements have been typeset and formalized, and the forest argument has been adapted. The works are provided without warranties under [Section 5](https://creativecommons.org/licenses/by/4.0/legalcode). No endorsement is implied.

The following table accounts for the imported files. Paths in the first group are relative to `Papers/arxiv_2602_23801/`.

| Source and files | Changes |
| --- | --- |
| [Google DeepMind, formal-papers-2026 at 704d409](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2602.23801), Apache 2.0 | The paper package supplies the statement and the forest machinery. |
| `ColoringDefs.lean`, `ForestDefs.lean`, `PathForestReach.lean`, `PathForestSurgery.lean` | Each is unchanged. |
| `Conjectures.lean` | Retains the Peng–Yan proposition and its expansion. An explicit cast of the denominator 2 retains definitional equality. |
| `PathForestTheorem.lean` | Retains the decreasing chains and rigidity results through the end of the path-forest namespace. |
| [Google DeepMind, formal-papers at 73c76b4](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics), Apache 2.0 | The following three files are under `PaperLib/Combinatorics/`. |
| `EdgeColoring/Vizing.lean` | Retains the proper edge-colouring section. |
| `EdgeColoring/RainbowConnection.lean` | Retains typed edge lists and rainbow walks. |
| `SimpleGraph/Hamiltonian.lean` | Imports local compatibility results for the closure proof. |
| [Tau Ceti contributors at d91980b](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Combinatorics/SimpleGraph), [Apache 2.0](LICENSE-TauCeti) | The following three files are under `TauCeti/Combinatorics/SimpleGraph/`. |
| `Acyclic.lean` | Retains the ordering criterion, supplies the acyclicity equivalence and drops the unused ordering dependency. |
| `PathGraph.lean` | Specifies the neighbour set in a cardinality comparison. |
| `Paths.lean` | Adds the path concatenation criterion. |

The following files implement the proofs and statements in this package. The table identifies the adaptations.

| File | Role and changes |
| --- | --- |
| `Challenge.lean` | Restates the edge-colouring and colour-count definitions, the part sizes and the conjecture using only the standard mathematical library. |
| `Solution.lean` | Exposes the three answers and derives the requested matching error from the stronger estimate. |
| `Compat.lean` | Supplies missing walk identities, closure in a complete graph and the forest edge count by summing degrees over components. |
| `PengYan.lean` | Adapts the maximizing forest count from [Google DeepMind’s formalization](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2602.23801/README.md) of [Cheng et al.’s argument](https://arxiv.org/pdf/2602.23801v1#page=4), uses the local closure lemma, counts cycle edges by distinctness and gives the explicit threshold. The main proof is named `pengYanCore`. |
| `Switch.lean` | Adapts the rotation and switch in the cited Hamiltonian source to track lost edges. Imports the local walk identities and uses finiteness in the cutting lemma. |
| `Bridge.lean` | The telescoping and partner-swap lemmas. |
| `Optimize.lean` | The rounding argument choosing the parameter t. |
| `Matching.lean`, `Perfect.lean` | The permutation exchange and its transfer to graph matchings. |
| `Counterexample.lean` | The binary-vector proof, named `Obstruction.counterexampleCore`. |

## Verify

This package pins Lean `v4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Run these commands in `peng-yan/`.

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), run the following checks. The axiom probe covers all three targets and both supporting lemmas.

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb peng-yan/formalization.yaml
bash scripts/check-challenge.sh peng-yan
python3 -I scripts/axiom-probe.py peng-yan
bash scripts/verify-comparator.sh peng-yan
```

Only the three question declarations in [Challenge.lean](Challenge.lean) use placeholders. [comparator.json](comparator.json) pairs them with their proofs in [Solution.lean](Solution.lean). Each proof uses only `propext`, `Classical.choice` and `Quot.sound`.
