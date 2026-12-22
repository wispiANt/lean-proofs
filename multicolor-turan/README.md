# A six-vertex counterexample for multicolor Turán numbers

[Cheng, Gerbner and Zhang, Conjecture 1.8](https://arxiv.org/pdf/2611.40048v1#page=4) states that two conditions on an $r$-uniform hypergraph $F$ are equivalent.

(i) For every sufficiently large fixed $k$, the multicolor extremum equals $k$ times the ordinary Turán number of $F$ for all sufficiently large $n$. The threshold on $n$ may depend on $k$.

(ii) For some constant $c>0$ and all sufficiently large $n$, forbidding all hypergraphs obtained from $F$ by deleting one edge lowers the ordinary Turán number by at least $cn^r$.

The authors explain why (i) implies (ii) on p. 4 and treat special cases in Theorems 1.6, 1.7 and 1.9. The counterexample below disproves the converse.

**The equivalence fails for $F=\{123,124,345,356\}$.** Here $123$ denotes the triple $\{1,2,3\}$. Deletion gives the predicted drop. Yet for every $k\ge1$ and $n\ge216k$ the multicolor extremum exceeds the proposed value by at least $n^3/108$.

Write $\operatorname{ex}(n,F)$ for the largest number of edges in an $F$-free triple system on $n$ vertices. In the multicolor version $\operatorname{ex}_k(n,F)$ we maximize the sum of edge counts over $k$ systems on the same vertices. A forbidden rainbow copy requires an injective vertex map and a choice of a distinct system containing each image edge. The same system may occur at several indices. The family $F(1)$ keeps all six vertices after each possible single-edge deletion.

## Results

The [statement](Challenge.lean) and [solution](Solution.lean) use the namespace `MulticolorTuran` and number the vertices from zero. The [proof](informal-proof.md) follows the [main module](MulticolorTuran/Main.lean).

| Declaration | Result |
| --- | --- |
| `exk_F₀_gap` | $\operatorname{ex}_k(n,F) \ge k\operatorname{ex}(n,F)+n^3/108$ for $k\ge1$, $n\ge216k$. |
| `statementII_F₀` | Condition (ii) holds. The proof uses $c=1/54$ for $n\ge93$. |
| `not_statementI_F₀` | No threshold $k_0$ makes the proposed equality eventually true for each $k\ge k_0$. |
| `not_conjecture18For_three` | The equivalence fails in uniformity three. |
| `not_conjecture18` | The universal conjecture is false. |

Lean tests the universal claim on finite labelled systems with $r\ge2$ and at least two edges. The four-edge witness lies in this restricted domain, so it also refutes the printed claim. No conclusion for other uniformities is needed. Novelty is unknown.

## Provenance

| Files | Origin and use |
| --- | --- |
| `Challenge.lean`, `MulticolorTuran/Defs.lean` | Project definitions following Cheng, Gerbner and Zhang, [arXiv:2611.40048v1](https://arxiv.org/abs/2611.40048v1), pp. 1–4. |
| [Bollobas.lean](MulticolorTuran/Bollobas.lean) | Project proof by weights of the numerical bound for cancellative triples due to Béla Bollobás (1974). [PaperLib](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Combinatorics/ExtremalGraphTheory/CancellativeTuran.lean#L1312) proves the sharper integer bound. We consulted that formalization without copying or importing its code. |
| `MulticolorTuran/Main.lean`, `MulticolorTuran.lean`, `Solution.lean` and configuration | Developed for this project under the repository's [Apache-2.0 licence](../LICENSE). The proof uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) as a dependency under Apache-2.0. |

## Verify

The toolchain is Lean 4.36.0 with Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run the following from the [repository root](https://github.com/wispiANt/lean-proofs) with its CI tools installed.

```sh
(cd multicolor-turan && lake exe cache get)
scripts/check-challenge.sh multicolor-turan
(cd multicolor-turan && lake build)
python3 -I scripts/axiom-probe.py multicolor-turan
scripts/verify-comparator.sh multicolor-turan
```

The five deliberate placeholders are confined to the statement file. The proofs use only `propext`, `Classical.choice` and `Quot.sound`.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization. Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. The only Lean change was a comment in MulticolorTuran/Main.lean clarifying that the new point avoids the three given points. The toolchain, dependencies and build configuration stayed the same. The informal proof now distinguishes the kernel computation from the alternative hand argument and explains how Lean cubes a lower bound after checking the two small cases. No human review is claimed.
