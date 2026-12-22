# A rank-three counterexample to the matching deletion conjecture

[Alexander Clow, Penny Haxell and Bojan Mohar](https://arxiv.org/pdf/2505.05339v2#page=13) ask in Conjecture 4.3 whether every $r$-partite $r$-uniform hypergraph admits a choice of $1\le k\le r-1$ and $k(r-1)$ vertices whose deletion lowers its matching number by at least $k$. They already refute the original Lovász conjecture requiring $k=1$. Their weakening allows $k$ to depend on the hypergraph.

**Both choices fail on the same tripartite hypergraph.** It has 33 vertices and matching number 8. Deleting a vertex removes all incident edges.

| Required drop | Vertices allowed at rank three | Minimum needed in the example |
| --- | ---: | ---: |
| At least one | 2 | 3 |
| At least two | 4 | 5 |

[Solution.lean](Solution.lean) proves the two statements in [Challenge.lean](Challenge.lean).

* `Hypergraph.not_weakLovaszMatchingConjectureFor_three` refutes the conjecture at rank three even for finite hypergraphs with at least one edge. An edgeless example would fail trivially.
* `Hypergraph.exists_deletion_costs_three_five` realizes the table on all of `Fin 33`. Both minima are attained.

The [proof](informal-proof.md) constructs surviving matchings by pairing equal labels across parts. It treats rank three only. Priority is unknown.

## Related results

[Abiad, Garbe, Povill and Spiegel](https://arxiv.org/pdf/2506.21286v2) give a family of counterexamples to the one-step conjecture. Open Problems Lab [formalized the obstruction for $k=1$](https://github.com/kyleglsn22-spec/open-problems-lab/blob/a378d849dad3fffa4328d3b8d6bf3bf4f4cb23e8/Lab/LovaszRyser/Main.lean#L365) using the stars of the generalized Petersen graph $GP(11,2)$. That example also has 33 vertices and matching number 8, but four deletions suffice for a drop of two. In the usual notation with outer edges $a_i a_{i+1}$, inner edges $b_i b_{i+2}$ and spokes $a_i b_i$ modulo 11, delete the graph edges $a_6a_7$, $a_8b_8$, $a_9a_{10}$ and $b_{10}b_1$. The surviving star centers split into two pentagons and two adjacent pairs. A matching can use at most two centers per pentagon and one per pair.

There is also a different obstruction at large ranks. An intersecting hypergraph with matching number one and minimum cover size $r$ defeats every allowed choice. A drop of one requires a cover, and a larger drop is impossible. [OpenAI’s Lean development](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) gives such examples at large ranks. [Pullagurla’s abstract](https://doi.org/10.5281/zenodo.25184607) credits earlier OpenAI constructions and reports further linear examples. These high-rank results leave the rank-three question separate.

## Provenance

Google DeepMind's PaperLib at commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` supplies the following definitions in both `Challenge.lean` and `MatchingDeletion/Defs.lean`. The declarations are verbatim, with new surrounding text and direct Mathlib imports. The [upstream license](LICENSE-PaperLib) is Apache-2.0.

| PaperLib source | Declarations in namespace `Hypergraph` |
| --- | --- |
| [Defs.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/Defs.lean) | `induce` |
| [Transversal.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/Transversal.lean) | `IsMatching`, `matchingNum` |
| [PartiteMatching.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/PartiteMatching.lean) | `deleteVertices`, `IsPartite`, `WeakLovaszMatchingConjectureFor` |

The definition `deletionSizes`, example and proofs are part of this project. The [repository root](https://github.com/wispiANt/lean-proofs) supplies the Apache-2.0 license.

## Verify

Lean `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From the repository root with the CI prerequisites installed, run

```sh
(cd matching-deletion && lake exe cache get)
scripts/check-challenge.sh matching-deletion
(cd matching-deletion && lake build)
python3 -I scripts/axiom-probe.py matching-deletion
scripts/verify-comparator.sh matching-deletion
```

Only the two Challenge statements contain `sorry`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization. Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.
