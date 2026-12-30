# Spanning k-strong tournaments in semicomplete digraphs

For every integer k ≥ 1, a (2k−1)-strong semicomplete digraph on at least 2k+1 vertices contains a spanning k-strong tournament. Connectivity here measures **vertex deletions**. Choose one available direction of every unordered pair of vertices. That single tournament must remain strongly connected after every deletion of fewer than k vertices.

This proves Conjecture 2.3.4 on p. 44 of [Bang-Jensen and Havet, *Tournaments and Semicomplete Digraphs*](https://doi.org/10.1007/978-3-319-71840-8_2), in *Classes of Directed Graphs* (2018). The chapter attributes the question to Jørgen Bang-Jensen and Tibor Jordán. Priority of the general result is unknown.

## The theorem in Lean

[Challenge.lean](Challenge.lean) states the problem independently. Its single placeholder marks the theorem to be proved. [Solution.lean](Solution.lean) imports the proof of [`Spanning.bangJensenJordan`](Spanning.lean). Both sides use the same definitions.

* The vertices are `Fin n`. A digraph is an arc relation. Semicompleteness forbids loops and allows either or both directions between distinct vertices.
* A tournament is semicomplete and asymmetric. The subgraph condition gives arc containment, and both graphs have the same vertex type.
* `Strong D t` requires more than t vertices. Every list of fewer than t distinct vertices may be deleted. Directed walks between all surviving ordered pairs must avoid the deleted vertices, including at both endpoints.

The [companion proof](informal-proof.md) explains the cases and the counting argument. The project proves existence. It makes no running-time claim.

## Verify

Use Lean 4.36.0 and the pinned Mathlib revision [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The proof imports only Lean's Init library and local modules. In this folder run

```sh
lake build
lake env lean Solution.lean
```

With the package at `spanning-tournament/` in the [repository root](https://github.com/wispiANt/lean-proofs), run the following from the root. The comparator requires Bubblewrap and Linux user namespaces.

```sh
python3 -I scripts/check-lean-sources.py
bash scripts/check-challenge.sh spanning-tournament
python3 -I scripts/axiom-probe.py spanning-tournament
bash scripts/verify-comparator.sh spanning-tournament
```

The comparator target is the unrestricted theorem. Its axiom set is `propext`, `Classical.choice` and `Quot.sound`. The challenge placeholder does not occur in the solution.

## Prior results and provenance

The chapter gives k = 1 in Proposition 2.2.8 and credits [Bang-Jensen and Jordán](https://doi.org/10.1016/j.disc.2009.04.019) with k = 2 in Theorem 2.3.3. For all k ≥ 1 and n ≥ 2k+1, [Christiansen, Theorem 9.7, p. 74](https://www.imada.sdu.dk/~jbj/PHD/TildePHD.pdf) reports [Guo’s earlier sufficient bound](https://doi.org/10.1016/S0166-218X(97)00037-1) of 3k−2 for semicomplete digraphs. We use Christiansen for the hypothesis because Theorem 2.3.2 in the chapter says “tournament”.

For k = 3, Christiansen proves several special cases in Theorems 10.4, 10.8 and 10.10. [Bang-Jensen and Wei, p. 3](https://arxiv.org/abs/2609.36551v1) credit [Wang, Qi and Yan](https://doi.org/10.1016/j.disc.2023.113664) with the result for orders at least nine. We could not verify the treatment of orders seven and eight in the original article. The Lean proof covers every order at least seven for k = 3.

Both bounds are sharp. A k-strong tournament needs at least k incoming and k outgoing neighbors per vertex. The complete bidirected digraph of order 2k therefore fails despite its connectivity. At connectivity 2k−2, the chapter describes obstructions by Bang-Jensen and Jordán for k ≥ 2 on p. 45. A transitive triangle suffices at k = 1. The [companion proof](informal-proof.md) explains these background examples. The Lean target is the positive result.

[Zhou, Bang-Jensen, Zhou and Yan, Theorem 1.3](https://arxiv.org/abs/2607.17116v2) treat **arc** deletions at the same thresholds. The degree-balancing approach of [Bang-Jensen and Wei, Lemma 4.1 and equation (4.1)](https://arxiv.org/abs/2609.36551v1) inspired our orientation argument. We first fix some available arcs and then count the remaining choices subject to balance. No external graph theorem is assumed in Lean.

### Related Lean work

A [formal Hamiltonian cycle theorem](https://github.com/the-omega-institute/trureturing/blob/2e5364ac04902f849b037b8fbfacb407b4783c81/D5/S3/Combinatorics/Graph/Walks/SemicompleteHamilton.lean#L255-L263) gives a short route to k = 1. Keep the cycle and complete all remaining pairs arbitrarily. Doing this separately after each deletion need not give consistent choices.

Other results include [the case k = 1 via a Hamiltonian cycle](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Digraph/Semicomplete.lean#L656-L658), [the induced-graph characterization of vertex connectivity](https://github.com/TauCetiProject/TauCeti/blob/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti/Combinatorics/Digraph/Connectivity.lean#L102-L106) and [an extension lemma for a k-strong core](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Digraph/TournamentConnectivity.lean#L291-L297). Here the base case removes redundant arcs, and the insertion step starts with a (k−1)-strong core. The project uses its own definitions and proofs.

[Anders Houlberg’s orientation theorem](https://github.com/joangorting/ainders-kstrong-orientation-threshold-cert/blob/fa310273fec957aa9c8a616547676eaadf4f7412/lean/KStrongThresholdCert/MainTheorem.lean#L18-L25) treats digraphs with k ≥ 1, n ≥ 10⁹, n ≥ 3k+1 and minimum semidegree at least ⌊(n+k−1)/2⌋. On semicomplete inputs its orientation is a tournament. Our connectivity hypothesis allows smaller semidegrees. These comparisons use the published Lean sources.

### Code provenance

| Files | Source and changes |
|---|---|
| `Challenge.lean`, `Solution.lean`, `Spanning.lean`, `Spanning/` | Project formalization. No third-party Lean proof files are vendored. |
| [NineModel.lean](Spanning/NineModel.lean) | A Python search paired first and last neighbors in a fixed nine-vertex tournament and tried up to two further intermediate vertices in each connecting path. Lean verifies the paths, their disjointness and the deletion guarantee. |
| [ShortLedger.lean](Spanning/ShortLedger.lean) | A finite calculation suggested bounds on sums of vertex prescriptions. Lean checks the inequalities and proves that all recursive calls meet them. No external table is read during the proof. |
| Lake files, toolchain and comparator configuration | [Perfect matching diameter layout](https://github.com/wispiANt/lean-proofs/tree/e0d42551478ce6934e3fe74e601321f99c6dbdc9/perfect-matching-diameter), Apache-2.0. Project and library renamed to `Spanning`, target inventory replaced. Same toolchain and dependency revisions. |

The package uses the [repository license](https://github.com/wispiANt/lean-proofs/blob/e0d42551478ce6934e3fe74e601321f99c6dbdc9/LICENSE), Apache-2.0.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

The proof uses Lean tactics, natural-number inequalities and kernel-checked finite calculations.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
