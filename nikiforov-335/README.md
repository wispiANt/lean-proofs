# Eventual Ky Fan maxima and equality for trees

[V. Nikiforov, Problem 3.35, p. 33](https://arxiv.org/pdf/1510.02850v2#page=33) asks how large the adjacency Ky Fan norm can be on a tree of sufficiently large order. For each integer k ≥ 2 there exists N ≥ k such that the following results hold for every n ≥ N.

* **Trees335.maximum** gives the exact value and a tree attaining it. The norm sums the k largest singular values with multiplicity.
* **Trees335.classification** extends the question to all equality cases up to graph isomorphism. For even k keep every winning marked hub tree. For odd k there is one class at each order.

The [formulas and proof](informal-proof.md) give the finite rule for selecting the hubs and the integer rounding rule. There is no uniform or explicit cutoff here. In particular, do not use the eventual rule as a test for small orders. The [statement](Challenge.lean) contains the definitions and two deliberate placeholders. The [proof](Solution.lean) imports proof modules that do not import the statement file. See the [metadata](formalization.yaml) for declaration names and source details.

## Mathematical context

For k = 2 the star attains the classical bound 2√(n−1). Bipartite symmetry pairs the eigenvalues, and the positive eigenvalues have squared sum n−1. [Kumar, Mohar, Pragada and Zhan](https://arxiv.org/pdf/2601.10036v2#page=3) give the balanced subdivided double star for k = 4 (Theorem 1.5) and reduce k = 3 to at most four candidates for large n (Theorem 1.6). Their weighted eigenvalue sum at weights 1/2 and 2/3 gives the respective norms after multiplication by 4 and 3. Lluis Eriksson's [tree analysis](https://github.com/lluiseriksson/nikiforov-kyfan-extremal-graphs/blob/8775329ce3210b341d5f7c892faf072e2739dbd0/paper/main.pdf) and [connected graphs and trees paper](https://github.com/lluiseriksson/nikiforov-kyfan-connected-trees/blob/7377e144866a5ed1f762cb22b2e1803b8eaefdbc/paper/main.pdf) give the matching reduction, asymptotics and subdivided constructions. The proof here carries the comparison to exact selection in every residue class, including k ≥ 5.

## Code provenance

| Files | Source and license | Use |
| --- | --- | --- |
| Forest335.lean | Brian Sanders, [GraphExtremal/Konig.lean](https://github.com/Egly443/lean-graph-extremal/blob/cdd96c43e8cb0a95eba37eeaf8bf3ecf0e93baf9/GraphExtremal/Konig.lean), via [LeanPool/GraphExtremal/Konig.lean](https://github.com/LeanPool/lean-pool/blob/ecd5fd8b78b43b346b83fe5a618d59b64e39a8d3/LeanPool/GraphExtremal/Konig.lean), Apache-2.0 | Keeps the neighborhood and Hall deficiency lemmas, adapts the matching to indexed edges and adds forest and hub arguments. See [license](LICENSE-Apache-2.0.txt) and [notice](NOTICE-LeanPool.txt). |
| Low335.lean, Round335.lean, Odd335.lean | [Tau Ceti, Analysis/Matrix/Eigenvalues](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/Analysis/Matrix/Eigenvalues), Apache-2.0 | Unmodified imports of Basic and Continuous for eigenvalue perturbation and continuity. |
| Spectrum335.lean | [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819), Apache-2.0 | The bipartite sign symmetry argument informed the proof. No copied code. Its lockfile identifies the compatible Tau Ceti revision. |
| All Lean files | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0 | Unchanged dependency for matrix spectra, calculus, graph theory and polynomial identities. Remaining source is project code. |

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 as pinned. From this directory run `lake exe cache get` and `lake build`. From the [repository root](https://github.com/wispiANt/lean-proofs) with Python 3, PyYAML, Ruby and bubblewrap installed, run the checks below. The comparator uses Lean and the bundled independent kernels.

```sh
FOLDER=nikiforov-335
ruby scripts/validate-formalization.rb "$FOLDER/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$FOLDER" && lake exe cache get) && scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

## Development and review

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

No human review is claimed.
