# Strict transversal bounds for linear five-uniform hypergraphs

Let a finite hypergraph have $n$ vertices and $m$ distinct edges of size five. Assume that two distinct edges share at most one vertex. A transversal meets every edge, and $τ$ is its minimum possible size. Isolated vertices count toward $n$.

| Declaration in [Solution.lean](Solution.lean) | Hypothesis | Conclusion |
|---|---|---|
| HenningYeo.linear_bound | $m ≥ 1$ | $3520τ < 580n + 735m$ |
| HenningYeo.linear_strict | $m ≥ 1$ | $44τ < 9n + 7m$ |
| HenningYeo.linear_weak | $m ≥ 0$ | $44τ ≤ 9n + 7m$ |

Michael A. Henning and Anders Yeo posed the weak inequality for all five-uniform hypergraphs in [*Total Domination in Graphs*, Conjecture 18.6](https://doi.org/10.1007/978-1-4614-6525-6_18). This proof covers the linear case. It makes no claim for nonlinear hypergraphs. Whether these results appeared earlier is unknown.

The [book's definitions](https://doi.org/10.1007/978-1-4614-6525-6_1) allow a multiset of edges and require at least one vertex. Here the edges form a set. Two indexed copies of a five-edge would have intersection size five. The weak result also permits the vertex set to be empty. See [Shan, §2](https://arxiv.org/abs/2612.20621v1) for the simple convention and a restatement.

## Related work

[Shan v1](https://arxiv.org/abs/2612.20621v1) traces the question to Henning’s 2009 survey, Conjecture 9 (p. 2 of Shan). Theorem 4.1 and Corollary 4.5 prove the weak inequality for intersecting families of minimum edge size five and their disjoint unions. Intersecting edges may share several vertices. Linear families may have disjoint edges. In [v2](https://arxiv.org/abs/2612.20621v2), Proposition 8.4 narrows the possible violations with matching number two and maximum degree at most four. The [abstract by 21ybv](https://api.datacite.org/dois/10.5281/zenodo.25714127) reports the weak inequality for matching number at most two. We could verify only the abstract, leaving the proof and enumeration unchecked.

Shan v1, §2.2, credits Dorfling and Henning with $44τ ≤ 10n + 7m$. [Uyar](https://api.datacite.org/dois/10.5281/zenodo.24852167), Theorem 1.1, gives other coefficient pairs for minimum edge size five. Neither comparison yields the conjectured bound throughout the linear class.

[Logan Eberwein’s Lean statements](https://github.com/loganeberwein/open-problems/blob/b8ef5b2dc5a9854bfe006c18a9304fd75704f815/hypergraph-transversals/lean/Hypergraph5/Target19.lean) give the weak bound when each edge contains at most one vertex of degree at least four, or when each such vertex shares edges with at most three others of that kind. A central five-edge with three new edges attached to each vertex, all other vertices fresh, is linear and meets neither condition. Our earlier [West formalization](https://github.com/wispiANt/lean-proofs/blob/1b7bcf1223c379a85bb89a66b47feba7b0bd1ea6/west-transversal-bound/Solution.lean) at uniformity five and maximum degree three gives $τ ≤ n/5 + m/6$. The conjectured budget exceeds or equals this by $(3n-5m)/660$. These comparisons concern the stated results. This package imports neither proof.

## Proof guide

The project’s auxiliary bound `linear_bound` gives the other two results as corollaries. At maximum degree four or less, $5m ≤ 4n$ gives the coefficient comparison directly. Higher degrees allow deletion of a vertex and its incident edges. The empty family has $τ=0$.

The [informal proof](informal-proof.md) explains the degree reductions, the criticality argument and the counting over all minimum transversals. The proof supplies its own five-uniform instance of [Stehlík's criticality results](https://doi.org/10.46298/dmtcs.3397). It uses no four-uniform estimate. The finite inequalities in [HY/Checked.lean](HY/Checked.lean) use integer weights. Lean checks both their arithmetic and their application to the actual hypergraph.

[Challenge.lean](Challenge.lean) is the independent statement file. Its three placeholders belong only to the comparison task. The proofs import [HY/Final.lean](HY/Final.lean) and use the matching definitions in [HY/Basic.lean](HY/Basic.lean). The recorded axiom set for each theorem is propext, Classical.choice and Quot.sound.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.

## Provenance

The [repository root](https://github.com/wispiANt/lean-proofs) supplies the Apache-2.0 license. See [formalization.yaml](formalization.yaml) for source roles and theorem alignment.

| Files | Origin and changes |
|---|---|
| Challenge.lean, Solution.lean, HY.lean and HY modules | Developed by this project. The finite-set encoding includes an explicit ambient vertex set. No third-party Lean proof files are bundled. |
| HY/Prices.lean | The project generated the integer functions from a linear program. The included definitions are sufficient to check the proof without an optimizer or a Python runtime. |
| Lake configuration, toolchain, manifest and comparator.json | Adapted from an existing project configuration and compared with [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/7cb22d4e19f3dd7fcb8d4b85130465ec32a0ea66/perfect-matching-diameter), Apache-2.0. Project, library and theorem names are specific to this package. |
| Imported libraries | [Lean](https://github.com/leanprover/lean4/tree/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. The matching step imports Mathlib's finite Hall theorem. |

## Verify

Use Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From this directory run

~~~sh
lake exe cache get
lake build
~~~

From the repository root on Linux with Bubblewrap, Ruby and Python with PyYAML run

~~~sh
scripts/check-challenge.sh linear-five-transversals
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb linear-five-transversals/formalization.yaml
python3 -I scripts/axiom-probe.py linear-five-transversals
scripts/verify-comparator.sh linear-five-transversals
~~~
