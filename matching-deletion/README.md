# Matching deletion in every rank at least three

[Alexander Clow, Penny Haxell and Bojan Mohar](https://arxiv.org/pdf/2505.05339v2#page=13) ask in Conjecture 4.3 whether every $r$-partite $r$-uniform hypergraph admits a choice of $1\le k\le r-1$ and $k(r-1)$ vertices whose deletion lowers its matching number by at least $k$. They already refute the original Lovász conjecture requiring $k=1$. Their weakening allows $k$ to depend on the hypergraph.

**For every $r\ge3$ there is a single finite hypergraph with at least one edge that defeats all $r-1$ choices.** Deleting a vertex removes all incident edges. Write $D(k)$ for the minimum number of vertices whose deletion reduces the matching number $\nu$ by at least $k$, and $\tau$ for the minimum size of a vertex cover.

For a fixed rank $r\ge3$, take integers $C\ge1$ and $n\ge r(C-1)+C+\lceil C/(r-1)\rceil$. On $rn$ vertices the [construction](informal-proof.md) gives an $r$-partite $r$-uniform hypergraph with

$$
\nu=n-C,\qquad \tau=n,\qquad D(k)=\min(rk,C+k)\quad(1\le k\le\nu).
$$

Setting $C=(r-2)(r-1)+1$ and taking $n$ large enough that $\nu\ge r-1$ makes both costs exceed $k(r-1)$ for every allowed $k$. For example, $r=3$, $C=3$ and $n=11$ give 33 vertices and matching number 8.

| Required drop | Vertices allowed at rank three | Minimum needed in the example |
| --- | ---: | ---: |
| At least one | 2 | 3 |
| At least two | 4 | 5 |

[Solution.lean](Solution.lean) imports the [general theorems](MatchingDeletion/General.lean) and proves the two rank-three corollaries. [Challenge.lean](Challenge.lean) states all four targets. The two general theorems both assume `3 ≤ r`.

* `Hypergraph.not_weakLovaszMatchingConjectureFor_of_three_le` refutes Conjecture 4.3 for each rank at least three.
* `Hypergraph.exists_deletion_profile` gives the simultaneous formula above, with all minima attained.
* `Hypergraph.not_weakLovaszMatchingConjectureFor_three` refutes the conjecture at rank three even for finite hypergraphs with at least one edge. An edgeless example would fail trivially.
* `Hypergraph.exists_deletion_costs_three_five` realizes the table on all of `Fin 33`. Both minima are attained.

The proof constructs surviving matchings by pairing equal labels across parts. Priority is unknown.

## Related results

[Abiad, Garbe, Povill and Spiegel](https://arxiv.org/pdf/2506.21286v2) give a family of counterexamples to the one-step conjecture (v2, Theorems 2 and 3). They discuss the weakening in §5. Open Problems Lab [formalized the obstruction for $k=1$](https://github.com/kyleglsn22-spec/open-problems-lab/blob/a378d849dad3fffa4328d3b8d6bf3bf4f4cb23e8/Lab/LovaszRyser/Main.lean#L365) using the stars of the generalized Petersen graph $GP(11,2)$. That example also has 33 vertices and matching number 8, but four deletions suffice for a drop of two. In the usual notation with outer edges $a_i a_{i+1}$, inner edges $b_i b_{i+2}$ and spokes $a_i b_i$ modulo 11, delete the graph edges $a_6a_7$, $a_8b_8$, $a_9a_{10}$ and $b_{10}b_1$. The surviving star centers split into two pentagons and two adjacent pairs. A matching can use at most two centers per pentagon and one per pair.

[Peiwei Wu and Qian Peng](https://doi.org/10.5281/zenodo.24991258) give four-partite examples with $D(1)=4$ for every matching number at least 120. Their cycle argument gives a drop of two or three within budget for the seven examples they analyze (§7, Theorem 15 and §7.1, pp. 16–17). In §8, p. 21, they leave open whether some $1\le k\le3$ always works with **at most** $3k$ deletions when $\nu>0$. Taking $r=4$, $C=7$ and $n=35$ above gives $\nu=28$ and costs $4,8,10$, exceeding all three budgets $3,6,9$.

The unrestricted conjecture already fails in infinitely many ranks. An intersecting hypergraph with matching number one and minimum cover size $r$ defeats every allowed choice. A drop of one requires a cover, and a larger drop is impossible. [OpenAI’s Lean development](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2) gives such examples in infinitely many ranks. [Pullagurla’s abstract](https://doi.org/10.5281/zenodo.25184607) credits earlier OpenAI constructions and reports further linear examples. The construction here works independently of these examples and allows arbitrarily large matching number at fixed $r$ and $C$.

[Graph-Theory-LLM-Proofs, §§2–3](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks/2505.05339__02/output.md) gives the bound $D(k)\le rk$ and a multiple-cover bound whose case $p=1$ gives $D(k)\le\tau-\nu+k$. Our examples attain the smaller of the two bounds simultaneously for all $k$ in range.

## Provenance

Google DeepMind's PaperLib at commit `6fbdced1be1cb1154052f19f5ca64052e32dc819` supplies the following definitions in both `Challenge.lean` and `MatchingDeletion/Defs.lean`. The declarations are verbatim, with new surrounding text and direct Mathlib imports. The [upstream license](LICENSE-PaperLib) is Apache-2.0.

| PaperLib source | Declarations in namespace `Hypergraph` |
| --- | --- |
| [Defs.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/Defs.lean) | `induce` |
| [Transversal.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/Transversal.lean) | `IsMatching`, `matchingNum` |
| [PartiteMatching.lean](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/PartiteMatching.lean) | `deleteVertices`, `IsPartite`, `WeakLovaszMatchingConjectureFor` |

The [earlier rank-three package](https://github.com/wispiANt/lean-proofs/tree/52c464d724b3a280b8df9ef1b246b602466b0471/matching-deletion) supplies `deletionSizes` and the two rank-three statements. [Graph.lean](MatchingDeletion/General/Graph.lean) generalizes the row conversions from its `MatchingDeletion/Example.lean` to products of arbitrary finite sizes. The two original targets now follow from the general construction. The [repository root](https://github.com/wispiANt/lean-proofs) supplies the Apache-2.0 license.

## Verify

Lean `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. From the [repository root](https://github.com/wispiANt/lean-proofs) with the CI prerequisites installed, run

```sh
(cd matching-deletion && lake exe cache get)
scripts/check-challenge.sh matching-deletion
(cd matching-deletion && lake build)
python3 -I scripts/axiom-probe.py matching-deletion
scripts/verify-comparator.sh matching-deletion
```

Only the four Challenge statements contain `sorry`. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
