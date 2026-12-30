# Total restrained domination in connected cubic graphs

Every finite simple connected cubic graph has a total restrained dominating set of size at most half its order. This proves Conjecture 18.16 of Michael A. Henning and Anders Yeo, [*Total Domination in Graphs* (2013), §18.15, p. 155](https://doi.org/10.1007/978-1-4614-6525-6_18). Priority is unknown.

The theorem [`henningYeo_18_16`](Solution.lean#L592-L598) supplies one set S. Every vertex, including each member of S, must have a neighbor in S. Every vertex outside S must also have a neighbor outside S. The whole vertex set satisfies both conditions since the degree is three. The finite minimum therefore exists, and bounding it is equivalent to finding such a witness. Lean writes the bound as 2|S| ≤ |V|. Decidable adjacency is available classically.

The [proof](informal-proof.md) uses a permutation sending every vertex to a neighbor. A partial coloring allows two adjacent vertices to miss the second color. An incidence count shows when both can be removed together. The complete graph on four vertices attains the bound. This sharpness check is not part of the packaged Lean theorem.

## Sharpness

In the complete graph on four vertices, choose any two vertices. Each sees the other, and the two remaining vertices see each other and both chosen vertices. A singleton cannot dominate its own member. Thus the minimum is two.

## Prior results

[Jiang, Kang and Shan](https://doi.org/10.1007/s00373-009-0854-8) report in their 2009 abstract that on claw-free cubic graphs the total restrained domination number equals the ordinary total domination number. The latter is at most n/2 by Henning and Yeo, [*Total Domination in Graphs*](https://doi.org/10.1007/978-1-4614-6525-6), Theorem 5.7, p. 42. Together these results give the upper bound on that subclass. Equality of the two parameters does not imply that either equals n/2.

[Southey and Henning](https://doi.org/10.1007/s00373-011-1059-5) give the bound (n + 4)/2 for connected cubic graphs and two infinite families attaining n/2 (2012 abstract, *Graphs and Combinatorics* 28, 547–554). See also the book, Theorem 17.5 and Observation 17.6, p. 142. Conjecture 18.16 asks to remove the extra two vertices.

For connected cubic graphs containing a 4-cycle, [Akbari and coauthors](https://arxiv.org/abs/2308.15114v1) report in their abstract that there are two disjoint total dominating sets. Take the smaller one. It contains at most half the vertices, and every outside vertex has a neighbor in the other set.

A construction of [Azarija, Henning and Klavžar](https://arxiv.org/abs/1606.08143v1) also gives the bound for cycle prisms. Their proof of the corollary on equality of three domination parameters assumes a bipartite base, but the following application of the construction works for odd cycles too. In a cycle of length m ≥ 3, select vertices numbered 0, 3, 6, … below m. Each gap has at most two unselected vertices. Take both copies of the selected vertices in the prism. Each selected vertex sees its selected mate. Each unselected vertex sees a selected neighbor in its layer and its unselected mate. This gives 2⌈m/3⌉ ≤ m vertices out of 2m.

## Verify

Use Lean `v4.37.0` and Mathlib [`v4.37.0`](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), pinned by [the manifest](lake-manifest.json). In this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483), with PyYAML installed and Bubblewrap available, run

```sh
scripts/check-challenge.sh cubic-trd
python3 -I scripts/axiom-probe.py cubic-trd
scripts/verify-comparator.sh cubic-trd
```

[Challenge.lean](Challenge.lean) contains the independent statement and its single intentional `sorry`. [Solution.lean](Solution.lean) proves it without importing Challenge. The theorem uses only `propext`, `Classical.choice` and `Quot.sound`. Comparator checks the statement and replays the proof with Lean, NanoDa and con-ron.

## Provenance

| Files | Origin and changes |
|---|---|
| Challenge.lean, Solution.lean, informal-proof.md | The project's own elementary proof and exposition. The theorem statement was extracted for independent comparison. The diagnostic axiom print was moved out of the solution. |
| lean-toolchain, lakefile.toml, lake-manifest.json | Project Lake configuration and generated dependency lock. The library was renamed Solution and Challenge added separately. Mathlib supplies Hall's theorem, graph theory and finite dynamics. |
| comparator.json, LICENSE | [Repository conventions and Apache-2.0 license](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483). The target list contains only the conjecture. |

No external Lean source was copied or vendored.

## Related Lean work

The following comparisons concern the cited source declarations. We have not verified these external projects as part of this package.

* [The audit definition](https://github.com/lizaixi01/paper-audit-desk/blob/ce4ee486da7ebd3abae8dca843e8c3ed4dfa5499/lean/Audit/A3461s3.lean#L10-L14) matches both neighborhood conditions after viewing a finite set as a set. Equivalently, combine PaperLib's [total domination](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/TotalDomination/Basic.lean#L195-L205) and [restrained domination](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/Domination/Coalition.lean#L879-L882) predicates on the same set.
* The [prism lift](https://github.com/lizaixi01/paper-audit-desk/blob/ce4ee486da7ebd3abae8dca843e8c3ed4dfa5499/lean/Audit/A3461.lean#L279-L285) and its [replacement](https://github.com/lizaixi01/paper-audit-desk/blob/ce4ee486da7ebd3abae8dca843e8c3ed4dfa5499/lean/Audit/A4337.lean#L279-L285) prove the witness property. The size estimate above comes from choosing the dominating set on a cycle.
* A [complete bipartite graph result](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2512.11440/Papers/arxiv_2512_11440/DominationBounds.lean#L657-L672) concerns ordinary restrained domination. For K₃,₃ the proof chooses one vertex on each side. These vertices also dominate each other, so the pair works here.
* Apply [West.conjecture12](https://github.com/wispiANt/lean-proofs/blob/1b7bcf1223c379a85bb89a66b47feba7b0bd1ea6/west-transversal-bound/Solution.lean) to the n open neighborhoods indexed by vertex. Each has size three and each vertex occurs three times, even when neighborhoods repeat. This gives ordinary total domination within n/3 + n/6 = n/2. Two proofs of Conjecture 298 in *Written on the Wall II* ([one](https://github.com/boeingchoco/wowii-298/blob/cfee575cb25f46c1ba19e422920c6fdd214fd092/WOWII298/Solution.lean#L4755-L4759), [another](https://github.com/S0ME2/wow298/blob/61203e162b0dfcbb42f45406691e5d61ad8018af/formalization/Solution.lean#L36-L47)) give the same ordinary bound for connected cubic graphs with a 4-cycle, since their annihilation number is n/2. The second also covers cycles of length divisible by four. These bounds leave the outside-neighbor condition to prove.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
