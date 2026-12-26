# Maximum products for cross-intersecting families with positive drift

Choose one set from each of $r\ge2$ families of subsets of $[n]$. Different rows may choose the same set. Every choice must leave at least $t\ge1$ labels in the intersection. Row $i$ is measured by including each label independently with probability $p_i$, where $0<p_i<1$. How large can the product of the row measures be?

We treat every vector of probabilities with $\sum_i(1-p_i)\ge1+\varepsilon$, $\varepsilon>0$. A **block** consists of a common $m$-set $C$, $t\le m\le n$, and nonnegative integer caps $a_i$ with sum $m-t$. Row $i$ contains all sets missing at most $a_i$ labels of $C$. Put

$$
H=\left\lceil\frac{100r^5}{\min(\varepsilon,1)^2}\right\rceil .
$$

| Result | Conclusion |
| --- | --- |
| [CrossMany.formula](CrossMany/Finish.lean) | For all $1\le t\le n$ the maximum is the largest value among the blocks and a list of tuples on at most $H^{102}$ labels, with all other labels free. The maximizers are exactly the listed tuples of that value, including ties. |
| [CrossMany.theorem_one](CrossMany/Finish.lean) | If $t\ge H^{100}$, the maximum is $\max_{m,a}\prod_i p_i^m\sum_{j\le a_i}\binom mj\left(\frac{1-p_i}{p_i}\right)^j$ and the maximizers are exactly the maximizing blocks. For every $t$, each maximizer depends on at most $H\max(H^5,Ht)$ labels, and on at most $H^{102}$ if it is not a block. |
| [CrossMany.window](CrossMany/Prices.lean) | The lengths of the best blocks lie within $H^6$ of $t/(1-B)$, or equal $n$ below that window, where $B<1$ is an explicit function of the probabilities. For a fixed length the best caps are the greedy choices, with every resolution of ties. |
| [CrossMany.proposition14](CrossMany/Practical.lean) | A bound on the number of labels used by any maximizer, explicit in $t$, $r$ and $\sum_i(1-p_i)$, with a sharper test using conditional binomial means. |

This is an answer in the stated range, with two limits. For $t<H^{100}$ the first result reduces the problem to finitely many tuples, whose number of labels is bounded independently of $n$ and of the individual $p_i$. When $n\le H^{102}$, a table entry may use every label, so the support cutoff alone gives no reduction. The list is far too long to enumerate in practice. The constants are not optimized.

Blocks alone do not suffice for small $t$. With $r=2$, $t=1$, $n=3$ and $p=(2/5,59/100)$ let the first row contain the sets that contain label 1 or have at least two labels, and the second those that do both. The product is $0.243447216$. The best block is the common star on one label, with product $0.236$.

The fourth result sometimes gives a much smaller bound. For $r=3$, $t=2$ and $\sum_i(1-p_i)\ge2$ every maximizer depends on at most 12 labels.

See the [statements](Challenge.lean) and [proof outline](informal-proof.md).

## Questions and overlap

Peter Frankl and Norihide Tokushige, *Extremal Problems for Finite Sets* (AMS, 2018), §12.3 p. 75, Problem 12.11, ask for this maximum for arbitrary $p_1,\ldots,p_r\in(0,1)$. [Gupta, Mogge, Piga and Schülke, §4 (4.1), p. 11](https://arxiv.org/pdf/2010.11928v2#page=11) ask for the maximum product for given measures. Both answers here are partial. Probabilities with $\sum_i(1-p_i)\le1$ and measures other than these products are outside the theorems. The description of all maximizers is additional. We used a transcription of the book passage and the linked preprint for the two questions.

* Our [Unequal.unequal_product](https://github.com/wispiANt/lean-proofs/tree/aca0f3d62fcecd01d8f77e482754a68e93530b56/unequal-bias) shows that for $r\ge3$ and $\sum_i(1-p_i)\ge5/2$ every maximizer is a block, for every $t$. In that range it is stronger than the first two results here. For a common probability, [EF.biased_theorem](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross) does this through one half for $r\ge3$ and [EF.product_bound](https://github.com/wispiANt/lean-proofs/tree/c8c8678908e28698bc4533ba47be4830cf580685/biased-many) for $p>1/2$ with $r(1-p)\ge5/2$.
* [Chang, Liu and Liu, Theorem 1.9, p. 6](https://arxiv.org/pdf/2607.21589v2#page=6) give the sharp product bound for $t=1$ when every $p_i\le(r-1)/r$. Common stars win there. Their [earlier paper](https://arxiv.org/pdf/2606.15618v1) treats a common probability in Theorems 1.1 and 1.2. Google DeepMind formalized its [bound](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.15618/Papers/arxiv_2606_15618/ExtremalProduct.lean), its [stability theorem](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.15618/Papers/arxiv_2606_15618/ProductStability.lean) and a [log-balanced unequal bound](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.15618/Papers/arxiv_2606_15618/HypergraphProduct.lean). In the example above $59/100>1/2$, so there is no conflict.
* For two families, [Wu and Feng, Theorem 1.2, p. 4](https://arxiv.org/pdf/2608.29512v1#page=4) give the star bound when both probabilities are at most $1/(t+1)$, and [Wu and Feng, Theorem 1.3](https://arxiv.org/pdf/2607.26871v1) treat $t=1$ and probabilities at most one half, also [formalized](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2607.26871/Papers/arxiv_2607_26871/ProductBound.lean). [Lee, Siggers and Tokushige](https://arxiv.org/pdf/1807.02252v4) treat two families with a common probability at a fixed index and large $t$. We use no code from the Google DeepMind formalizations.
* [Tokushige, Theorem 4, p. 5](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=5) gives a star range for large $r$ and restricted probabilities and $t$. Our [EF.unequal_disproof](https://github.com/wispiANt/lean-proofs/tree/39b96a5c1d0ec974be157224f3eab21aac98c34a/tokushige-disproof) refutes the conjecture following that theorem. [Shimizu and Tokushige, Lemma 4 and Proposition 5](https://arxiv.org/pdf/2609.33187v1#page=6) use the root $\theta$ of $\theta=\prod_i(p_i+(1-p_i)\theta)$, as we do, and prove the upper bound $\theta^t$ when every $p_i<(r-1)/r$. On p. 1 they explain that the last equality in the proof of Tokushige’s Lemma 1 should be an inequality. These estimates do not determine the maximum.
* [Borg, Theorem 1.3](https://arxiv.org/pdf/1512.09108v1) treats two hereditary domains with compression and weight restrictions. For $t=1$, [Suda, Tanaka and Tokushige, Theorem 2](https://arxiv.org/pdf/1504.00135v3) allow two probability vectors with a common maximizing coordinate and the other probabilities at most one half. A related [PaperLib theorem](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/SetFamily/BorgCrossIntersecting.lean) treats two families with nonincreasing natural weights depending on set size.
* For three rows, the [cross-union formalization](https://github.com/the-omega-institute/trureturing/blob/468f6e82795dfa61962d4f1658d3ac292c64ba86/D5/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct.lean) gives the fair case $t=2$ after taking complements. Dividing the sharp count by $2^{3n}$ gives $1/64$, attained exactly by common two-stars. Our [product bound](https://github.com/wispiANt/lean-proofs/blob/b4d7ce0d4829ad5eaadf294c2d730474d6589295/tokushige-biased/Solution.lean) and [stability result](https://github.com/wispiANt/lean-proofs/blob/b4d7ce0d4829ad5eaadf294c2d730474d6589295/tokushige-strong/Strong.lean) treat restricted ranges of a common probability.
* Through the packages in the table below we use shifting and thin-set arguments that go back to [Frankl, Wang, Yang and Zhang, §§2–4](https://arxiv.org/pdf/2612.26851v1), whose Theorem 1.1 treats one family with counting measure for $r\ge5$.

Novelty is unknown. A full comparison with Liu, Wu, Li, Wu and Feng, *On r-cross t-intersecting subfamilies of hereditary families*, Discrete Mathematics (2026), 115478, was unavailable. We make no priority claim.

## Provenance and changes

The package and the linked Lean sources in this table use [Apache-2.0](LICENSE). File names omit the Lean extension.

| Files | Source and changes |
| --- | --- |
| Many and Unequal, except Many/Exchange and Many/Reversal | Unchanged from [unequal-bias](https://github.com/wispiANt/lean-proofs/tree/aca0f3d62fcecd01d8f77e482754a68e93530b56/unequal-bias). |
| Many/Exchange | The same source. The private lemma `same` is made available to other modules and an explanatory comment is added above it. |
| Many/Reversal | The same source. The recovery of a common block before a shift now also covers two rows when $t\ge2$. The former statement is kept as a corollary. |
| Earlier origins of these files | Through unequal-bias from [biased-many/Many](https://github.com/wispiANt/lean-proofs/tree/c8c8678908e28698bc4533ba47be4830cf580685/biased-many/Many), [erdos-frankl-cross/EF](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross/EF), [ThreeWise](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three/ThreeWise) and [EMC/Basic](https://github.com/wispiANt/lean-proofs/blob/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC/Basic.lean). The unequal-bias README lists the changes made there. |
| CrossMany | Written for these theorems. Root adapts the chord argument of Unequal/Estimates, Shadow strengthens the frequency comparison of Unequal/Rates, Band applies its window argument to a prefix, and Induction extends the shift recovery of Many/Reversal and Unequal/Cover to two rows. |
| Challenge, Solution and configuration | Challenge repeats the definitions of Many/Defs, Unequal/Target and CrossMany/Statements and states the four theorems. Solution imports the proofs. The project follows [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), with [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) as a separate dependency. |

The theorems here do not use the finite numerical checks in Unequal/Section or the modules Unequal/Numbers, Transfer and Excess and Many/Density and WeightedGeometric. These are kept so that the copied library stays intact.

## Contributions and review

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In this folder run

~~~sh
lake exe cache get
lake build
~~~

From the [repository root](https://github.com/wispiANt/lean-proofs) with the [CI dependencies](../.github/workflows/ci.yml), run

~~~sh
scripts/check-challenge.sh positive-drift-product
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py positive-drift-product
scripts/verify-comparator.sh positive-drift-product
~~~
