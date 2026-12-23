# Exact products for cross-intersecting families with unequal biases

Choose one set from each of $r$ families of subsets of $[n]$. Every choice must leave at least $t$ labels in the intersection. Each row has its own probability $p_i$ of including a label, independently across labels. How large can the product of the family measures be?

**[Unequal.unequal_product](Solution.lean)** answers this for $r\ge3$, $1\le t\le n$, $0<p_i<1$ and $\sum_i(1-p_i)\ge5/2$. Choose a block size $t\le m\le n$ and nonnegative integer caps $a_i$ with sum $m-t$. The answer is

$$
\max_{m,a}\prod_{i=1}^r \left(p_i^m\sum_{j=0}^{a_i}\binom mj\left(\frac{1-p_i}{p_i}\right)^j\right).
$$

For every maximizing choice take **one common block** of $m$ labels. Family $i$ consists of all sets missing at most $a_i$ of them. These are exactly the maximizers, including ties. The optimization allows arbitrary cap allocations. Sets chosen from different rows may coincide.

For example, three rows with biases $1/4,1/8,1/8$ lie exactly at the cutoff. At $n=2,t=1$, a common one-label star gives $1/256$. With both labels in the block, giving the single allowed omission to the first row yields $7/65536$, and giving it to either other row yields $15/65536$. This exhausts the choices, so the one-label stars win.

See the [statement](Challenge.lean) and [proof outline](informal-proof.md).

## Questions and overlap

[Gupta, Mogge, Piga and Schülke, §4 (4.1), p. 11](https://arxiv.org/pdf/2010.11928v2#page=11) ask for the maximum product for given measures. They also derive the star value for sufficiently many rows with a common measure under the hypotheses discussed after (4.1). Peter Frankl and Norihide Tokushige, *Extremal Problems for Finite Sets* (AMS, 2018), §12.3 p. 75, Problem 12.11, ask for arbitrary row biases. Both answers here are partial. The two-row problem, smaller total omission probabilities and general measures are outside the theorem.

* For common bias, [EF.biased_theorem](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross) covers probabilities through one half. [EF.product_bound](https://github.com/wispiANt/lean-proofs/tree/c8c8678908e28698bc4533ba47be4830cf580685/biased-many) covers the common-bias part above one half in our range. Our proof draws on that package’s method and on our own unpublished argument for unequal biases at most one half. The latter treats the same optimization and equality question in that range.
* [Chang, Liu and Liu, Theorem 1.9, p. 6](https://arxiv.org/pdf/2607.21589v2#page=6) already give the product and equality for $t=1$ when every $p_i\le(r-1)/r$. In the overlap, precisely the common one-label stars win. Google DeepMind also formalized the [common-bias bound](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.15618/Papers/arxiv_2606_15618/ExtremalProduct.lean) and [stability](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.15618/Papers/arxiv_2606_15618/ProductStability.lean) for $t=1$. The earlier [Chang, Liu and Liu paper](https://arxiv.org/pdf/2606.15618v1) gives the common-bias results in Theorems 1.1 and 1.2 and a [log-balanced unequal-bias bound](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.15618/Papers/arxiv_2606_15618/HypergraphProduct.lean) in Corollary 5.3.
* [Wu and Feng, Theorem 1.2, p. 4](https://arxiv.org/pdf/2608.29512v1#page=4) give the two-family bound for biases at most $1/(t+1)$. When every row satisfies this restriction, extend any pair of choices to a transversal if all families are nonempty. Multiplying over pairs counts each measure $r-1$ times, giving the product bound $\prod_i p_i^t$, attained by a common $t$-star. An empty family gives zero. If every bias is strictly below $1/(t+1)$, equality forces equality for each pair. Their equality case then makes all rows the same $t$-star.
* For $t=1$ and all biases at most one half, [Wu and Feng, Theorem 1.3](https://arxiv.org/pdf/2607.26871v1) give another [two-family bound](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2607.26871/Papers/arxiv_2607_26871/ProductBound.lean). If one bias is strictly below one half, pairing its row with every other row forces a common star at equality. Chang, Liu and Liu cover the all-half case. We use no code from these Google DeepMind formalizations.
* [Tokushige, Theorem 4, p. 5](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=5) treats the star range at large multiplicity with restricted biases and $t$. Our earlier [EF.unequal_disproof](https://github.com/wispiANt/lean-proofs/tree/39b96a5c1d0ec974be157224f3eab21aac98c34a/tokushige-disproof) refutes the unequal-bias conjecture following that theorem. Theorem 4 itself is unaffected. [Shimizu and Tokushige](https://arxiv.org/pdf/2609.33187v1) discuss the walk argument after Theorem 2 and give a corrected bound in Proposition 5. Our method also draws through the common-bias proof on shifting, reflection and missing-set arguments of [Frankl, Wang, Yang and Zhang, §§2–4](https://arxiv.org/pdf/2612.26851v1), whose Theorem 1.1 treats one family with counting measure for $r\ge5$.

Novelty is unknown. A full comparison with Liu, Wu, Li, Wu and Feng, *On r-cross t-intersecting subfamilies of hereditary families*, Discrete Mathematics (2026), 115478, was unavailable. We make no priority claim.

## Provenance and changes

The package and the linked Lean sources in this table use [Apache-2.0](LICENSE). File names omit the Lean extension.

| Files | Source and changes |
| --- | --- |
| Many/Defs, Exchange, Prefix, Reversal, Sections, Shift, Union, WeightedBall, WeightedGeometric | Unchanged from [biased-many/Many](https://github.com/wispiANt/lean-proofs/tree/c8c8678908e28698bc4533ba47be4830cf580685/biased-many/Many). The inherited label B §Weighted transfer refers here to geometric summation in §5 of the proof outline. |
| Many/Bias, Deficit, Layers, Moments, Ratios, Weight, WeightedCover, WeightedShadow, WeightedSlots, Density | From the same Many library. Trim common-weight results and imports, include cancel_free from Measure, expose means and extract Density from Sampling and ThreeDraw. |
| Unequal/Cover, Budget, Induction, Rates, Excess | Adapt Many/WeightedCover, WeightedSections, WeightedFrequency, Exhaust, Reduction, Layers, WeightedShadow, Prefix, Reflection and Deficit for row-specific weights, rates, caps and reflection lengths. |
| Challenge, Many/Defs and the EF modules in Many | Via Many from [erdos-frankl-cross/EF](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross/EF). Statement primitives, complementation, shifts, sections, reversal, ball weights and geometric estimates. Challenge repeats only the required definitions and adds the unequal-bias statement. |
| Many/Exchange, Layers, Moments, Ratios, WeightedBall, WeightedSlots and Unequal/Rates | Via Many and EF from [ThreeWise](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three/ThreeWise). Extract shifts, layer counts and ratios, adapt rank and slot estimates. Many/Layers retains the powerset layer convention from [EMC/Basic](https://github.com/wispiANt/lean-proofs/blob/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC/Basic.lean). |
| Remaining Unequal modules, Solution and configuration | Written for this theorem. Four permutation draws use local finite sums. Transfer applies Many/WeightedGeometric. Standalone project following [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), with one target and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) as a separate dependency. |

## Contributions and review

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

These reviews were separate from the development checks. Both reviewers requested documentation corrections. No human review is claimed.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. In this folder run

~~~sh
lake exe cache get
lake build
~~~

From the [repository root](https://github.com/wispiANt/lean-proofs) with the [CI dependencies](../.github/workflows/ci.yml), run

~~~sh
scripts/check-challenge.sh unequal-bias
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py unequal-bias
scripts/verify-comparator.sh unequal-bias
~~~
