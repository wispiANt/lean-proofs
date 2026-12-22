# Exact common-bias intersection bounds above one half

How large can the product of the probabilities of several families be if every selection has at least $t$ common points? In the product range below, a maximizing tuple uses one block of labels. Each family permits a specified number of omissions there. The caps differ by at most one.

For $r\ge3$, $1\le t\le n$ and common $1/2<p<1$, put $q=1-p$, $\lambda=q/p$ and
$$W(m,a)=p^m\sum_{j=0}^a\binom mj\lambda^j.$$
For $t\le m\le n$, write $m-t=ra+h$ with $0\le h<r$. The model product is $P(m)=W(m,a)^{r-h}W(m,a+1)^h$. A single family has models $V(i)=W(t+ri,i)$ for $0\le i\le\lfloor(n-t)/r\rfloor$. Repetitions are allowed. An empty row makes the cross condition vacuous.

| Result | Exact range and conclusion |
| --- | --- |
| [EF.feasible](Many/Measure.lean) | Every indicated size and radius gives a feasible model of the stated mass. |
| [EF.product_bound](Many/Product.lean) | For $rq\ge5/2$ the maximum is $\max_m P(m)$. Equality requires and suffices that all rows be the entire omission families on one maximizing block, with $h$ caps $a+1$ and the others $a$. |
| [EF.model_rules](Many/Models.lean) | For $rq\ge5/2$ the radii peak at one index or two adjacent indices. At most two product sizes win. See [Statement 3](informal-proof.md) for all ties, endpoints and the star test. |
| [EF.complete_diagonal](Many/Product.lean), [EF.divisible_diagonal](Many/Product.lean), [EF.short_diagonal](Many/Diagonal.lean) | For $rq\ge5/2$ the single-family result below holds if some maximizing size has $h=0$, in particular if $r$ divides $n-t$. It also holds if $n-t<r$. |
| [EF.diagonal_bound](Many/Finish.lean) | For $rq\ge5$ the maximum for one family is $\max_i V(i)$ for all residues. Equality holds exactly for all sets missing at most $i$ points of some $(t+ri)$-set with maximizing $i$. |

Since $q<1/2$, the product hypothesis forces $r\ge6$ and $p\le1-5/(2r)$. The all-residues hypothesis forces $r\ge11$ and $p\le1-5/r$. Only feasibility applies at $r=3,4,5$.

[Challenge](Challenge.lean) indexes block sizes by the number of free labels $\ell=n-m$. The star has $\ell=n-t$. The [proof outline](informal-proof.md) gives the finite cutoff and explains why the last incomplete block requires separate work. [Solution](Solution.lean) imports the proofs only.

## Questions and prior results

* [Tokushige, 2005, Conjecture 2, author PDF p. 2](https://n-tokushige.github.io/x/jh-new.pdf#page=2) asks for the single-family value for all biases. The equality classification strengthens the value assertion in the ranges proved here. [His principal-case Theorem 2](https://n-tokushige.github.io/x/g-final.pdf#page=2) already treats fixed bias, sufficiently large multiplicity and a bounded range of $t$.
* [Chang, Liu and Liu, §5.4 p. 20](https://arxiv.org/pdf/2606.15618v1#page=20) and [Gupta, Mogge, Piga and Schülke, §4 (4.1) p. 1456](https://doi.org/10.1112/blms.12803) ask product questions. Chang, Liu and Liu prove the $t=1$ bound through $(r-1)/r$ in Theorem 1.1, also [formalized by Google DeepMind](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.15618/Papers/arxiv_2606_15618/ExtremalProduct.lean). Gupta et al. discuss large multiplicity in Remark 4.1. Neither question prescribes balanced caps.
* [Frankl, Wang, Yang and Zhang, Theorem 1.1 and §§2–4](https://arxiv.org/pdf/2612.26851v1#page=2) treat counting for one family at $r\ge5$. We adapt their shifting, walk and missing-set methods. The EF package in the provenance table covers common bias through one half for both problems.
* [Yulai Ma, Theorems 1.1 and 1.3, pp. 1–3](https://arxiv.org/pdf/2612.29659v1) gives the sharp single-family bound on the Boolean cube at $p=1/2$ and treats uniform layers up to densities slightly above one half. Here both sharp bounds concern product measure with $p>1/2$.

* At $t=1$, Chang, Liu and Liu's stability result (§4, [Lean version](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.15618/Papers/arxiv_2606_15618/ProductStability.lean)) also implies the equality classification here. For an exact maximizer one can take the stability error arbitrarily small. Once the symmetric differences have mass below the smallest atom, every row equals the same star. Their [later paper](https://arxiv.org/pdf/2607.21589v2) (Theorems 1.8–1.9) includes the unequal-bias product bound for $t=1$.
* For one family at $t=1$, [Wu and Feng, Theorem 1.2](https://arxiv.org/pdf/2606.31075v1) ([Lean formalization by Google DeepMind](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2606.31075/Papers/arxiv_2606_31075/MainTheorem.lean)) allow different probabilities on different coordinates. In our sharp range $p< (r-1)/r$, so their condition on the $(r+1)$st probability holds even if the list needs padding by zeros. The maximum mass is $p$, attained exactly by stars. This covers the single-family case at $t=1$ and leaves the product of distinct families and larger $t$ outside that theorem.
* [Tokushige's 2011 author manuscript](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=5), Theorem 4, gives a product star range for sufficiently large multiplicity and restricted biases and $t$. [Shimizu and Tokushige](https://arxiv.org/pdf/2609.33187v1) explain the gap in Lemma 1 after Theorem 2 and give a corrected walk bound in Proposition 5. The [counterexample](https://github.com/wispiANt/lean-proofs/tree/39b96a5c1d0ec974be157224f3eab21aac98c34a/tokushige-disproof) to the conjectured extension after Theorem 4 concerns unequal biases. The [near-half results](https://github.com/wispiANt/lean-proofs/tree/2d6a137bc45420d9817a3e6c8a2541d3e42f2f2f/tokushige-near-half) use related omission models for uniform layers and antichains.

These are partial answers. Novelty is unknown. The constants are sufficient. We make no priority claim and draw no conclusion for unequal biases.

## Provenance and changes

All code here is under [Apache-2.0](LICENSE). The following links pin the source revisions. Paths in the table omit the Lean extension.

| Files | Source and changes |
| --- | --- |
| Challenge, Many/Defs, Union, Caps, Weight, Single, Bias, Diagonal, Measure | [EF](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross/EF) statement primitives, complementation, counting, constant-cap rigidity from SingleTheorem and measure conversion. New above-half statements and normalization lemmas. |
| Many/Prefix, Shift, Reversal, Sections, Reduction, Cap, Restricted, Moments, Deficit, ThreeDraw and Weighted files | Same EF library. Combine section, reduction and induction lemmas. Extract right shifts, weighted comparison and sampling. Replace the frequency, budget and deficit estimates. Restrict the proof to common bias and remove sibling dependencies. |
| Many/Steps, Gain, Signs, Peaks, CrossPeaks, PeakSets, Star, WeightedBall, WeightedBlocks | EF scalar comparison with a new bound for successive increases of the truncated mean. |
| Many/Exchange, Layers, Ratios, Reflection, Sampling | Local extracts from [ThreeWise](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three/ThreeWise) via EF, including Shift, Exchange, Frequency, Layers, Ratios, Moments, Gap, Rank, Charge, Reflection, Filtration and Sampling. Use one family type and omit counting specializations. Reflection also adapts EF.Reflection. |
| Finite averages and sampling in Many/Sampling | ThreeWise.Filtration and Sampling in turn use [EMC](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC), including Basic and SwapAvg. Retain finite averages, disjoint sampling and the missing-cube estimate. |
| Many/Finish, other modules, Solution and configuration | Finish adapts EF.Assembly and WeightedDiagonal for shift reversal. Remaining estimates, finite walk argument and assembly specialize this proof. The standalone Lake project uses public modules, self-contained statement definitions and seven comparator targets. Mathlib is a separate Apache-2.0 dependency. |

### Guide to inherited section labels

The following comment labels identify steps in the adapted arguments. The links give their local counterparts.

| Label | Module and step | Proof outline |
| --- | --- | --- |
| U §4 | [Reflection](Many/Reflection.lean), first-hit injection | [Product proof](informal-proof.md#product-proof) |
| U §5 | [Restricted](Many/Restricted.lean), suffix counts on a complement | [Product proof](informal-proof.md#product-proof) |
| B §Weighted transfer | [WeightedGeometric](Many/WeightedGeometric.lean), summing the excess bounds | [Product proof](informal-proof.md#product-proof) |
| B §Finding the maximizing block | [Gain](Many/Gain.lean), one-label recurrence | [Model comparisons](informal-proof.md#model-comparisons-and-the-product-corollaries) |
| U §6 | [Steps](Many/Steps.lean), scalar comparison of successive ratios | [Model comparisons](informal-proof.md#model-comparisons-and-the-product-corollaries) |

## Contributions and review

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

These reviews were separate from development checks. No human review claimed.

## Verify

Use Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) with the [CI dependencies](../.github/workflows/ci.yml), run

```sh
scripts/check-challenge.sh biased-many
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py biased-many
scripts/verify-comparator.sh biased-many
```
