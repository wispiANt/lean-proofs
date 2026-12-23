# Products of cross-intersecting families in the Boolean cube

Let $r\ge3$ and $1\le t\le n$. Choose one set from each of $r$ families of subsets of $[n]$. If every choice has at least $t$ labels in common, how large can the product of the family sizes be?

Put $u=n-t$. Leave $\ell$ labels free and divide $u-\ell$ as evenly as possible into $r$ nonnegative integer caps $a_i$. Family $i$ takes **all** sets omitting at most $a_i$ labels from the same block of $n-\ell$ labels. The maximum product is

$$
\max_{0\le\ell\le u} 2^{r\ell}\prod_{i=1}^r\sum_{j=0}^{a_i}\binom{n-\ell}{j}.
$$

Every maximizer arises this way. All maximizing integer choices of $\ell$, assignments of the caps and choices of the common block are allowed.

## Results

The [precise statements](EF/Challenge.lean) use independent choices, allowing repeated sets. The [informal proof](informal-proof.md) gives the formulas, including the normalization for probability measures.

| Lean declaration | Scope |
| --- | --- |
| [EF.product_theorem](EF/Uniform.lean) | The counting bound above, attainment and both directions of equality. |
| [EF.single_theorem](EF/SingleTheorem.lean) | For one family, the maximum size is $\max_{0\le ra\le u} 2^{u-ra}\sum_{j=0}^a\binom{t+ra}{j}$. Exactly the omission families with maximizing integer radius $a$ on a block of size $t+ra$ attain it. |
| [EF.biased_theorem](EF/Biased.lean) | Product and single-family bounds with both equality characterizations for independent inclusion with a common probability $0<p\le1/2$. [EF.biased_attainment and EF.biased_single_attainment](EF/Bias.lean) give witnesses separately. |
| [EF.optimizers](EF/Optimizers.lean) | The maximizing radii, possible free counts, tie limits and star threshold for the candidate scores. |
| [EF.vc_theorem](EF/Uniform.lean) | If the symmetric differences of all choices have VC dimension at most $0\le u<n$, the same counting product bound with $t=n-u$ is sharp. No classification before compression is asserted. |

For example, when $r=4$, $n=15$ and $t=11$, requiring all 11 specified labels gives 16 sets. Requiring at least 14 of the 15 labels also gives 16. Both maximize the single-family count, and four copies of either family maximize the product. This is the tie at $t=2^r-r-1$ when $u\ge r$.

## Questions and earlier results

[Gupta, Mogge, Piga and Schülke, §4, (4.1), p. 11](https://arxiv.org/pdf/2010.11928v2#page=11) ask for the maximum product of sizes or measures and discuss a large multiplicity case. The question remains (4.1) on p. 1456 of the [journal version](https://doi.org/10.1112/blms.12803). [Chang, Liu and Liu, §5.4, p. 20](https://arxiv.org/pdf/2606.15618v1#page=20) ask the common-intersection product question. We treat counting measure on the full cube and a common bias through one half. Arbitrary measures, distinct biases, larger biases, fixed layers and $r=2$ are outside this answer.

* [Theorem 1.2 of Wu and Feng](https://arxiv.org/abs/2608.29512v1) implies the sharp product bound for $p \le 1/(t+1)$. For nonempty families, extend each pair to a transversal. Multiplying the two-family bounds counts each factor $r-1$ times. A common $t$-star attains the bound.
* [Frankl and Tokushige, Theorem 4.2(i), p. 16](https://real.mtak.hu/44164/1/jcta50_survey_u.pdf#page=16) credit Frankl with the counting product and uniqueness up to relabelling for $t\le2^r-r-2$. Increasing closures and [Chang, Liu and Liu, Lemma 3.2](https://arxiv.org/pdf/2606.15618v1#page=7) extend that range to smaller common biases. Their [later Theorem 1.9](https://arxiv.org/pdf/2607.21589v2#page=6) covers $t=1$ even with unequal biases up to $(r-1)/r$.
* [Tokushige, Theorem 4 and the conjecture following it](https://n-tokushige.github.io/x/product-final-elsart.pdf#page=5) gives a large multiplicity result and proposes a threshold with individual biases strictly below a reference probability. Our threshold concerns the actual common probability. [His three-wise Theorem 1 and subsequent question, p. 2](https://arxiv.org/pdf/2112.08685v3#page=2) concern one family up to $2/(\sqrt{4t+9}-1)$. He proves the star result with the endpoint tie for $t\ge15$. For the question at $2\le t\le14$, our bias range includes that interval for $4\le t\le14$ and stops at one half for $t=2,3$.
* For the Erdős–Frankl single-family question see [Frankl, Wang, Yang and Zhang, pp. 1–2](https://arxiv.org/pdf/2612.26851v1#page=1). Their Theorem 1.1 covers counting for $r\ge5$. We adapt shift reversal and the reflection and missing-set arguments of Theorem 2.1 and §4. The [three-wise package](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three) already proves the counting case at $r=3$, including a product theorem on the complement side.
* [Cambie, Girão and Kang, Conjecture 3.1, p. 4](https://arxiv.org/pdf/1808.02352v2#page=4) state the single-family question in union form for positive union budgets. For $d<n$, complementing sets gives this bound from EF.single_theorem with $t=n-d$. Their Lemma 2.1 supplies the simultaneous compression argument for the VC consequence.

The optimizer rules and VC bound accompany the intersection results. We make no priority claim. The [indexed abstract of Liu et al.](https://zbmath.org/08292577) describes bounds for sums in hereditary families. Our account of [Frankl’s earlier cross results](https://doi.org/10.1016/0095-8956(91)90075-U) follows the survey cited above.

An [earlier Lean formalization](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.15618/Papers/arxiv_2606_15618/ExtremalProduct.lean) proves the product bound and star attainment for t = 1. We use no code from that proof.

## Provenance

The project includes the [ThreeWise library](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three/ThreeWise) at commit `e73afb895803d761b5b230fe1039de44a3a2f5ce`. The [repository license](../LICENSE) is Apache-2.0.

| Files | Source and use |
| --- | --- |
| ThreeWise.lean and ThreeWise/ | Included from the three-wise package. Filtration, Sampling and Slice in turn adapt finite averages, sampling and spectral arguments from [EMC](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC). See [upstream provenance](https://github.com/wispiANt/lean-proofs/tree/e73afb895803d761b5b230fe1039de44a3a2f5ce/erdos-frankl-three#provenance). |
| EF/Three, Transfer, FourDraw, FourTransfer and LayerControl | Use ThreeWise results including theorem2, union_theorem, missing_cube and restricted_density. FourDraw adapts Sampling. |
| EF/Union, Weight, Balance, Prefix, Shadow, Restricted, Reflection, Reversal, Rank, Charge and Deficit | Generalize ThreeWise constructions, balancing, suffix and layer counts, reflection, shift reversal, moments and missing-set estimates. |
| EF/WeightedBall, WeightedSlots, WeightedMoments and WeightedGap | Adapt ThreeWise ball statistics, slot deletion, moment and budget arguments to rank weights. |
| Remaining EF modules and entry points | General multiplicity and weighted development building on those libraries. Challenge declares five intentional placeholders. Solution imports the proofs through EF. |
| Lake and Comparator configuration | Standalone project with the two libraries and five targets. Mathlib is a separate Apache-2.0 dependency. |

## Verify

Use Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this directory run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with the dependencies in [CI](../.github/workflows/ci.yml), run

```sh
ruby scripts/validate-formalization.rb erdos-frankl-cross/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py erdos-frankl-cross
./scripts/verify-comparator.sh erdos-frankl-cross
```

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

The reviews were separate from development checks. The later changes clarified comments and copied the shared definitions into the standalone Challenge file for isolated checking. The five statements and their proofs are unchanged. No human mathematical review is claimed.
