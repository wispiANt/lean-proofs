# Three-wise intersection in the Boolean cube

Suppose every three members of a family of subsets of $[n]$ have at least $t$ common points. Members may repeat. For $1\le t\le n$, [ThreeWise.erdosFrankl](Solution.lean) proves that the maximum family size is

$$
\max_{0\le 3a\le n-t} 2^{n-t-3a}\sum_{j=0}^a\binom{t+3a}{j}
$$

over integer radii. To attain it, fix a block of $t+3a$ labels for a maximizing radius and take every set omitting at most $a$ labels from that block. Three sets together omit at most $3a$ block labels. The theorem proves that these are all the maximizers, allowing ties and relabelling.

## Question and proof

Erdős and Frankl asked whether one of these constructions is largest. See [Frankl, Wang, Yang and Zhang, pp. 1–2](https://arxiv.org/pdf/2612.26851v1#page=1) for the question and the repetition convention. Their Theorem 1.1 covers multiplicity at least five. Their Theorem 1.4 recalls the size and equality cases for sufficiently large $n$ at fixed positive $n-t$. Theorem 1.5 gives the star bound for $t \le 4$ at multiplicity three. Taking complements gives [Cambie, Girão and Kang, Conjecture 3.1](https://arxiv.org/pdf/1808.02352v2#page=4) for k = 3 and 1 ≤ d = n−t < n. At d = 0 only the full set can belong to the original family.

[Frankl (1976), p. 73](https://doi.org/10.1017/S0004972700036777) attributes the conjecture to Erdős and Frankl. The published [Cambie, Girão and Kang article](https://doi.org/10.37236/8288) numbers the union formulation Conjecture 6.

[Yulai Ma, Theorem 1.1, pp. 1–2](https://arxiv.org/pdf/2612.29659v1#page=1) proves the maximum and classifies all extremal families for every $r \ge 3$, allowing repetitions. Setting $r=3$ and $i=a$ gives the full result above, including all maximizing blocks. Ma also shows that at most two radii maximize the expression and that a tied pair must be consecutive. The Lean target omits this restriction on ties.

For $t=1$ and $n \ge 2$, [Tokushige’s theorem and its extension by Wu and Feng, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2606.31075v1#page=2) and the [Lean proof of the Tokushige bound](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2606.31075/Papers/arxiv_2606_31075/MainTheorem.lean) already yield the bound and equality cases. Set the multiplicity to three and each probability to one half, so the second probability is below $2/3$. Every set then has mass $2^{-n}$, so the maximum measure of one half gives $2^{n-1}$ sets, with equality only for a star. We use no code from that formalization.

The Omega Institute’s Lean results concern triples whose union omits at least $t$ labels. For $t=2$ and $n\ge 2$, [`exact_product_bound`](https://github.com/the-omega-institute/trureturing/blob/9ec840bf252a8f504d3bddbf212e758a8d035a10/D5/S3/Combinatorics/SetFamilies/CrossTwoUnionProduct.lean#L103) bounds the product of the three family sizes by $(2^{n-2})^3$, with equality exactly for three copies of the powerset of a common $(n-2)$-set. Taking three copies of one family and complementing each member gives the full $t=2$ result here. The maximum is $2^{n-2}$, attained exactly by all sets containing a fixed pair.

For downward and right-closed families, [`shifted_product_density_bound`](https://github.com/the-omega-institute/trureturing/blob/9ec840bf252a8f504d3bddbf212e758a8d035a10/D5/S3/Combinatorics/SetFamilies/CrossUnionDensity.lean#L786) gives sharp product bounds for $1\le t\le 3$. For one such family, [`sharp_three_and_four_density`](https://github.com/the-omega-institute/trureturing/blob/9ec840bf252a8f504d3bddbf212e758a8d035a10/D5/S3/Combinatorics/SetFamilies/SharpTripleDensity.lean#L407) gives density at most $1/16$ at $t=4$ and at most $7/64$ at $t=3$ if its members cover every label. Taking subsets and shifting all three copies together transfers the sharp size bounds at $t=3,4$ to arbitrary families. These density bounds do not classify equality. Finally, [`family_walk_product`](https://github.com/the-omega-institute/trureturing/blob/9ec840bf252a8f504d3bddbf212e758a8d035a10/D5/S3/Combinatorics/SetFamilies/CrossUnionShifts.lean#L942) gives a general product estimate and the exact bound and equality case at $t=n$. We compared these statements at source level and used no code from them.

The [AFTD definition](https://github.com/rainwangphy/aftd-platform/blob/13f893e7d4861bb7fd2993bb33991bd95941fe2c/lean/AFTD/Kb/Tcs/IsRWiseTIntersecting.lean) `is_r_wise_t_intersecting` specializes at $r=3$ to the same intersection condition as `ThreeWise.Intersects`. That file defines the condition and gives no extremal bound.

The [informal proof](informal-proof.md) adapts reflection and missing-set comparisons from Section 4 of Frankl et al. and extends the shift reversal of their Theorem 2.1. To control asymmetric sections, it bounds the product of three family sizes under a common union constraint. See [the statement definitions](ThreeWise/Statements.lean), [the product lemma](ThreeWise/TheoremTwo.lean) and [the return to one family](ThreeWise/TheoremOne.lean).

## Provenance

All paths in the first three rows are relative to [our earlier EMC library](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/erdos-matching-three/EMC) at commit `a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8`. The [repository license](../LICENSE) is Apache-2.0.

| File | Source and changes |
| --- | --- |
| ThreeWise/Filtration.lean | Extracts and combines finite averages, layer counting and positivity from Basic, SwapAvg, MomentsCount, SpectralCore, SpectralK and SpectralRatio. Narrows imports and omits matching-specific material. |
| ThreeWise/Sampling.lean | Adapts avg_insert from SwapAvg and develops the sampling argument. |
| ThreeWise/Slice.lean | Adapts the adjoint-square argument of SpectralMixed (mix_psd) with different multipliers for two unequal layers. |
| Other Lean files | Written for this proof. Challenge repeats the statement definitions with one intentional placeholder. Solution applies theorem1. |
| Lake and comparator configuration | Adapted from [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/perfect-matching-diameter) with this library and target. Mathlib is a separate Apache-2.0 dependency. |

## Verify

Use Lean 4.36.0 with Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this directory run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with the dependencies in [CI](../.github/workflows/ci.yml), run

```sh
ruby scripts/validate-formalization.rb erdos-frankl-three/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py erdos-frankl-three
./scripts/verify-comparator.sh erdos-frankl-three
```

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
