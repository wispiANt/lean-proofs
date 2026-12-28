# Judicious partitions of uniform hypergraphs

For fixed positive integers $r,k$ and every $\varepsilon>0$, there is a threshold $M$ such that every family of $m\ge M$ distinct $r$-element subsets of a finite vertex set admits **one coloring** with $k$ available colors satisfying

$$
\#\{e\in E : \chi(v)=j\text{ for every }v\in e\}
\le \frac{m}{k^r}+\varepsilon m
\qquad\text{for every color }j.
$$

[AllColours.bollobas_scott](Solution.lean) answers the question in Béla Bollobás and Alexander D. Scott, [*Problems and results on judicious partitions* (2002), §3, display (14), author copy p. 11](https://people.maths.ox.ac.uk/scott/Papers/judprob.pdf#page=11). There the authors discuss the conjecture for $r\ge4$. The Lean theorem includes the smaller positive ranks too. The threshold comes before the vertex type and the edge family, which makes the $o(m)$ error uniform over both. Vertices may be isolated, color classes may be empty and there is no degree restriction. The result concerns edges contained in a class. Display (19) concerns a different problem with mixed edge sizes.

The expected count in each class under independent uniform coloring is exactly $m/k^r$. High-degree vertices make it difficult to control every count at once. The [proof](informal-proof.md) first finds a two-class split with targets determined by how many colors each side still needs. It recurses on the two induced families, using disjoint palettes. For three colors, for instance, the first split gives one side two colors and the other one. A final equal split on the first side changes its leading factor from $(2/3)^r$ to $(2/3)^r(1/2)^r=1/3^r$.

[Challenge.lean](Challenge.lean) gives the independent specification for Comparator. Its one intentional placeholder is outside the solution's imports. [Solution.lean](Solution.lean) proves the theorem using only `propext`, `Classical.choice` and `Quot.sound`. The conclusion gives an asymptotic upper bound. It supplies neither an explicit threshold nor an error rate.

## Mathematical sources

The high-degree reduction adapts the proof of Theorem 10 of the [2002 paper](https://people.maths.ox.ac.uk/scott/Papers/judprob.pdf#page=11). The earlier [Conjecture 8, p. 19](https://people.maths.ox.ac.uk/scott/Papers/hyperjud.pdf#page=19) has “3-uniform” with a variable exponent in the author copy. Display (14) in 2002 states the uniform-rank question explicitly.

[Scott, Conjecture 4.3](https://people.maths.ox.ac.uk/scott/Papers/bccsurvey.pdf#page=19) gives the formulation for $r\ge3$ and $k\ge2$. Bollobás and Scott proved the triple case in 1997 (Theorem 1 and Corollary 2). Their 2002 Theorem 10 allows a larger leading coefficient in higher ranks. [Yang and Zeng, p. 2](https://arxiv.org/abs/2612.39569v1) credit [Hou, Wu and Yan](https://doi.org/10.1016/j.jcta.2016.02.004) with a bound whose denominator is $(k-1)^r+\sqrt{r}(k-1)^{r/2}$, smaller than $k^r$ for $r\ge3$. We rely on that account for this attribution. The [2020 erratum](https://doi.org/10.1137/20M1360505) to the rank-four argument of Hou, Wu, Zeng and Zhu reports counterexamples to its Lemma 4 even for two colors.

[Wu and Hou, Theorem 1.3](https://doi.org/10.1007/s10878-017-0153-x) obtain the stated asymptotic bound for fixed $r\ge3$, $k\ge2$ under the density condition $m=\Omega(n^{r-3+\delta})$ for some fixed $\delta>0$, where $n$ counts vertices. For two classes, [Tang, Xu and Wang, Theorem 1.2](https://doi.org/10.1007/s10114-016-4736-8) treat bisections under density or degree conditions. [Hu and Xu, Theorem 1.4](https://doi.org/10.1016/j.disc.2026.115349) give a bisection with an extra allowance of half the maximum degree on one side. This gives sublinear error when the maximum degree is $o(m)$.

For triples, [Lin and Zeng, Theorem 1.4](https://arxiv.org/abs/2610.09864v1) give a stronger error estimate. Their [Theorem 1.5 in a second paper](https://arxiv.org/abs/2610.19800v1) handles prescribed proportions through rank three. The pair-rounding step develops the method of [Yang and Zeng, Lemma 2.1](https://arxiv.org/abs/2612.39569v1). The use of a greedy random order draws on [Pluhár's method](https://doi.org/10.1002/rsa.20267) as described by [Grill and Linzmayer, §2](https://arxiv.org/abs/2403.05674v3). Here a greedy decision gives a provisional probability.

## Related formalizations

The [Lean formalization of Gutin, Nielsen, Yeo and Zhou](https://github.com/google-deepmind/formal-papers-2025/blob/2b76adaaed316373e74e4d8467083fc1f8d8b6c7/arxiv/2507.05827/Papers/arxiv_2507_05827/KPartition.lean#L440-L447) gives a finite weighted graph bound. With unit weights its error is $(k-1)\Delta/(2k^2)$ for $n\ge k\ge2$, covering rank two when the maximum degree $\Delta$ is sublinear in $m$. The earlier mixed-size project covers all colors through rank three and two colors through rank four, with further results under extra hypotheses. A separate rank-five project gives a quantitative two-color bound. [formalization.yaml](formalization.yaml) identifies these results and the shared two-color proofs below. Novelty is unknown. We make no priority claim.

## Code provenance

| Files | Origin and changes |
| --- | --- |
| Challenge, Solution, statement definitions and rank joins | Written for this theorem. The two statements use finite sets of finite sets to enforce simplicity. |
| Weighted trace library, equal-split estimates and arithmetic checkers | Shared with [scott-exact at 84d323e](https://github.com/wispiANt/lean-proofs/tree/84d323e8465874e4c10fa6729771c6b25b151dec/scott-exact), Apache-2.0. Balance, Trace and Weighted include the extra lemmas converting a weighted estimate to an asymptotic split. Some deprecated Lean names are updated. [EqualAll](EqualAll.lean) uses the weighted theorems directly. |
| Recursion, unequal splits and their estimates | Project proofs. The asymmetric reduction adapts the squared-loss rounding and trace argument. The clock law, multiplier and joint estimates handle unequal targets. |
| Batch, MidRank, Six and ExactLow data | Equal-split witnesses from the same [Apache-2.0 source](https://github.com/wispiANt/lean-proofs/tree/84d323e8465874e4c10fa6729771c6b25b151dec/scott-exact). |
| Range, LowRank, LowR, LowBook and endpoint data | Project-generated witnesses and proofs. [FastQuote](FastQuote.lean) applies the shared fixed-point checker to the unequal price trees. Lean checks the data and coverage independently of the search programs. |
| Lake configuration | Local project configuration with a pinned Mathlib dependency. |

The stronger two-color conclusion of `Scott.exact_bipartition` is not a premise. All the Lean files needed beyond Mathlib are included here.

### Reading the Lean comments

Unqualified section and theorem numbers in the proof comments refer to earlier mathematical manuscripts. In [Weighted](Weighted.lean) and [Trace](Trace.lean), Theorem 2 is the weighted trace bound and its common-weight specialization. “The paper” in [Balance](Balance.lean) is that same manuscript. Lemma 7 in [Price](Price.lean) gives the cubic comparisons, Section 4 in [Root](Root.lean) concerns the greedy order and Section 7 in [ClockData](ClockData.lean) concerns the choice of clocks. Although the header of Balance mentions conditional expectation, `step` chooses an endpoint by the sign of the linear term.

“Remaining” and “still needed” describe hypotheses of intermediate reductions. For example, `assemble` in [Assembly](Assembly.lean) gives a sufficient condition using an entire interval of unequal odds. The final proof uses [EqualAll](EqualAll.lean) for equal splits and [AnyFrom4](AnyFrom4.lean) to combine the rank cases. At ranks 4–33 it only needs the narrower set of odds in [Sparse](Sparse.lean). The package proves the estimates in [Joint](Joint.lean), [Forcing](Forcing.lean) and [Main](Main.lean) needed along this route.

## Verify

Use Lean v4.37.1 and [Mathlib 58f6e1ab](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). From the [repository root](https://github.com/wispiANt/lean-proofs), with the verification dependencies installed, run

```sh
(cd judicious-uniform && lake exe cache get)
scripts/check-challenge.sh judicious-uniform
(cd judicious-uniform && lake build)
python3 -I scripts/check-lean-sources.py judicious-uniform
python3 -I scripts/axiom-probe.py judicious-uniform
scripts/verify-comparator.sh judicious-uniform
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
