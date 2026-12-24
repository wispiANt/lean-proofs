# A linear threshold for weighted diversity of intersecting families

[Peter Frankl and Jian Wang, *On the $C$-diversity of intersecting hypergraphs*, arXiv:2308.14028v2](https://arxiv.org/abs/2308.14028v2), submitted 27 August 2023 and revised 10 December 2024, write on [page 15](https://arxiv.org/pdf/2308.14028v2#page=15)

> **Theorem 5.1 ([15]).** Let $\mathcal F\subset\binom{[n]}{k}$ be an intersecting family. For $n$ large enough,
>
> $$\gamma_C(\mathcal F)\leq\begin{cases}
> (7-3C)\binom{n-7}{k-3}+(28-16C)\binom{n-7}{k-4}&\text{ for }\frac32\leq C<\frac74,\\
> (7-3C)\binom{n-7}{k-3}&\text{ for }\frac74\leq C<\frac73,
> \end{cases}$$
>
> with equality holding if and only if $\mathcal F$ is isomorphic to $\mathcal F_{\mathcal L^+}$ in the former case and $\mathcal F_{\mathcal L}$ in the latter (with $C\neq\frac74$).

The unnumbered question immediately following the theorem is

> It is natural to ask whether Theorem 5.1 also holds under a linear constraint of $n$.

The displayed range excludes $C=7/3$, despite the inclusive upper endpoint in the preceding prose. The uniqueness clause excludes $7/4$. The next question, Conjecture 5.2, concerns ordinary diversity.

On [page 3 of the same revision](https://arxiv.org/pdf/2308.14028v2#page=3) the authors prove the adjacent range.

> **Theorem 1.8.** Let $1<C<\frac32$. Suppose that $\mathcal F\subset\binom{[n]}{k}$ is an intersecting family with $k\geq3$ and $n\geq\frac{42k}{3-2C}$. Then
>
> $$\gamma_C(\mathcal F)\leq (3-2C)\binom{n-3}{k-2}$$
>
> with equality holding if and only if $\mathcal F=\mathcal F_{\bigtriangleup}$ up to isomorphism.

Here $\mathcal F_{\bigtriangleup}$ consists of all sets meeting a fixed triple in exactly two points.

## Answer

For an intersecting family $F$ of $k$-subsets of an $n$-point set, write $\Delta(F)$ for its largest point degree and $\gamma_C(F)=|F|-C\Delta(F)$. For each real $3/2\le C<7/3$ and every $k\ge3$ the sufficient condition is

$$n\ge\frac{10^{18}}{7-3C}k.$$

* `Weighted.weighted_maximum` proves that the greatest score is exactly the displayed bound in Theorem 5.1, including attainment. The second binomial coefficient is zero at rank three.
* `Weighted.weighted_equality` proves the upper bound and both directions of the following classification, with arbitrary point labels.

Fix a Fano plane on seven core points. Include every set whose trace on the core is a line. The only possible additions have trace a four-point set containing a line. Below $7/4$ take every such addition. Above $7/4$ take none. At $7/4$ take any selection whose degrees on the **seven core points** agree. This includes selections in which all additions share an outside point.

At $k=3$ and $C=3/2$ there is also a six-point equality case. Choose one triple from each complementary pair, with every point in five triples. For example,

    123 124 135 146 156 236 245 256 345 346

has score $10-(3/2)5=5/2$, the same as the seven Fano lines. Thus the literal uniqueness statement of Theorem 5.1 fails at this endpoint. [Hao Huang (2018), p. 7](https://arxiv.org/pdf/1804.11269v1#page=7) uses this design for ordinary diversity (send $4,5,6$ to $6,4,5$, respectively). [Bickle (2025), Theorem 3, case 6b, p. 217](https://ajc.maths.uq.edu.au/pdf/93/ajc_v93_p216.pdf#page=2) lists the same ten triples. Neither result gives the weighted equality classification.

## Prior work

[Frankl and Wang, Theorem 5.1](https://arxiv.org/pdf/2308.14028v2#page=15) cite Magnan, Palmer and Wood as [reference 15](https://arxiv.org/pdf/2308.14028v2#page=16). For fixed rank and weight and sufficiently large $n$, [Theorem 3 and Corollary 4, p. 4](https://arxiv.org/pdf/2306.00384v1#page=4) state the extremal forms and give the displayed bound, respectively. The authors give no linear threshold and [explain on p. 5](https://arxiv.org/pdf/2306.00384v1#page=5) that their method generally requires a superexponential threshold in the rank. We use their Fano constructions and [analysis of intersecting triple systems](https://arxiv.org/pdf/2306.00384v1#page=11).

At $C=7/4$ the [discussion after Theorem 3](https://arxiv.org/pdf/2306.00384v1#page=4) already identifies equal degrees of the additions on the seven core points as necessary. We prove that this balance suffices. Theorem 3 as printed requires the additions alone to have zero weighted diversity, a stronger condition when an outside degree exceeds the common core degree. For $k=5$, choose all 28 allowed quartets with the same outside point. Every core degree of the additions is 16 but their maximum degree is 28. Their own score is $-21$, while the family including all line extensions attains the maximum. The distinctions at the two exceptional weights refer to the cited preprint statements.

Zhang proves the ordinary-diversity bound and classifies equality for $k\ge2$, $n\ge4k$ and $n\ge6000$ in [Theorem 1.4, p. 2](https://arxiv.org/pdf/2612.08871v1#page=2). [Theorem 1.5, p. 3](https://arxiv.org/pdf/2612.08871v1#page=3) determines maximum double diversity for $k\ge3$ and $n\ge500k$, a linear Fano result for avoidance of two points. We adapt the constrained shifts, heavy links and missing-line comparison from Section 3. The mixed-rank shift argument, weighted error estimates and endpoint analysis are described in the [informal proof](informal-proof.md).

[Kupavskii](https://arxiv.org/pdf/1709.02829v2#page=2), [Frankl and Wang](https://arxiv.org/pdf/2304.11089v1#page=4) and their [double-diversity paper](https://arxiv.org/pdf/2212.11650v1#page=4) concern deletion of one or two points. [Frankl and Kupavskii](https://arxiv.org/pdf/1811.01111v1#page=2) study diversity and cross-intersection.

[Huang, Liu, Lu and Wu](https://arxiv.org/abs/2607.02589v2) show that no fixed multiple of $k$ suffices to force $\Delta(F)/|F|\ge3/7$ even when $|F|>\binom{n-3}{k-3}$. This concerns the excluded endpoint $C=7/3$. Our linear coefficient depends on $C$. Through 16 December 2026 we found no earlier or concurrent public result giving the proposed maximum under a linear constraint throughout $3/2\le C<7/3$. The equality statement requires the rank-three correction above.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Final release reviews are pending.

No human mathematical review is claimed.

## Code provenance

| File | Source and changes |
| --- | --- |
| Weighted/Families.lean | [Daniel-Antoniu Bence-Muk’s shifting lemmas](https://github.com/bence-muk/emc-three-disjoint/tree/bb5bce14e0ce6e09da767f16950c9037cb50c616) (MIT), via [LeanPool](https://github.com/LeanPool/lean-pool/tree/8b871a76c49bde4f9d018bd76aaccc8e61b9f42b/LeanPool/ErdosMatchingThree/Uniform) (Apache-2.0) and the EMC port. Retains `shift`, `swapSet` and related weight and membership lemmas. See Weighted/LICENSE and Weighted/NOTICE. |
| Weighted/Trace.lean | [Frankl–Wang diversity](https://github.com/wispiANt/lean-proofs/tree/b543a4d4f1bcbd9d60e88306ca9d75a2fe1d071a/frankl-wang-diversity) (Apache-2.0). The proof of `trace_count` extends the prescribed pair bijection in `fiber_card` to arbitrary trace sizes. |

[Repository root](../)
