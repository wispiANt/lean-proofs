# Judicious bipartitions of simple five-uniform hypergraphs

Given $m$ distinct five-element sets, color the ground set red and blue. How small can we make the larger of the all-red and all-blue counts?

There is a coloring with **at most $m/32+4m^{4/5}$ sets of each color**. The leading coefficient is optimal. This answers the case $r=5$, $k=2$ of [Bollobás and Scott, display (14), p. 11](https://people.maths.ox.ac.uk/scott/Papers/judprob.pdf#page=11). The general question ranges over fixed ranks and numbers of classes. Priority for the case proved here is unknown.

## Results

[Challenge.lean](Challenge.lean) defines the problem independently and contains three intentional proof placeholders. [Solution.lean](Solution.lean) proves the declarations using the [library](FiveUniform/). The [informal proof](informal-proof.md) follows the Lean argument.

| Declaration | Guarantee |
| --- | --- |
| `RankFive.partition` | For every finite simple family of five-element edges, each color contains at most $m/32+4m^{4/5}$ whole edges. |
| `RankFive.asymptotic_bound` | The error is $o(m)$, uniformly over the ground types in each universe. |
| `RankFive.optimal` | For every $a<1/32$ and every $r(m)=o(m)$, all sufficiently large complete five-uniform families violate the bound $am+r(m)$. |

The coloring is a function on the entire vertex type, which can be infinite. Either class may be empty, and isolated vertices are unrestricted. The empty family has both counts zero. No balance, density or maximum-degree condition is imposed.

## Sources and provenance

**Question.** In the authors’ version of [Problems and results on judicious partitions](https://doi.org/10.1002/rsa.10062), §3, display (14), Bollobás and Scott attribute the conjecture to their [1997 paper](https://doi.org/10.1006/jcta.1996.2744). We use the 2002 formulation for fixed $r\ge4$ and $k$. The quantitative step here is the simultaneous finite estimate. Its asymptotic consequence follows by dividing the error by $m$. The elementary obstruction comes from the larger class in a complete family. The exact bound $m/32$ for every $m$ is a separate question.

**Methods.** We use the high-degree reduction from the 2002 paper. We adapt [Yang and Zeng](https://arxiv.org/abs/2612.39569v1), Lemma 2.1, for pair rounding and the last vertex. The reduction to one fractional high-degree vertex and temporary deletion of edges through it inside the high-degree set adapt Case 2 of their proof of Lemma 2.2.

**Earlier bounds.** Write $n$ for the number of vertices and $\Delta$ for the maximum degree. Theorem 10 of the 2002 paper gives a larger leading coefficient. The following results give the asymptotic estimate in restricted cases.

- [Wu and Hou, Theorem 1.3](https://doi.org/10.1007/s10878-017-0153-x) cover $m=\Omega(n^{2+\varepsilon})$ for fixed $\varepsilon>0$.
- [Tang, Xu and Wang, Corollary 2.2](https://doi.org/10.1007/s10114-016-4736-8) give a bisection, in particular when there are no isolated vertices and $\Delta=o(n)$.
- The [zbMATH summary of Jin and Xu](https://zbmath.org/1499.05435) reports a uniform meeting bound for $\Delta=o(m)$. With $k=2$ and $l=1$, complementing gives the same asymptotic inside bound.
- [Hu and Xu, Theorem 1.4 and Remark 1](https://doi.org/10.1016/j.disc.2026.115349) give a bisection with at most $m/32$ on one side and $m/32+\Delta/2$ on the other, sufficient when $\Delta=o(m)$.

For [Hou, Wu and Yan](https://doi.org/10.1016/j.jcta.2016.02.004), we could check only the [zbMATH summary](https://zbmath.org/1334.05118). Its displayed general estimate gives $m/(1+\sqrt5)+o(m)$ here. The extent of overlap with their further partial results is unknown.

**Formal prior work.** The [mixed partition project](https://github.com/wispiANt/lean-proofs/tree/6af2a86f1d0a9388c62f449014dc23251c5522af/bollobas-scott-mixed-partition) (PALOMAR-2026-12-19-000287) proves `BollobasScott.positive_four` through rank four. Its `BollobasScott.core_positive` also gives the five-uniform asymptotic estimate when every four-set belongs to $o(m)$ edges uniformly. Take $k=2$, $s=r=5$, $h=2$. Only four- and five-sets can extend to edges by adding fewer than two vertices, and a five-set occurs at most once. The present estimate removes this restriction. The [Bollobás–Thomason statement](https://github.com/google-deepmind/formal-conjectures/blob/131344c199ac5f0369632954baeded0994335946/FormalConjectures/Arxiv/2611.13660/JudiciousPartitions.lean#L46-L50) asks for five classes each meeting at least $5m/9$ edges at rank five. Here each of two classes meets at least $31m/32-4m^{4/5}$ edges by taking complements.

**Code provenance.** No Lean source was copied from either related project.

| Files | Origin and changes |
| --- | --- |
| `Challenge.lean`, `Solution.lean`, `FiveUniform.lean`, `FiveUniform/*.lean` | Developed for this result. The interval certificates in `Rows` and `Signs` give explicit rational polynomial identities checked with `ring` and `positivity`. |
| Lake configuration and Comparator configuration | Adapted from [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), Apache-2.0. Changed project, module and target names. |

## Verify

Lean v4.36.0 and Mathlib [fc4f59e5](https://github.com/leanprover-community/mathlib4/commit/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) are pinned. From the [repository root](https://github.com/wispiANt/lean-proofs), with the dependencies in the CI workflow installed, run

```sh
(cd judicious-five-uniform && lake exe cache get)
scripts/check-challenge.sh judicious-five-uniform
(cd judicious-five-uniform && lake build)
python3 -I scripts/axiom-probe.py judicious-five-uniform
scripts/verify-comparator.sh judicious-five-uniform
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
