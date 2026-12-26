# The maximum size of a three-wise 2-intersecting uniform family

[Frankl and Wang, Conjecture 6.4 and the question following (6.2), p. 25](https://arxiv.org/pdf/2603.07991v2#page=25) single out the case \(r=3,t=2\). We prove the bound in this case and classify all maximizers.

## Results

Let \(2\le k\le n\) with \(2(n-k)>k-2\). For \(k\ge4\) also require
\[
 5\binom{n-5}{k-4}+\binom{n-5}{k-5}\le\binom{n-2}{k-2}.
\]
The second term is zero for \(k=4\). Let \(F\) be a family of distinct \(k\)-subsets of an \(n\)-point set. Every three members, allowing repetition, must have at least two points in common.

* `FranklWangUniform.mainBound` gives \(|F|\le\binom{n-2}{k-2}\).
* `FranklWangUniform.mainEquality` gives both directions of the classification. Every maximizer consists of all sets containing a fixed pair or, when \(k\ge4\) and the displayed comparison is an equality, all sets taking at least four of five fixed points. Conversely, each listed family is admissible and attains the bound.

For example, at \((n,k)=(6,4)\) the two sizes are 6 and 5. At \((12,8)\) both are 210. The [counterexamples for other parameters](../frankl-wang-exact/) concern the general conjecture. The [biased problem](../tokushige-biased/) uses product measure instead of a uniform layer. No priority claim is made.

[Challenge.lean](Challenge.lean) gives the definitions and two intentional theorem placeholders. [Solution.lean](Solution.lean) imports the proofs. See the [proof outline](informal-proof.md).

## Prior results

Frankl and Wang ask for the inequality. The classification and converse are additional results here. The paper adopts \(k\ge t+2\) on [p. 3](https://arxiv.org/pdf/2603.07991v2#page=3), though Conjecture 6.4 does not repeat this restriction. We include the elementary cases \(k=2,3\), where no set can meet a five-set in four points. Definition 6.1 requires \(n\ge5\) for the comparison family. The theorem also covers \((3,2),(4,2),(4,3)\) in \((n,k)\) coordinates. The [earlier paper of Frankl and Wang](https://arxiv.org/pdf/2409.19344v1#page=2), Conjecture 1.2 and [7], attributes the broader uniform block maximum question to Peter Frankl.

* [Frankl and Tokushige, Theorems 2–3](https://n-tokushige.github.io/x/a.pdf#page=2) give the product-measure maximum \(w^2\) for \(0<w<0.5018\) and an asymptotic uniform bound for \(k/n<0.501\). Their [random walk paper, Theorem 2](https://n-tokushige.github.io/x/random-web.pdf#page=2), gives the exact bound with only pair stars attaining it for sufficiently large \(n\) and \(k/n\le0.501\).
* [Balogh and Linz, Theorem 7](https://arxiv.org/pdf/2104.00778v4#page=4), give the bound and uniqueness up to relabeling for \(n>4(k-2)\). Frankl and Wang's Corollary 1.6(ii) in the [question paper](https://arxiv.org/pdf/2603.07991v2#page=3) includes the boundary for the bound at \(k\ge4\). Their Theorem 1.8 records the range \(n\ge k+\sqrt5(k-2)\) for \(k>2\). Their [earlier Theorem 1.6 and Proposition 1.9](https://arxiv.org/pdf/2409.19344v1#page=3) give uniqueness for \(n>2k\ge4\) and confine any rank-four family without a common pair to five points.
* For \(k\ge4\) in our range with \(2k\le n+2\), [Ma, Theorem 1.2 and Lemma 2.1](https://arxiv.org/pdf/2612.29659v1#page=2), give both conclusions. The comparison implies \(k\le2(n-k)\), as required there. Theorem 1.3 gives the block maximum and equality description through \(k\le(1/2+\eta)n\) for some unspecified \(0<\eta<1/6\). Its proof in §6 reduces sequences approaching half from above to optimal cube models. Here only index zero is optimal on the cube, so the pair star wins sufficiently close to half.
* [Kupavskii and Shubin, Theorem 1.1(ii) and Lemma 2.1](https://arxiv.org/pdf/2612.36093v1#page=2), give the bound for \(2k\le n+2\). Any strict rise among consecutive model sizes would require a rise at the first step. The tie at \((12,8)\) lies outside this explicit range.
* [Blinovsky, Conjecture 2 and discussion](https://arxiv.org/pdf/1402.1505v4#page=3), claims a general block maximum formula. We do not rely on that argument. When \(n<2k\), positivity of \(\alpha+\beta\) in [(27), pp. 12–13](https://arxiv.org/pdf/1402.1505v4#page=12), gives \(\delta<(k-1)/(n-2)\), reversing the inequality used for the contradiction.

Our deletions of supporting coordinates are related to the projections in Ma §4 and Kupavskii–Shubin §§2–3. The shift reversal in [Reverse.lean](FranklWangUniform/Reverse.lean) adapts the argument of Ma's Lemma 3.2(2), pp. 6–7, to the two complementary models. It propagates the choice between two exchanged sets along the layer.

## Related Lean results

Our [NearHalf.conjecture1](https://github.com/wispiANt/lean-proofs/blob/2d6a137bc45420d9817a3e6c8a2541d3e42f2f2f/tokushige-near-half/NearHalf/Uniform.lean#L123) (PALOMAR-2026-12-19-000286) gives both conclusions under the comparison for sufficiently large \(n\) and \(|k/n-1/2|<\varepsilon\). At \((r,t)=(3,2)\) its two models are exactly the ones above. Here the size cutoff and density window are unnecessary.

Repeated choices imply pairwise 2-intersection. Thus [PaperLib's Wilson theorem](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/SetFamily/Wilson.lean#L770) gives the bound for \(n\ge3(k-1)\). At \(k=4\), two members meeting in a pair force that pair into every member. Otherwise a nonempty family is pairwise 3-intersecting, so [PaperLib's structural lemma](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/SetFamily/NontrivialIntersection.lean#L150) gives a common triple or containment in five points. Both give strictly fewer sets than a full pair star for \(n\ge6\). For fixed \(k\ge4\) and sufficiently large \(n\), [the eventual Erdős 702 theorem](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos702.lean#L4740) forces a pair meeting in one point above the bound. See [metadata](formalization.yaml) for declarations and related pairwise work. Mathematical and formal priority are unknown.

## Provenance

| Files | Origin and changes |
| --- | --- |
| PaperLib/Combinatorics/SetFamily/{Katona,LovaszShadow,Shifting,UpwardShift}.lean | [Google DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib), [Apache-2.0](PaperLib/LICENSE). Unchanged from [Kneser–Grundy](https://github.com/wispiANt/lean-proofs/tree/d08d54b76ac066c16177b15cf8d1d7f68ba0538e/kneser-grundy/PaperLib). Used for shadow equality and shifts. |
| FranklWangUniform/Shifts.lean | Adapts [ThreeWise/Shift and Reduction](https://github.com/wispiANt/lean-proofs/tree/d08d54b76ac066c16177b15cf8d1d7f68ba0538e/erdos-frankl-cross/ThreeWise) to one family on a fixed layer. [Apache-2.0](../LICENSE). |
| Other FranklWangUniform modules and entry points | Development for this theorem. Certificate.lean checks the finite differences directly by kernel reduction. |
| Lake and Comparator configuration | Mathlib dependency pinned below. Comparator configuration adapted from [Erdős–Frankl cross](https://github.com/wispiANt/lean-proofs/tree/d08d54b76ac066c16177b15cf8d1d7f68ba0538e/erdos-frankl-cross) for two targets. |

## Verify

Use Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
(cd frankl-wang-uniform && lake exe cache get)
scripts/check-challenge.sh frankl-wang-uniform
(cd frankl-wang-uniform && lake build)
python3 -I scripts/axiom-probe.py frankl-wang-uniform
scripts/verify-comparator.sh frankl-wang-uniform
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
