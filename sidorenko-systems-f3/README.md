# Two Sidorenko systems over F₃ answering Questions 5.4 and 5.5 of Kamčev, Liebenau and Morrison

Both answers are **yes**. The two examples use different ways to force many
solutions, and each comes with a proof excluding every equivalent presentation
of the kind in question.

[Informal proof](informal-proof.md) · [Formal statements](Challenge.lean) ·
[Lean proofs](KLM.lean) · [Palomar metadata](formalization.yaml)

## Questions and results

Page references and quotations follow N. Kamčev, A. Liebenau and N. Morrison,
[*Towards a characterisation of Sidorenko systems*, arXiv:2107.14413v3](https://arxiv.org/pdf/2107.14413v3),
Section 5. The journal version is
[*Towards a characterization of Sidorenko systems*](https://doi.org/10.1093/qmath/haad013),
*The Quarterly Journal of Mathematics* **74** (2023), 957–974.

### [Question 5.4, p. 16](https://arxiv.org/pdf/2107.14413v3#page=16)

> Question 5.4. Does there exist a Sidorenko system whose matrix is not equivalent to a matrix where every row is a Sidorenko equation?

[`KLM.question54`](Challenge.lean#L253) gives a full-rank, irredundant
**13 × 36** Sidorenko system. In each of three groups, five pairs share a
difference. One equation couples those differences to six more variables.
The proof exhibits a single three-point set in F₃² on which some row of
each presentation fails the Sidorenko bound. Moreover, no presentation splits the variables
into two nonempty blocks with each row confined to one block.

### [Question 5.5, p. 17](https://arxiv.org/pdf/2107.14413v3#page=17)

> Question 5.5. Does there exist a Sidorenko system L admitting a graph template which is a C₄, where L is not equivalent to any system admitting a graph template that is a tree?

[`KLM.question55`](Challenge.lean#L242) presents the standard **Gowers $U^3$ cube**
as a full-rank, irredundant **4 × 8** system. Four ordered pairs form a
square whose edges alternately equate sums and differences. We prove the
known Sidorenko bound directly and show that no equivalent presentation
admits a forest template with a common tuple length, even with parallel
edges. This rules out every tree template since tuple lengths agree along
edges. KLM’s square on p. 16 is equivalent to a system admitting a star
with a doubled edge.

## What the statements count

For every $n\ge 0$ and $A\subseteq G=\mathbb F_3^n$, an $m\times k$ system
must have at least $|A|^k/|G|^m$ labelled solutions in $A^k$, with repetitions
allowed (Definition 1.6, p. 4). [`KLM.Sidorenko`](KLM/Definitions.lean#L80)
clears the denominator. The targets separately assert full row rank and
irredundancy, meaning that every two distinct variables differ in some solution.
`KLM.Presents` requires equality of scalar kernels after a bijective relabelling.
This covers every row basis and even redundant families of equations.

## Checking the proofs

The shared verification scripts are in the [repository root](../).

In `sidorenko-systems-f3`, use the [pinned Lean toolchain](lean-toolchain)
and [Mathlib revision](lake-manifest.json). The cache download is optional.

```sh
lake exe cache get
lake build
printf '%s\n' 'import Solution' '#print axioms KLM.question54' '#print axioms KLM.question55' | lake env lean --stdin
```

The expected dependencies are `propext`, `Classical.choice` and `Quot.sound`.
The two `sorry` placeholders in `Challenge.lean` specify the targets.
[Solution.lean](Solution.lean) imports the proofs independently.

From the submission repository root containing `scripts/` and
`sidorenko-systems-f3/`, run the comparator on Linux with Bubblewrap,
Python 3 and Lean installed.

```sh
scripts/verify-comparator.sh sidorenko-systems-f3
```

[comparator.json](comparator.json) names both targets and the permitted axioms.

## Related work

KLM’s Theorem 1.3 covers tree templates with parallel edges, and
Remark 1.4 extends the result to forests (p. 3).
[Fox, Pham and Zhao](https://arxiv.org/pdf/1910.06436v2#page=2)
(Theorems 1.4–1.5, pp. 2–3) characterize single Sidorenko equations by whether their nonzero
coefficients can be paired to sum to zero. Question 5.4 concerns an
entire row space. [Frederickson et al.](https://doi.org/10.1007/978-3-031-76738-8_46)
describe a reflection construction preserving the Sidorenko property
(chapter abstract, pp. 711–716).

[Cho et al.](https://arxiv.org/pdf/2411.18389v1#page=9) (Corollary 3.2) show that weakly
norming systems are Sidorenko and describe the [Gowers cube](https://arxiv.org/pdf/2411.18389v1#page=25).
The [change of variables in the informal proof](informal-proof.md)
identifies our square with the product of three two-point sets, so
[Frederickson and Yepremyan’s product theorem](https://arxiv.org/pdf/2308.13489v1#page=5)
(Theorem 1.11, p. 5) also gives its Sidorenko bound. The forest exclusion answers the remaining structural
part of Question 5.5.

[Altman](https://doi.org/10.1017/fms.2025.10128) (pp. 2–3, Theorem 1.1 and
Corollary 1.4) proves that over odd prime fields, linearly generic
two-equation systems fail the Sidorenko property. This confirms KLM’s
Conjecture 5.1 and answers Question 5.3 negatively in that setting.
[Dong, Li and Zhao](https://arxiv.org/pdf/2404.17005v2#page=3) answer
Question 5.2 with an uncommon five-variable system containing an additive
quadruple (p. 3). Their Theorem 1.10(2) on p. 4 proves uncommonness for
many two-equation systems in five variables for sufficiently large primes.

## Credit

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.
