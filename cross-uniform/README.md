# A complete intersection theorem for two uniform families

Let $1\le t\le k\le n$. Two families $\mathcal A,\mathcal B$ of $k$-subsets
of $[n]$ are cross-$t$-intersecting if every $A\in\mathcal A$ and
$B\in\mathcal B$ satisfy $|A\cap B|\ge t$. There is no requirement on
two members of the same family.

For $0\le j\le k-t$ and $|S|=t+2j$ define

$$
\mathcal F_j(S)=\{F\in\tbinom{[n]}k:|F\cap S|\ge t+j\},
\qquad C=\max_{j,S}|\mathcal F_j(S)|.
$$

**The largest product is $C^2$.** The theorem gives the following
complete list of maximizing ordered pairs.

* If $n+t\le2k$, both families are the whole layer.
* If $t=1$ and $n=2k$, take any half of the layer as $\mathcal A$.
  Then $\mathcal B$ consists of all $k$-sets whose complements are
  absent from $\mathcal A$.
* Otherwise set $u=n+t-2k$. Both families are the same $\mathcal F_j(S)$,
  where $0\le j\le k-t$ and

$$
j\le\frac{(t-1)(k-t+1)}{t+u-2}\le j+1.
$$

Either index in a tie works. Both sides use a common index and block.

[Solution.lean](Solution.lean) proves `CrossUniform.theoremOne`. The
[standalone challenge](Challenge.lean) states the same proposition with
one intentional placeholder. The [proof](informal-proof.md) explains
how a weighted comparison for random orders leads to the product bound
and its equality cases.

## Question and scope

[Tanaka and Tokushige, p. 1](https://arxiv.org/pdf/2503.14844v2#page=1)
ask for this maximum under the name $f(n,k,t)$ immediately before
Conjecture 1. It is also the two-family, equal-rank case of Frankl and
Tokushige's Problem 12.10 in *Extremal Problems for Finite Sets*, p. 75.

[Hirschorn, Conjecture 4](https://arxiv.org/pdf/0808.1434v1#page=7)
also asks about unequal ranks. We address only equal ranks. His proposed
models use a common block of size $t+i+j$ and thresholds $t+i,t+j$.
They always cross-intersect by counting within the block, and include
every diagonal model above. The product bound and attainment therefore
give his proposed value in this range. Lean states the diagonal formula
directly. The assertion about *all* extremizers needs the complement
exception. For example, on four points take the edges $12,23,34$ and
$13,23,24$. Both families have size three, and neither is a star or a
triangle. A block of size one or three would require a star or triangle
in this example, and a block of size two gives unequal threshold sizes.
A four-point block gives at least one threshold bigger than two.
This example and the deduction about Hirschorn's formula are informal.

## Prior results

[Bulgakov, Kozachinskiy and Vyalyi](https://arxiv.org/pdf/2102.10277v1#page=5)
proved an $n^2$ approximation to Hirschorn's value (Corollary 4) and
disproved the value for infinitely many unequal-rank instances with
ranks $2,n-2$ and $t=1$ (Proposition 5).

For $n\ge(t+1)(k-t+1)$ the maximum is already known to be
$\binom{n-t}{k-t}^2$. Tanaka and Tokushige credit Pyber for $t=1$
and prove $t=2$ in Theorem 2. For $t=1$ see also Hirschorn's Theorem 2
attributing the two-rank result to Matsumoto and Tokushige, and
[Chang, Liu and Liu, Theorem 1.8](https://arxiv.org/pdf/2607.21589v2#page=5)
for the full equality statement, including arbitrary halves.
[Zhang and Wu, Theorem 1.6](https://arxiv.org/pdf/2410.22792v1#page=3)
prove the bound and characterize equality for $t\ge3$.
[Bao and Ji](https://arxiv.org/pdf/2510.11724v1#page=4) and
[Bao, Ji and Xiang](https://arxiv.org/pdf/2612.11128v2#page=5)
allow different ranks and ground sizes in their respective Theorems 1.9
for $t\ge3$ and $t=2$. Complementation also gives the corresponding
range for rank $n-k$ and intersection parameter $u=n+t-2k>0$, since
$|A^c\cap B^c|=n-2k+|A\cap B|$.

The Ahlswede–Khachatrian complete intersection theorem (see Hirschorn,
(10)) concerns a single family. Taking two copies gives a lower bound.
The proof here bounds the product even when neither family is internally
$t$-intersecting. Priority for the full result is unknown.

## Related Lean work

The diagonal bound for $t\ge2$ appears in skhakim's
`AKProof.ahlswede_khachatrian_proof` and in PALOMAR-2026-12-24-000327.
There are also separate upper and lower results for Erdős problem 83,
including the construction in PALOMAR-2026-12-05-000071. PaperLib
includes a smaller-family bound, common-star rigidity at prescribed
sizes and a sum bound that gives the product bound at $t=1$, $n=2k$.
See [formalization.yaml](formalization.yaml) for revisions, declarations
and scope. These comparisons concern source statements. No external proof
is assumed.

## Verify

Use Lean 4.36.0 and [mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From the [repository root](https://github.com/wispiANt/lean-proofs), with
the CI dependencies installed, run

```sh
python3 -I scripts/check-lean-sources.py
(cd cross-uniform && lake exe cache get)
scripts/check-challenge.sh cross-uniform
(cd cross-uniform && lake build)
python3 -I scripts/axiom-probe.py cross-uniform
scripts/verify-comparator.sh cross-uniform
```

## Provenance

| Files | Origin and changes |
|---|---|
| `CrossUniform/Shift.lean`, `Exchange.lean` and `Reverse.lean` | The author's own weighted-family work supplied the swap and exchange arguments. They now preserve cardinalities and use two coordinates for uniform shift reversal. |
| Other Lean files and proof text | Developed for this result. The library uses [mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) under Apache-2.0. |
| Toolchain, Lake files and comparator configuration | Adapted from [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter) under the [repository license](../LICENSE), Apache-2.0. The package name and theorem inventory changed. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
