# The Lee–Siggers–Tokushige conjecture and the fixed-dimension product

How large can the product of two families' probabilities be if every set in one family shares at least $t$ elements with every set in the other? There are two answers. One bound works in every dimension. For a fixed ground set the optimum can be smaller, and the two families that realize it can be different.

[Lean statements](Challenge.lean) · [Solution](Solution.lean) · [Proof guide](informal-proof.md) · [Metadata](formalization.yaml)

Take $t\ge1$ and $n\ge0$ integers. Write $\mu_p$ for the law of a subset of $[n]$ containing each label independently with probability $p$. For $0\le i\le n$ put
$$
D_n(i)=\{S:|S|\ge n-i\},\qquad H_n(i)=\mu_p(D_n(i)).
$$
A block model on $I$ of size $t+2j$ accepts $S$ if $|S\cap I|\ge t+j$. Its measure is $G_j=H_{t+2j}(j)$. This number is defined even if the block cannot fit on $[n]$.

## The dimension-independent inequality

[`LST.lee_siggers_tokushige`](Solution.lean) proves the full-binomial-tail formulation of [Conjecture 1 of Lee, Siggers and Tokushige](https://arxiv.org/pdf/1509.02249v1#page=2) with all equality cases. For $0<p<1/2$, choose a nonnegative integer $r$ satisfying
$$
r\le p(t+2r-1),\qquad p(t+2r+1)\le r+1.
$$
Such an index always exists ([Range](LST/Range.lean)). Then $\mu_p(A)\mu_p(B)\le G_r^2$. Equality holds precisely for two copies of one block model on the same labels, with any index satisfying these inequalities that fits. At a tie one may choose either fitting size. If neither fits, the bound is strict.

At $t=1,r=0$ the printed lower fraction is $0/0$. The first inequality above makes the lower test automatic. When $t=1$ and $p=1/2$, every index wins and $G_r=1/2$. The product is at most $1/4$, with equality precisely when $A$ is increasing of measure $1/2$ and $B=\{S:[n]\setminus S\notin A\}$. For $t>1$ no finite index wins at half bias.

**Why the block size matters.** When $t+2r\le n$, $G_r$ equals the measure of the family in the conjecture. For smaller $n$, it still counts all $t+2r$ independent labels, as in [the authors’ later equation (1)](https://arxiv.org/pdf/1807.02252v4#page=2). Adjoining free labels preserves both probabilities and cross-intersection. This explains why the same bound applies even when its value is unattainable.

The literal family on $[n]$ can give a false bound. Take $n=t=2$, $r=1$ and $p=2/5$, the upper endpoint. No subset has three elements in the first four labels, so the printed family is empty. Yet $A=B=\{[2]\}$ gives product $p^4>0$. This counterexample is a direct calculation here. The Lean theorem uses the full tail throughout.

## The exact maximum on n labels

[`LST.fixed_dimension`](Solution.lean) answers the two-family equal-bias case of [Frankl and Tokushige, Problem 12.11](https://doi.org/10.1090/stml/086) (2018, p. 75) and [Gupta, Mogge, Piga and Schülke, §4 (4.1)](https://arxiv.org/pdf/2010.11928v2#page=11). The book asks for given biases in $(0,1)$, possibly different, and the paper allows more general measures. Both allow more than two families. Here both families use one Bernoulli measure, with the endpoints included as well.

For $n\ge t\ge2$ and $0<p<1$ take the greatest value in this list. Every pair in a winning row attains it, including every tie, and the list exhausts the maximizers.

| Index condition | Product | Families |
| --- | --- | --- |
| $j\ge0$, $t+2j\le n$ | $G_j^2$ | Two copies of the same block model |
| $i\ge1$, $n=t+2i-1$ | $H_n(i-1)H_n(i)$ | $D_n(i-1)$ and $D_n(i)$ in either order |

For instance, at $n=4,t=3,p=2/5$ the full set paired with the sets of size at least three gives $28/25$ times the only fitting block product.

For $t=1$ and $n\ge1$, let $A^*=\{S:[n]\setminus S\notin A\}$ be the complement dual. Write $M$ for the strict majorities and $E$ for the middle layer $2|S|=n$.

* Below half bias and above zero, the maximum is $p^2$. Both families are all sets containing the same specified point.
* At half bias the maximum is $1/4$. Choose any increasing $A$ of measure $1/2$ and take $B=A^*$.
* Above half bias and below one, the maximum is $(\mu_p(M)+\mu_p(E)/2)^2$. Take $A=M\cup S$ where $S$ is any half of $E$, and $B=A^*$. For odd $n$ the middle layer is empty.

At $p=0$ or $n<t$ every admissible pair gives zero. At $p=1$ with $n\ge t$, precisely the admissible pairs containing the full set on both sides attain one.

## Earlier results

* For $n\ge t$, index zero gives the common $t$-star product $p^{2t}$ through $p=1/(t+1)$. [Frankl, Lee, Siggers and Tokushige, Theorem 1.3](https://arxiv.org/pdf/1303.0657v4#page=3) covered $t\ge14$ and [Tanaka and Tokushige, Theorem 4](https://arxiv.org/pdf/2503.14844v2#page=3) covered $t=2$. [Wu and Feng, Theorem 1.2](https://arxiv.org/pdf/2608.29512v1#page=4) proved this bound for every positive $t$, even with different positive biases at most $1/(t+1)$, with uniqueness of the common star in the open range.
* Gupta and coauthors credit [Borg, Theorem 1.3](https://arxiv.org/pdf/1512.09108v1#page=4) for two families under weight restrictions. On the full cube, Bernoulli weights satisfy his decay condition for $0<p\le1/(t+1+u)$ with $u\ge0$ and $u>(6-t)/3$. This gives part of the star range.
* For $t=1$, [Wu and Feng](https://arxiv.org/pdf/2607.26871v1#page=4) allow coordinate biases. Their result includes the bound and equality cases for $0<p\le1/2$ on a nonempty ground set. [Chang, Liu and Liu](https://arxiv.org/pdf/2606.15618v1) prove the product bound for $m\ge2$ families through $p=(m-1)/m$ and [also treat different biases](https://arxiv.org/pdf/2607.21589v2#page=6) in this range. At half bias the two-family inequality follows directly by pairing complements and applying AM–GM.
* For fitting blocks, Lee, Siggers and Tokushige proved $r=1$ for $t\ge200$ in [Theorem 1](https://arxiv.org/pdf/1509.02249v1#page=2) and each fixed $r$ for sufficiently large $t$ in [Theorem 2](https://arxiv.org/pdf/1807.02252v4#page=2). The [single-family theorem discussed by Filmus](https://arxiv.org/pdf/1610.00756v1#page=4) uses fitting blocks. Applying it on the diagonal leaves distinct cross families untreated.

**Related Lean work.** The [metadata](formalization.yaml) pins the corresponding Wu–Feng and Chang–Liu–Liu proofs, including the fair-bias and odd-majority cases, and related single-family, weighted and endpoint results. These comparisons are based on the external source files. We did not independently build those projects or check their transitive axioms. Mathematical and formal priority remain unknown.

## Verify

The project pins Lean `v4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. From the [repository root](https://github.com/wispiANt/lean-proofs), with the check dependencies installed, run

```sh
FOLDER=lee-siggers-tokushige
(cd "$FOLDER" && lake exe cache get)
scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

The two `sorry` declarations in Challenge are independent statement slots. Solution imports only the proof library. Comparator checks the two declarations with matching names. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Origin and changes |
| --- | --- |
| `LST.lean`, `LST/*.lean` | Proofs written for this project. Ported to the Lean module system. Updated imports and conditional and order lemmas for Lean 4.35, removed a redundant simplification and made one finite embedding explicit. Basic contains both statement definitions in challenge order so that Lean generates identical auxiliary names. MainStatement and FiniteStatement re-export Basic. The two proof implementations have a `_proof` suffix. |
| `Challenge.lean`, `Solution.lean` | Independent copy of the statement definitions and two solution entry points, prepared for this project. |
| Lake and Comparator configuration | Project-specific configuration following the [repository layout](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/baranyai-general) under Apache-2.0, with library name LST and this package's targets. |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55) | Imported dependency under Apache-2.0. No vendored Mathlib files. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
