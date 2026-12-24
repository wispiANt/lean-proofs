# Bünger’s row-norm conjecture and the equality case

Siegfried M. Rump, [*A 100 € Problem*, p. 1](https://www.tuhh.de/ti3/rump/100EuroProblem.pdf#page=1) (PDF metadata dated 9 September 2026), attributes Conjecture 2 to Florian Bünger. With mathematical typography transcribed, the statement reads

> Denote the $i$-th row of $A$ by $r_i$. Dr. Florian Bünger proposed the following stronger formulation:
>
> Conjecture 2: $A \in \mathbb R^{n\times n}$, $n\ge 2$ and $\|r_i\|_2\ge\sqrt{n-1}$ for all $i\in\{1,\ldots,n\}\Rightarrow \exists\, 0\ne x\in\mathbb R^n:\ |Ax|\ge |x|$.

Absolute values and inequalities are coordinatewise.

## Prior work and prize

Rump reports that he accepted an AI-assisted solution of Conjecture 2 from an unnamed submitter on 6 August 2026 and awarded €100. His notice gives neither the solution nor any indication of whether it was a proof or a counterexample. The submission appears to be unpublished as of 16 December 2026. We developed this proof independently and make no priority claim.

Rump’s first conjecture, on absolute row sums, assumes $|A|e=ne$, where $e$ is the all-ones vector. For $n\ge2$, Cauchy–Schwarz then gives $\|r_i\|_2\ge\sqrt n>\sqrt{n-1}$, so Conjecture 2 implies the row-sum conjecture in that range. For $n=1$ the row-sum condition forces $|A_{11}|=1$.

[Teng Zhang, arXiv:2603.07423v2](https://arxiv.org/pdf/2603.07423v2#page=4), pp. 4–5, labels the row-sum problem 1.1 and Bünger’s problem 1.2. For 1.2 he also refers to Conjecture 27 of Florian Bünger and Alberto Seeger, [*On sign-real spectral radii and sign-real expansive matrices*](https://doi.org/10.1016/j.laa.2023.10.010), Linear Algebra and its Applications **680** (2024), 293–324 (Zhang, ref. 8, p. 28).

Zhang proves the row-sum conjecture even for $|A|e\ge ne$ (Corollary 1.5, p. 6). Under Bünger’s hypothesis he obtains $|Ax|\ge\sqrt{n-1}\sin(\pi/(2n))e$ for a unit vector $x$, hence $|Ax|\ge\sqrt{n-1}\sin(\pi/(2n))|x|$ (Theorem 1.8, pp. 6–7). He also proves a complex analogue and a real sufficient condition involving arctangents that settles $n=2$ (Theorems 1.10–1.11, p. 7). His real Conjecture 1.13 (p. 8), stronger for $n\ge3$, lies outside our claim. We use none of these results in the proof.

## Results

* `Bunger.conjecture_two` proves the quoted statement. Rows are indexed by `Fin n` and their Euclidean lengths are written as square roots of sums of squares.
* `Bunger.strict_failure` classifies failures of strict expansion under the same row bound for $n\ge3$. Rump (pp. 1–2) already gives the staircase matrix with zero diagonal, ones above and minus ones below as his sharpness example. Every row has norm $\sqrt{n-1}$. For the absence of strict expansion he cites Lemma 5.7 of his [*Theorems of Perron–Frobenius type for matrices without sign restrictions*](https://doi.org/10.1016/s0024-3795(96)00522-8), Linear Algebra and its Applications **266** (1997), 1–42 ([author PDF, p. 29](https://www.tuhh.de/ti3/paper/rump/Ru97.pdf#page=29)). We prove the converse here. Every such obstruction reduces to this matrix by independent row and column sign changes and a common permutation of both indices.

The [proof](informal-proof.md) derives a weighted row estimate and follows its equality conditions.

| Files | Source and license | Use |
|---|---|---|
| `FixedPoint/Brouwer/` and `FixedPoint/Common/` | [The-Anh Vu-Le, lean4-fixed-point](https://github.com/vltanh/lean4-fixed-point/tree/5f650f00b1db63837a452696331a98ca886b94a8), [Apache-2.0](LICENSE) | Eight modules included unchanged. `Bunger/Equilibrium.lean` uses `Brouwer.exists_fixedPoint`. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

[Repository root](../)
