# The Brass number Br(3,4) is infinite

Gyivan Lopez-Campos, [*On Diameter Graphs Problems: A proof of Brass’s Conjecture*](https://arxiv.org/pdf/2611.05631v1#page=12) (arXiv v1 submitted 3 November 2026, title page dated 5 November 2026), defines the Brass number in §4, p. 12. The quotation below transcribes the mathematical notation.

> Let $S \subset \mathbb R^d$ be a finite point set. Denote by $\mathrm{Br}_S(k)$ the minimum number of points that must be removed from $S$, such that the subgraph of the diameter graph induced by the remaining points is $k$-colorable. Let $\Phi_d$ be the family of finite subsets of $\mathbb R^d$. We define the Brass number $\mathrm{Br}(k, d)$ as:
>
> $$\mathrm{Br}(k, d) := \sup_{S\in\Phi_d} \mathrm{Br}_S(k).$$

In [§4.1, p. 13](https://arxiv.org/pdf/2611.05631v1#page=13), Lopez-Campos lists $k=3$ among the unknown cases in dimension four and writes

> We believe that Br(3, 4) is not finite, although we have not found a construction that proves this fact.

[Table 1, p. 14](https://arxiv.org/pdf/2611.05631v1#page=14) already prints “∞” at $k=3,d=4$. The construction here proves the predicted value.

## What the theorem says

For every natural number $m$, there is a finite set $S$ in Euclidean four-space with positive diameter $D$ such that after deleting at most $m$ points, every three-colouring of the survivors gives two points of the same colour at distance $D$.

The theorem `Br34.brass_three_four` expresses the prediction $\mathrm{Br}(3,4) = \infty$ on p. 13 using the definition on p. 12. All original distances are bounded by $D$. Taking no deletions and a constant colouring gives equality somewhere, and positivity makes the endpoints distinct. The same argument works after each permitted deletion. In particular we test edges of the **original** diameter graph. Deleting points outside $S$ has no effect.

Thus the minimum number of deletions allowing a proper three-colouring exceeds $m$. Conversely, if the supremum of those minima is infinite, for each $m$ choose a set with minimum greater than $m$. It must have at least two points. Its diameter is positive and each proposed colouring after at most $m$ deletions fails on an original diameter edge. This gives precisely the stated witnesses.

[The proof](informal-proof.md) builds cyclic grids at several latitudes. Deletions leave a whole grid and two strips running through all grids. At opposite ends the caps force two colour sums to vanish. On the intact grid this contradicts parity.

## Prior work

Brass asked about two colours and made a conjecture for three colours in dimension three (Lopez-Campos, pp. 1–2). [Alon](https://web.math.princeton.edu/~nalon/PDFS/extremal1.pdf#page=16) proves unbounded deletion cost for two colours (§8, Theorem 8.1). Lopez-Campos proves that at most one deletion suffices for three (p. 2, Theorem 2). In four dimensions [Kupavskii](https://arxiv.org/pdf/1306.3910v2#page=7) bounds the numbers of triangles and four-vertex cliques in diameter graphs (Theorem 5, pp. 7–8). [Kupavskii and Polyanskii](https://arxiv.org/pdf/1402.3694#page=4) confirm Conjecture 6 (p. 4). In particular, two tetrahedra whose edges all attain the diameter of a common finite set in four-space share at least two vertices. This rules out packing disjoint such tetrahedra.

Zixuan He’s independent [result of 3 December 2026](https://doi.org/10.5281/zenodo.24776542) gives arbitrarily many pairwise disjoint subsets of a common unit-diameter set in dimension 4556, each with a 4556-vertex-critical diameter graph, and proves Br(4555,4556) = ∞. This refutes the general intersection assertion in Lopez-Campos, §5, Question 4 (p. 14), while leaving its four-dimensional case unresolved. The deletion result here does not decide that intersection question.

The literature searches through 16 December 2026 found no earlier or concurrent public proof of Br(3,4) = ∞, equivalent construction or prior formalisation. We make no priority claim.

## Verification

The challenge states the target with a placeholder. The solution independently proves `Br34.brass_three_four`. Its expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the formal proof and related literature.

No human mathematical review is claimed.

[Repository root](../)
