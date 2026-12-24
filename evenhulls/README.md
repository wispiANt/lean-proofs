# Maximum hull area of connected regular even polygons

Fix an even number of sides $k=2m≥8$ and a positive number of cells $n$. Consider congruent regular $k$-gons in the plane with disjoint interiors. Any cell must be reachable from any other by crossing shared full edges. Boundary contacts are allowed. The area of the convex hull of the union, divided by the area of a cell, has the following maximum.

Put $s=n-1$ and $α=π/(2m)$. Scale the cells to apothem $1/2$, so adjacent centers are one unit apart. Then $R=1/(2\cos α)$ is the circumradius and $A=m\tan(α)/2$ the area of a cell. Kurz uses side length one. The area ratio is invariant under scaling. Take $B=R$ for odd $m$ and $B=1/2$ for even $m$. Then the answer is

$$
1+\frac{Bs+\displaystyle\max_{\sum_i c_i=s}
\left(\tfrac14\sum_{i,j}c_i c_j |\sin((j-i)π/m)|
+ R\sum_i c_i\sin((2i+1)α)\right)}{A}.
$$

The indices are $0,\ldots,m-1$. Each count is a nonnegative integer. One can attain the maximum by sorting the steps of a maximizing count vector. This includes the empty walk for one cell. The theorem leaves odd polygons and the classification of maximizers outside its scope.

## Sources and scope

### Who posed the question?

[Károly Bezdek, Peter Braß and Heiko Harborth (1994), p. 42 after Fig. 6](https://eudml.org/doc/232207) ask for the maximum hull area of connected edge-to-edge packings of congruent regular polygons. [Sascha Kurz's 2004 thesis, Chapter 5](https://arxiv.org/pdf/2612.18485v1#page=27) repeats the question and suggests a semicircular shape for extremizers. [Matthias Koch and Sascha Kurz, Section 4](https://arxiv.org/pdf/math/0605144v1#page=8) restate the question beyond squares. [Kurz, Section II.11, problem 3](https://arxiv.org/pdf/2612.18485v1#page=127) asks for the exact maximum outside $k=3,4,6$ and for the leading coefficient for odd $k$. This theorem answers the exact question for even $k≥8$.

### Prior mathematical results

[Kurz, Section II.9](https://arxiv.org/pdf/2612.18485v1#page=113) gives the even leading coefficient, the spectral calculation and a balanced path along half a polygon. We use the center directions and adapt the path construction. The proof optimizes arbitrary integer counts and controls the linear width term at every size.

[Michele Gori, Theorem 1.4](https://doi.org/10.68381/jca14005) bounds the hull area of connected segments. Kurz applies this bound to a tree of centers on p. 111. For the separate hexagon problem, [Pragyaan Gaur, Lemmas 4–8, pp. 3–5](https://arxiv.org/pdf/2609.30310v2#page=3) gives related area, width and tree arguments. The tree area bound is the first Lemma 7 on p. 4.

For the separate odd question, Shishir Pai’s [*Sharp asymptotic hull area for odd-sided regular polygons*](https://media.shishirpai.com/math/odd-polygon-hulls/a740afa258278064.pdf), Theorem 1, gives the leading coefficient with an error of order $n$ for each fixed odd $k≥5$. This research note credits Astra 6.3 for proofs and formalization.

### Related formal work

See [Polyhex.kurz_conjecture_sharp](https://github.com/pragyaangaur/Polyhex-Hull/blob/d3fa0287ad18bf435e3b16b779e16cedeca21476/PolyhexHull/Main.lean#L213) for a formal upper bound in axial coordinates.

## Formal statement

[Challenge.lean](Challenge.lean) allows arbitrary centers, angles and a common positive circumradius. A cell is the real convex hull of its cyclic vertices. Equality of unordered endpoint pairs identifies full sides. Connectivity is the reflexive transitive closure of side sharing. The objective uses planar Lebesgue measure on the product of two real lines. In [Solution.lean](Solution.lean), `EvenHulls.maximum` gives both an attained maximum of the count score and an attained maximum of the area ratios. See the [proof guide](informal-proof.md).

## Verify

Use Lean `leanprover/lean4:v4.36.0` and [mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run in this folder

```sh
lake exe cache get
lake build
```

With this folder installed as `evenhulls`, run the following from the [repository root](https://github.com/wispiANt/lean-proofs).

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb evenhulls/formalization.yaml
python3 -I scripts/axiom-probe.py evenhulls
bash scripts/verify-comparator.sh evenhulls
```

Only the designated Challenge theorem has a placeholder. The solution imports its own copy of the definitions. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Origin and use |
| --- | --- |
| Lean modules and proof guide | Written for this result. No external proof code was vendored or adapted. The mathematical sources are listed above. |
| Numerical witnesses and tables in the Lean modules | Generated for this problem from candidate grid directions and rational trigonometric bounds. The proofs check the witnesses and the case splits in Lean. |
| Toolchain, Lake configuration, dependency manifest and comparator configuration | Project configuration with external dependencies on Lean and mathlib. The root Apache-2.0 licence applies. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
