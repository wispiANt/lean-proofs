# Maximum hull area of connected regular polygons

For every $k\ge 5$ except $6$ and every $n\ge 1$, **an ordered chain attains the largest convex hull area** among edge-connected packings of $n$ congruent regular $k$-gons. The result reduces optimization over all planar placements to a finite list of direction sequences. For one cell the answer is 1. A branch can occur in an optimal packing, as [Kurz, p. 113](https://arxiv.org/pdf/2612.18485v1#page=117) illustrates for four octagons. We do not classify all maximizers.

## What to maximize

Measure area in units of one cell. The common circumradius may be any positive real number. Centers and angles are arbitrary, interiors must be pairwise disjoint, and any two cells must be linked by a chain of full shared sides. A shared side means equality of the unordered pairs of endpoints. Other boundary contacts are allowed. The objective is planar Lebesgue measure of the convex hull of the union, divided by the area of one cell.

Write $t=\pi/k$. Start with a cell of apothem $1/2$ centered at the origin with its first vertex at angle $t$. At each step, turn the current cell through $\pi$ about the midpoint of a side to place its successor. The centers are one unit apart. Index steps from zero and write their directions as $h_i t$. To get the finite list, keep exactly those sequences of $n-1$ integers satisfying all of the following.

* The first entry is zero if there is one.
* Each $h_i$ lies between $-1$ and $k$ inclusive and has the parity of $ik$.
* For every $i<j$, we have $h_i\le h_j+1$.
* The resulting cells have pairwise disjoint interiors.

For even $k$ the steps are therefore weakly increasing in angle. For odd $k$ their indices alternate in parity and a drop by one is possible.

## The five results

See [the definitions](PolygonHulls/Statement.lean), [the theorem statements and proofs](Solution.lean) and [the proof guide](informal-proof.md). In the following table $A=k\tan(t)/4$ is the area of a cell at the chosen scale, $R=1/(2\cos t)$ is its circumradius and $M_k(n)$ is the maximum area ratio.

| Declaration in `PolygonHulls` | Meaning |
| --- | --- |
| `maximum` | For the stated $k,n$, the areas on the list and the areas of all packings have the same greatest element. Both maxima are attained. |
| `words_finite` | The set of ordered word values is finite for every natural $k$ and every natural step count. This supports the finite optimization. |
| `even_maximum` | For $k=2m\ge8$ and $n\ge1$, maximize `score` over $m$ nonnegative integer counts summing to $n-1$. With optimum $q$ and $B=R$ for odd $m$, $B=1/2$ for even $m$, the answer is $1+(B(n-1)+q)/A$. |
| `odd_maximum` | For odd $k\ge5$ and $n\ge2$, maximize `pathScore` over words with two endpoint directions satisfying `Based`. The answer is $q/(2A)$ for the greatest score $q$. These auxiliary words have their own constraints, distinct from the list above. |
| `odd_leading` | For each fixed odd $k\ge5$, a constant $B_k$ bounds the absolute difference between $M_k(n)$ and $\alpha_k n^2$ by $B_k n$ for every $n\ge1$. |

$$
\alpha_k=\frac{\cos^3(\pi/(2k))}{k^2\sin(\pi/(2k))\tan(\pi/k)}.
$$

## Question and prior work

[Károly Bezdek, Peter Braß and Heiko Harborth, p. 42 after Figure 6](https://eudml.org/doc/232207) posed the general polygon question. [Matthias Koch and Sascha Kurz, §4](https://arxiv.org/pdf/math/0605144v1#page=8) also asked it. [Kurz, §II.11, Problem 3, p. 123](https://arxiv.org/pdf/2612.18485v1#page=127) asks for the exact maximum outside $k=3,4,6$ and the odd leading coefficient. We give a finite optimization for the former and the coefficient above for the latter.

[Kurz, §II.9](https://arxiv.org/pdf/2612.18485v1#page=113) gives the even leading coefficient and a half-boundary construction. We adapt the step directions and construction. [Michele Gori, Theorem 1.4](https://doi.org/10.68381/jca14005) bounds the hull area of connected segments. [Pragyaan Gaur's polyhex paper](https://arxiv.org/pdf/2609.30310v2#page=3) treats the excluded hexagonal case.

[Shishir Pai, Theorem 1](https://media.shishirpai.com/math/odd-polygon-hulls/a740afa258278064.pdf) gives the odd leading coefficient with linear error and credits Astra 6.3 for proofs and formalization. We use ideas from the sine kernel and the contact-midpoint construction.

[Pragyaan Gaur's preprints](https://github.com/pragyaangaur/discrete-geometry/blob/feb444a97a2ddd0536090360d755516b466b6631/PAPERS.md) overlap substantially with the results here. Paper 003 gives the odd leading coefficient. Paper 035 states the even optimum and classifies equality. Papers 036, 042, 051 and 073–076 address odd polygons in several ranges. [Paper 078, Theorem 1](https://github.com/pragyaangaur/discrete-geometry/blob/feb444a97a2ddd0536090360d755516b466b6631/preprints/all-size-polygon-hulls/paper.pdf) claims an algorithm at all sizes, including exhaustive search in a bounded range. We use ideas from Gaur on labels, transfer of weights, projection, the triangle estimate (Paper 035, Lemma 4), step directions and contacts. The present theorem specifies an attaining ordered chain for every admissible size. Mathematical priority is unsettled.

### Related Lean results

* [EvenHulls.maximum](https://github.com/wispiANt/lean-proofs/blob/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/evenhulls/Solution.lean) gives the even count formula used here.
* [Pai's OddHulls.asymptotic](https://github.com/mgpai22/math/blob/40c37a767bab3f1a36f25b36ead0f77a0d3d386a/odd-polygon-hulls/results/odd-polygon-hulls/lean/OddHulls.lean#L59) and [Gaur's DiscreteGeometry.Regular.odd_polygon](https://github.com/pragyaangaur/discrete-geometry-palomar/tree/53d39697cae9dd2262eeeb4957e6718e16906f4c) give odd asymptotic bounds in their respective models. Gaur's result is in `Item15Regular.lean`, line 297, PALOMAR-2026-12-19-000217.
* [Polyhex.kurz_conjecture_sharp](https://github.com/pragyaangaur/Polyhex-Hull/blob/d3fa0287ad18bf435e3b16b779e16cedeca21476/PolyhexHull/Main.lean#L213) gives a hexagonal upper bound in axial coordinates.

## Verify

Use Lean `leanprover/lean4:v4.36.0` and [mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In this folder run

```sh
lake exe cache get
lake build
```

With this folder installed as `polygonhulls`, run these checks from the [repository root](https://github.com/wispiANt/lean-proofs).

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb polygonhulls/formalization.yaml
python3 -I scripts/axiom-probe.py polygonhulls
bash scripts/verify-comparator.sh polygonhulls
```

The five theorem placeholders in [Challenge.lean](Challenge.lean) are intentional. The solution uses its own copy of the definitions. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Origin and use |
| --- | --- |
| `EvenHulls.lean`, `EvenHulls/` | Reused from [our Apache-2.0 even library](https://github.com/wispiANt/lean-proofs/tree/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/evenhulls). Only the imported modules are included. |
| `Chains/`, `OddHulls/`, `Kernel/` | Written for the odd case. `Chains/Plane.lean` adapts turn identities from `EvenHulls/CutsFan.lean`. The odd argument reuses normalization, cuts, area and trigonometric bounds from the even proof. No proof code was taken from Pai or Gaur. |
| Finite certificates | Project-generated witnesses and rational bounds are checked in Lean. The pentagon star comparison for all $n\ge 15$ uses the integer rows in `OddHulls/D/Rows.lean`. The lists in `Kernel/StarCheck.lean`, generated by `python3 -B data.py 16 15 24` with 16 intervals and sizes 15 through 24, support a separate check that the main theorems do not use. Generators are unnecessary for verification. |
| `PolygonHulls/`, `Challenge.lean`, `Solution.lean`, configuration and guide | Written for this result. The package assembler takes the two parity proofs, chain and certificate libraries, common definitions and five theorems as inputs. The project uses Lean and mathlib under the repository's Apache-2.0 project license. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.6 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

These reviews followed development checks. Later edits clarified Lean comments, the proof guide and attribution. The theorem statements, definitions, proofs and build configuration are unchanged. No human review is claimed.
