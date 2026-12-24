# Clique-intersecting uniform hypergraphs

Fix integers $t\ge4096$, $3\le k\le t-2$ and $n\ge t$. A graph here is a set of $k$-subsets of the labelled vertex set $[n]$. Suppose every two members of a family $F$, including a member paired with itself, share all $k$-subsets of some $t$-set. The witness may depend on the pair.

**Clique.sharp** proves the following bound simultaneously for every uniformity in this range, so $k$ can grow with $t$.
$$
|F|\le 2^{\binom nk-\binom tk}.
$$
Equality holds exactly when one fixed $t$-set works and $F$ contains **every** graph through that clique. This construction fixes $\binom tk$ edges and leaves all others free. When $n=t$ it consists of the complete graph alone.

**Clique.eventual** gives the bound for each fixed $k\ge3$ with threshold $\max(4096,k+2)$, uniformly for all $n\ge t$. Neither result covers $t<4096$ or $k=t-1$, and neither asserts stability.

## Questions and method

* Yijia Fang and Hao Huang ask in [Question 7.2, p. 22](https://arxiv.org/pdf/2611.27793v1#page=22) whether their method gives the bound for fixed $k$ and sufficiently large $t>k$. The preceding paragraph discusses $k\ge3$. Their Theorem 1.2 already treats the graph case $k=2$ for large $t$, which we omit. We adapt their graph method in §§2–5, including the Fourier bound and minimal-member argument, projection, interpolation nodes and coloring transfer. The [proof](informal-proof.md) explains how higher uniformity changes the overlap estimate and the probability that every edge disappears.
* Shu Ge poses [Conjecture 1.3, pp. 1–2](https://math.mit.edu/documents/spur/2022Ge.pdf#page=1). In this range we obtain its size and equality conclusions, interpreting a maximizing umvirate as the full family. Ge's project was suggested by Yufei Zhao and mentored by Nitya Mani. The stability assertion remains outside our scope.
* Earlier graph results include the triangle case via the odd-cycle theorem of [Ellis, Filmus and Friedgut, Theorem 1.4](https://arxiv.org/abs/1010.4909) and the cross-intersection result for triangles and four-cliques of [Berger and Zhao, Theorem 1.5](https://arxiv.org/abs/2103.12671). Berger and Zhao attribute the tetrahedron question in Problem 6.1 to Ellis, Filmus and Friedgut.
* Nitya Mani and Owen Jianwen Zhang ask the triple-system question in [Question 1.6 and prove the tetrahedron case in Theorem 1.7](https://math.mit.edu/research/highschool/primes/materials/2024/Mani-Zhang.pdf#page=3). Elias Badalov gives a [bounded five-clique result](https://eliasbadalov.github.io/five-clique-intersecting-triple-systems.pdf) for triples on five through thirteen vertices, requiring intersection only for distinct pairs. His [Lean archive](https://ndownloader.figshare.com/files/72137545) contains FiveClique.finite_intersecting_bound.

## Provenance

| Files | Origin and changes |
| --- | --- |
| Challenge.lean, Solution.lean, Clique/*.lean | Written for this project under Apache-2.0. The definitions in Clique/Defs.lean reproduce the challenge definitions. No external proof code was copied. |
| Lake and comparator configuration | Standard Lake package and comparator settings for the two targets. The manifest pins the dependencies. |
| LICENSE | Copy of the repository's Apache-2.0 license. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

## Verify

Use Lean v4.36.0 and [mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). With PyYAML and Bubblewrap available, run from the [repository root](https://github.com/wispiANt/lean-proofs)

```sh
python3 -I scripts/check-lean-sources.py
(cd cliqueintersecting && lake exe cache get && lake build)
python3 -I scripts/axiom-probe.py cliqueintersecting
bash scripts/verify-comparator.sh cliqueintersecting
```

Only the two designated theorems in Challenge.lean have proof holes.
