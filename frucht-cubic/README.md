# Frucht’s cubic realization theorem

**Source-based Lean proof of Frucht’s cubic existence theorem.** Every finite group is isomorphic to the
full automorphism group of a finite connected simple graph with exactly three
neighbors at each vertex. The Lean theorem `frucht_cubic` puts the graph on
`Fin n` for some `n` and allows the group to live in any universe.

## Source and proof

- R. Frucht, [*Graphs of degree three with a given abstract group*](https://doi.org/10.4153/CJM-1949-033-6),
  *Canad. J. Math.* **1**(4) (1949), 365–378. For groups of orders one and two, Lean uses
  Frucht’s Figures 1–2 and follows the short-cycle-type arguments of Theorems 2.3–2.4. For
  order three and above, the Lean proof does not port the paper’s §§3–4 construction; it
  gives a different proof of the existence conclusion of Theorem 4.1, using rings of ports
  and bridge-attached markers. Connectedness is explicit, and Frucht’s vertex-count bound
  is not formalized. Akpanya and Goertzen ([arXiv:2307.12681](https://arxiv.org/abs/2307.12681), §4) report that the paper's general construction can fail for three or more generators and give a corrected version; the Lean proof does not depend on it.
- Textbook cross-check: [Harary, *Graph Theory*, §14, pp. 168–170](https://www.routledge.com/Graph-Theory/Harary/p/book/9780201410334).
  Theorem 14.10 proves ordinary realization via a colored Cayley digraph, and
  the surrounding text records the degree-three strengthening. This proof
  uses the colored Cayley reduction with different gadgets to enforce cubicity.
- [Godsil–Royle, *Algebraic Graph Theory*, §3.7, p. 48](https://doi.org/10.1007/978-1-4613-0163-9)
  cross-checks the regular group action in the Cayley step, not cubic realization.

See [the proof outline](informal-proof.md) for the construction and how graph
symmetries are recovered from it.

## Prior formalizations

- [`znssong/Frucht`](https://github.com/znssong/Frucht/tree/19fbfac2128ebff7fd0adb7891cc82644f177cb5) ([Apache-2.0](https://github.com/znssong/Frucht/blob/main/LICENSE)):
  Shuhao Song proves realization of every group, finite or infinite, by a simple graph from choice or, alternatively, from foundation. The statement imposes no finiteness, connectedness, or degree condition on the graph.
- [`formal-papers`, `Digraph/Frucht.lean`](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Combinatorics/Digraph/Frucht.lean#L815-L878)
  ([Apache-2.0](https://github.com/google-deepmind/formal-papers/blob/main/LICENSE)):
  Every finite group is realized by a finite connected simple graph and, by converting that graph, by a finite strongly connected loopless digraph. Both witnesses can have arbitrarily many vertices; neither result asserts cubicity.
- [`formal-papers`, `SimpleGraph/Frucht.lean`](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Combinatorics/SimpleGraph/Frucht.lean#L824-L851) (Apache-2.0):
  Proves de Groot–Sabidussi for arbitrary groups and finite Frucht with a finite simple graph; both statements require a nonempty edge set but neither asserts connectedness or cubicity.
- [Atlas Lean, `Frucht.lean`](https://github.com/facebookresearch/atlas-lean/blob/14482d542faebfb4463cf0940728a804abdf67fb/MathlibExt/Combinatorics/SimpleGraph/Frucht.lean#L605-L621) ([license](https://github.com/facebookresearch/atlas-lean/blob/14482d542faebfb4463cf0940728a804abdf67fb/LICENSE): Apache-2.0
  text with a separate ML-use notice): ordinary finite simple graph realization, without a
  connectedness or cubicity conclusion. [`math-proof/lemma`](https://github.com/math-proof/lemma/blob/80cf912b584bae3295fbaf048e5da0a7931cab96/Lemma/Finset/SimpleGraph/Frucht.lean#L36-L57) credits and
  reworks the Atlas proof; it is not a second independent result.
- [`trureturing`, `Subdivision.lean`](https://github.com/the-omega-institute/trureturing/blob/131bffa85f7409708215064b652bafc68b95fcdb/D5/S3/FiniteGroups/CayleyDigraph/Subdivision.lean) (Apache-2.0):
  realization by a finite strongly connected subdivided Cayley digraph, not by a cubic
  undirected graph.
- [`formal-papers-2014`, `SpecialGraphs.lean` (arXiv:1409.4163)](https://github.com/google-deepmind/formal-papers-2014/blob/4a734ab6b32d9fc5351b262f9f455f990c89465a/arxiv/1409.4163/Papers/arxiv_1409_4163/SpecialGraphs.lean#L492-L615)
  ([Apache-2.0](https://github.com/google-deepmind/formal-papers-2014/blob/main/LICENSE)):
  this formalization of Johan Kok’s arXiv:1409.4163 (source paper CC BY 3.0, per the Lean file header) proves connectedness, cubicity and trivial
  automorphism group for the same 12-vertex graph as Frucht’s Figure 1, under a relabeling; it
  does not treat arbitrary finite groups.

No Lean code was copied from these developments. The
[August 2026 Mathlib-fork proposal](https://github.com/SnirBroshi/mathlib4/issues/108) and the
[Tau Ceti roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/5aa9b9fd9eb5049fe4b25a9578d2946718c51a97/TauCetiRoadmap/GraphSymmetryAndCayleyGraphs/Suggested.lean#L594-L601) state the cubic target without connectedness but do
not prove it; Tau Ceti’s [status file](https://github.com/TauCetiProject/TauCetiRoadmap/blob/5aa9b9fd9eb5049fe4b25a9578d2946718c51a97/TauCetiRoadmap/GraphSymmetryAndCayleyGraphs/STATUS.md#L1-L30) marks the layer untouched as of
its December 4 snapshot. Tau Ceti’s Apache-2.0 roadmap also [sketches cubic gadgets that encode arc color and direction](https://github.com/TauCetiProject/TauCetiRoadmap/blob/5aa9b9fd9eb5049fe4b25a9578d2946718c51a97/TauCetiRoadmap/GraphSymmetryAndCayleyGraphs/README.md#L816-L831). We found no earlier formal proof of the full connected cubic
statement in our December 7 search; this is a disclosure, not a claim of priority.

## Build and check

```sh
lake exe cache get
lake build
```

`Challenge.lean` is the Comparator challenge and imports only Mathlib. It
contains the sole placeholder. `Solution.lean` proves the same declaration
using `Frucht/`; it does not import the challenge. From the containing
repository, run `bash scripts/verify-comparator.sh frucht-cubic` to check with
Lean and the bundled NanoDa and con-ron kernels. The package pins Lean and
Mathlib at `v4.35.0-rc2`.

Author and maintainer: `wispiANt`. See [formalization.yaml](formalization.yaml)
for the role of AI assistance. License: [Apache-2.0](../LICENSE).

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the source proof, the Lean statement and its independence from the Challenge stub.

No human mathematical review is claimed.

[Repository root](../)
