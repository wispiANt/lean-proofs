# Frucht’s cubic realization theorem

**Palomar entry kind: `formalizes`.** Every finite group is isomorphic to the
full automorphism group of a finite connected simple graph with exactly three
neighbors at each vertex. The Lean theorem `frucht_cubic` puts the graph on
`Fin n` for some `n` and allows the group to live in any universe.

## Source and proof

- R. Frucht, [*Graphs of degree three with a given abstract group*](https://doi.org/10.4153/CJM-1949-033-6),
  *Canad. J. Math.* **1** (1949), 365–378. The cases of orders one and two use the
  paper’s Figures 1 and 2. The larger-order construction is not a port of §4.
- Textbook cross-check: [Harary, *Graph Theory*, §14, pp. 168–170](https://djvu.online/file/lPZA2KxVv3wQd).
  Theorem 14.10 proves ordinary realization via a colored Cayley digraph, and
  the surrounding text records the degree-three strengthening. This proof
  uses the colored Cayley reduction with different gadgets to enforce cubicity.
- [Godsil–Royle, *Algebraic Graph Theory*, §3.7, p. 48](https://doi.org/10.1007/978-1-4613-0163-9)
  cross-checks the regular group action in the Cayley step, not cubic realization.

See [the proof outline](informal-proof.md) for the construction and how graph
symmetries are recovered from it.

## Prior formalizations

- [`znssong/Frucht`](https://github.com/znssong/Frucht) ([Apache-2.0](https://github.com/znssong/Frucht/blob/main/LICENSE)):
  ordinary Frucht realization, without cubicity.
- [`formal-papers`, `Digraph/Frucht.lean`](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Combinatorics/Digraph/Frucht.lean#L815-L841)
  ([Apache-2.0](https://github.com/google-deepmind/formal-papers/blob/main/LICENSE)):
  finite connected simple graph realization, without cubicity.
- [`formal-papers-2014`, `SpecialGraphs.lean` (arXiv:1409.4163)](https://github.com/google-deepmind/formal-papers-2014/blob/4a734ab6b32d9fc5351b262f9f455f990c89465a/arxiv/1409.4163/Papers/arxiv_1409_4163/SpecialGraphs.lean#L492-L615)
  ([Apache-2.0](https://github.com/google-deepmind/formal-papers-2014/blob/main/LICENSE)):
  a connected cubic graph with trivial automorphism group, not arbitrary finite groups.

No Lean code was copied from these developments. As checked on 2026-12-07,
[Tau Ceti’s roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/5aa9b9fd9eb5049fe4b25a9578d2946718c51a97/TauCetiRoadmap/GraphSymmetryAndCayleyGraphs/STATUS.md#L5-L30)
marks its Frucht layer untouched, and its
[cubic realization statement](https://github.com/TauCetiProject/TauCetiRoadmap/blob/5aa9b9fd9eb5049fe4b25a9578d2946718c51a97/TauCetiRoadmap/GraphSymmetryAndCayleyGraphs/Suggested.lean#L594-L601)
is a stub without a connectedness conclusion. This is a disclosure, not a
claim of priority.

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
