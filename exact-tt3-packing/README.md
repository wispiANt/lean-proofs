# Exact packing of transitive triples in large tournaments

Let p(T) be the largest number of arc-disjoint transitive triples in a tournament T. For all sufficiently large n,

$$\min_{|V(T)|=n}p(T)=\left\lceil\frac{n(n-3)}6\right\rceil.$$

Raphael Yuster asked for this equality at every order in [Conjecture 1.1, p. 1](https://arxiv.org/pdf/math/0304180v1). The threshold here is existential. This gives a partial answer to the original question. Priority of the additional results is unsettled.

## Statement and proof

[Challenge.lean](Challenge.lean) states both directions directly. Every tournament above the threshold admits a packing of the stated size or larger. At each such order some tournament has no larger packing. A packing is a set of transitive triples, each a three-vertex set. Sharing an arc is equivalent to sharing two vertices.

[Solution.lean](Solution.lean) proves the comparator target `LargeN.yuster_exact`. The [proof outline](informal-proof.md) follows the Lean argument. Supporting results include the following.

* [Yuster's example](LargeN/Sharp.lean) gives the matching upper bound at every order.
* [The far case](LargeN/Theorem21.lean) leaves at most n/2 + εn arcs uncovered, for any fixed positive ε and sufficiently large n, when every balanced three-class partition has at least δn² backward cross arcs for fixed positive δ.
* [Equality cases](LargeN/Extremal.lean) characterize all minimizing tournaments for sufficiently large n. The three class sizes differ by at most one, the cross arcs point cyclically, and the internal tournaments are arbitrary. This characterization and the far case extend the original question.

## Related results

The fractional and asymptotic results linked in [the metadata](formalization.yaml) leave open the exact integral lower bound. Theorem 1 of an [informal special-case argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_opg/minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament/output.md) gives a construction attaining the bound on balanced cyclic blow-ups. The characterization here also excludes every other tournament for sufficiently large orders. That argument uses edge colourings. Here attainment follows from the universal lower bound and the internal pair count.

## Verify

Use Lean and Lake v4.35.0-rc3 with Mathlib commit `c55e6e786f49471c72fbddbec5415808896aec1e`. From the [repository root](https://github.com/wispiANt/lean-proofs), run the following in a Linux environment with Python 3, PyYAML, Ruby and bubblewrap.

```sh
ruby scripts/validate-formalization.rb exact-tt3-packing/formalization.yaml
python3 -I scripts/check-lean-sources.py
(cd exact-tt3-packing && lake exe cache get)
scripts/check-challenge.sh exact-tt3-packing
(cd exact-tt3-packing && lake build)
python3 -I scripts/axiom-probe.py exact-tt3-packing
scripts/verify-comparator.sh exact-tt3-packing
```

The deliberate placeholder belongs only to the isolated Challenge. The solution has its own definitions and imports no Challenge module.

## Provenance

| Files or import | Source and credit | Use |
|---|---|---|
| Challenge.lean, Solution.lean, LargeN/ | wispiANt, Apache-2.0 under the [repository licence](../LICENSE) | Project proof. The construction in Sharp.lean implements Yuster §4, p. 5. The [author manuscript](https://math.haifa.ac.il/raphy/papers/tt3tour.pdf), §4, p. 6, gives the missing direction 2 to 3 explicitly. |
| RequestProject.TypedTriangle, RequestProject.Pseudorandom and PartitionedTriangleAbsorption | Juan Pablo Traverso Gianini, [physical-typed-absorption](https://github.com/jtraverso/physical-typed-absorption/tree/9d36e80d75d81d9eabbfacd370dc4394b54e3d52), Apache-2.0 | Unmodified Git dependency. Theorem T from [Triangle decompositions III](https://github.com/jtraverso/nash-williams-triangle-decompositions-release/blob/b92047a1932c21cdbaac11b090b9c858309ec0fb/preprints/PAPER_III/01_manuscript/PAPER_III_preprint_v1.0_en.md) and the formalization of [Ehard, Glock and Joos, Theorem 1.2](https://arxiv.org/abs/1907.09946v1). |
| CDRBicolour.Absorption and its imports | Juan Pablo Traverso Gianini, [cdr-palomar-kernel](https://github.com/jtraverso/cdr-palomar-kernel/tree/5d1e6fe301e5fc01c92f6145aa34fddfe9c2bd10), Apache-2.0 | Unmodified Git dependency for the right inverse, physicality and hinges. Six nested Lake requirements are pinned to their original subdirectories at this same revision. |
| LeanPool.Vizing via CDRBicolour | [Lean Pool contributors](https://github.com/LeanPool/lean-pool/tree/56396d995c038fef7bc1f4bca1ea3bbfb8cde56e/LeanPool/Vizing), Apache-2.0 | Juan Pablo Traverso Gianini’s Equitable.lean in CDR matches the linked Lean Pool revision byte for byte. Attribution, licensing and file hashes are recorded in [CDR provenance](https://github.com/jtraverso/cdr-palomar-kernel/blob/5d1e6fe301e5fc01c92f6145aa34fddfe9c2bd10/PROVENANCE.md). |

The external proofs compile from pinned source. Their licences and notices remain in those repositories. See [formalization.yaml](formalization.yaml) for the related fractional and asymptotic integral results.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
