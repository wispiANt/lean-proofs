# Asymptotic packing of transitive triples in tournaments

Every sufficiently large tournament admits a set of transitive triples covering almost all its arcs. More precisely, for every real ε > 0 there is a natural number n₀ such that every tournament on n ≥ n₀ vertices contains at least n²/6 − εn² pairwise arc-disjoint transitive triples.

[Solution.lean](Solution.lean) proves `TT3Asymptotic.asymptotic_tt3_packing`. The [challenge](Challenge.lean) specifies an actual finite set of triples. Each triple has arcs a → b, b → c and a → c. Two triples may share a vertex. Each uses three arcs, so the n(n−1)/2 available arcs make the leading coefficient 1/6 sharp.

## Scope and prior work

[Raphael Yuster](https://arxiv.org/pdf/math/0304180v1) conjectured that the minimum of the maximum packing sizes is exactly ⌈n(n−3)/6⌉ (Conjecture 1.1, p. 1). Section 4, p. 5 gives an upper bound and singles out almost-complete coverage. An εn² error can exceed the conjectured linear correction for any fixed ε > 0.

The [fractional TT3 note](https://github.com/wispiANt/lean-proofs/blob/039ba519016c5d91458f713f4d74db047ec38ee1/fractional-tt3-packing/README.md) already deduced this asymptotic result on paper from the fractional bound and [Nutov and Yuster’s transfer theorem](https://math.haifa.ac.il/raphy/papers/dicycle.pdf) (Theorem 1.2, p. 3). For a fixed pattern, the fractional and integral optima differ by o(n²) uniformly over orientations. For transitive triples this absorbs the linear correction in the fractional bound. [Scott Schubr, third edition](https://zenodo.org/records/25322984), p. 2, equation (3), also records that deduction. On the same page Schubr credits Yuster with the finite cases through eight, Daniel Kirtchakov with orders nine and ten, and Zeng with order eleven. Those computations are outside this proof.

[Kabiya and Yuster](https://math.haifa.ac.il/raphy/papers/tt3.pdf) proved a lower bound with coefficient 41/300 (Theorem 1.2, p. 2). Their use of fractional packings on small subtournaments provides context for the averaging step.

The earlier Lean theorem produces real weights. Here Lean passes to an integral packing by averaging over maps and applying Juan Pablo Traverso Gianini’s weighted hypergraph rounding lemma. See the [proof](informal-proof.md). The novelty of the formalization is unknown.

## Provenance

| Package files | Source and changes |
| --- | --- |
| Challenge, Solution and TT3Asymptotic/ | Statement, tournament encoding, averaging and integral rounding argument for this project, using the fractional project's conventions. |
| FracTT3/Basic.lean | [wispiANt, fractional TT3](https://github.com/wispiANt/lean-proofs/blob/ad5fad1b7f33224c5897035505a39771da4c5588/fractional-tt3-packing/FracTT3/Basic.lean), Apache-2.0, unchanged. The earlier project also credits Claude Fable 5.2. |
| LeanPool/AsymptoticTrianglePacking/Internal/ | [Traverso Gianini’s standalone distribution](https://github.com/jtraverso/asymptotic-triangle-packing/tree/760e503972aad8ca9da7904ce72e5cce405f5991/LeanPool/AsymptoticTrianglePacking/Internal), Apache-2.0. Only WeightedBoundedEdges and its transitive local imports, 26 files unchanged. Some upstream comments mention declarations outside this subset. The proof uses none of those declarations. |
| Same 26 files | [Lean Pool](https://github.com/LeanPool/lean-pool/tree/26ce45d3871e5560a8baffa4d49a8942b1d20a24/LeanPool/AsymptoticTrianglePacking), Apache-2.0. The standalone version changes the author lines. [NOTICE](NOTICE) preserves the original credits and applicable project entry. [LICENSE](LICENSE) matches the repository license. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

## Verify

Use Lean `v4.35.0-rc3` and Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e` from [lake-manifest.json](lake-manifest.json). Run these commands from the [repository root](https://github.com/wispiANt/lean-proofs) with PyYAML and bubblewrap installed.

```sh
folder=asymptotic-tt3-packing
(cd "$folder" && lake exe cache get)
scripts/check-challenge.sh "$folder"
(cd "$folder" && lake build)
python3 -I scripts/axiom-probe.py "$folder"
scripts/verify-comparator.sh "$folder"
```

Only Challenge contains an intentional proof hole. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
