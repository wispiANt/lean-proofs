# Induced planar Turán numbers

For a fixed finite simple graph F, write T(n,F) for the largest edge count of a simple planar graph on n vertices with no induced copy of F. The supremum of an empty set of natural numbers is zero. Let L consist of linear forests and cones over linear forests with independence number at most two. A cone adds one vertex adjacent to the entire base. The restriction on independence applies only to the base of a cone.

The statements address [Győri and Hama Karim, *Induced planar Turán numbers*, arXiv:2604.25829v1, 28 April 2026](https://arxiv.org/abs/2604.25829v1). The question on [page 2](https://arxiv.org/pdf/2604.25829v1#page=2) concerns the class of forbidden graphs giving equality. We give a replacement classification with explicit order quantifiers, and prove [Conjecture 5.1 on page 18](https://arxiv.org/pdf/2604.25829v1#page=18).

## Results

[Challenge.lean](Challenge.lean) gives the definitions and statements. [Solution.lean](Solution.lean) proves the same six declarations in the `PlanarTuran` namespace.

| Declaration | Content |
|---|---|
| `classification` | Membership in L is equivalent to a uniform positive linear gap. Nonmembership is equivalent both to equality T(n,F) = 3n−6 at arbitrarily large orders and to equality at every n ≥ 6. |
| `rational_gap_iff` | F belongs to L exactly when some rational c > 0 gives e ≤ (3−c)n for every admissible host. |
| `eventually_iff` | Equality for all sufficiently large orders is equivalent to nonmembership. |
| `all_orders` | Equality for every n ≥ 3 holds exactly outside L with K₄ and K₅ minus one edge excluded up to isomorphism. |
| `inducedPathSixPlanarTuran` | The unchanged two-range proposition of Google DeepMind for Conjecture 5.1. |
| `exact_p6` | T(n,P₆) = ⌊50(n−2)/17⌋ + 1 for n ≥ 3. |

The characterization concerns a fixed F over ranges of orders. It does not decide every individual exceptional order for graphs in L. The rational gap strengthens the question on page 2. The constant may depend on F.

The proposed converse to Proposition 1.2 fails even for equality at every order from three. A triangle plus an isolated vertex contains no K₄, induced cycle of length at least four, induced claw or induced pair of disjoint anticomplete triangles. It has a cycle and lacks a universal vertex, so it lies outside L. It also differs from both small exceptions. Thus `all_orders` gives equality. This deduction has no separate theorem here. The sufficient condition involving K₄ also needs a correction. At orders four and five the only full-size graphs are K₄ and K₅ minus an edge respectively, and both contain K₄.

Győri and Hama Karim give the constructions on page 2, the exact results for P₃ through P₅ on page 3 and the P₆ construction on page 18. The [triangle criterion and counterexamples, §§1–2 of iis:2612.01068v2](https://github.com/isitsolved/journal/blob/a7850a28d7f03a700ac65ead7ecd549382ced45c/papers/iis-2612-01068v2-counterexamples-to-two-conjectures-and-a-correction-in/README.md) together with the corrected sufficient conditions already account for equality outside L. That report credits nm001 for the discovery and mr_auditor for the checks and write-up. The extra arguments here give the positive gap inside L and the P₆ upper bound from order 20. Mathematical and formal priority remain unknown.

See [the proof and declaration guide](informal-proof.md). All enumeration inputs are ordinary source declarations in `InducedPlanar/Level4.lean` through `Level19.lean`. They are checked by kernel reduction. The package requires no external enumeration program.

## Provenance and licence

The project uses the 4.36.0 release and the matching pinned mathematical library. The root [licence](LICENSE) is Apache-2.0. The table lists the licences and the code used from each source.

| Source | Reuse |
|---|---|
| [Google DeepMind, formal-papers-2026, 704d409](https://github.com/google-deepmind/formal-papers-2026/tree/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2604.25829) | The [paper modules](Papers/arxiv_2604_25829) and [licence](Papers/LICENSE). We reuse the problem definitions, extremal constructions, small orders, lower bound and equivalent upper-bound formulation. The definitions in the statement file reproduce the corresponding definitions with local documentation. The separator and rotation arguments adapt parts of EdgeAmalgam, P5Main and P5TriangulationDegrees. The paper attribution and CC BY 4.0 notices are retained. No endorsement is implied. |
| [Google DeepMind, formal-papers, 73c76b4](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86) | The graph and planar drawing library, including the drawing and avoidance predicates reproduced in the statement. See [licence](PaperLib/LICENSE). |
| [Tau Ceti contributors, d91980b](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | Supporting mathematics, including permutation orbit counts. See [licence](TauCeti/LICENSE). |

The imported source files in these three trees are unchanged. The proof modules specific to these results are in [InducedPlanar](InducedPlanar).

The comments in `Papers/arxiv_2604_25829/InducedPlanarTuran.lean` describe the upstream project. Its `ConjecturesDisproofs.lean` contains the triangle-plus-isolate example and is omitted here. The comment marking Conjecture 5.1 open predates this proof.

The imported library states the Four Color Theorem as a private axiom through the `megatheorem` command in [FourColor.lean](PaperLib/Combinatorics/StructuralDecomposition/FourColor.lean). Some library corollaries use it. None of the six results depends on it.

## Verify

Use Lean 4.36.0 and Mathlib [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the [repository root](https://github.com/wispiANt/lean-proofs), with PyYAML and Bubblewrap available, run

```sh
python3 -I scripts/check-lean-sources.py
(cd induced-planar-turan && lake exe cache get)
scripts/check-challenge.sh induced-planar-turan
(cd induced-planar-turan && lake build)
python3 -I scripts/axiom-probe.py induced-planar-turan
scripts/verify-comparator.sh induced-planar-turan
```

Only Challenge contains the six deliberate placeholders. Each solution uses only `propext`, `Classical.choice` and `Quot.sound`.

## Credit

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

Both reviewers compared the statements and proof guide with the Lean sources and examined the development verification logs. Neither reran the build.
