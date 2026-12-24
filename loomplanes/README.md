# Fractional covers of mutually cross-intersecting hypergraphs

Consider m indexed families of r-element sets on a finite ground set. Every edge meets every edge of each other family. For **m ≥ r+2** and **r ≥ 2**, some family has a fractional vertex cover of cost at most **r−1+1/r**. If every family has fractional cover number at least this large, every family is the full set of lines of one projective plane of order r−1 on its active vertices. The classification includes edges assigned weight zero by an optimal matching. Repetition of families is allowed.

This proves Conjecture 3.4 of Ron Aharoni, Eli Berger, Joseph Briggs, He Guo and Shira Zerbib, [*Looms*, v2, pp. 6–7](https://arxiv.org/pdf/2309.03735v2#page=6). Conjecture 3.4 and Question 3.2 already appear in [v1, p. 7](https://arxiv.org/pdf/2309.03735v1#page=7), by Aharoni, Berger, Briggs and Guo. Zerbib joined the author list in v2. Their Theorem 3.1 excludes r for m > r+1, and Theorem 3.5 gives the conjectured numerical upper bound for sufficiently many families. The paper observes the numerical result at rank two and gives the matching lower bound by repeating a plane.

For a single internally intersecting family, [Füredi’s fractional matching theorem](https://doi.org/10.1007/BF02579271) already gives the bound. The cross-intersection hypothesis here allows disjoint edges within each family.

**Question 3.2** has a different threshold. For r ≥ 2 with r+1 families the value r is possible exactly when an affine plane of order r exists. The plane construction and the exact intersection property on positive supports come from [*Looms*, pp. 6–7, equation (5)](https://arxiv.org/pdf/2309.03735v2#page=6). The converse follows by counting the points on the lines through one point to recover parallel classes. Order six fails by Tarry's theorem. The equivalence leaves the existence problem for other undecided orders open.

See the [proof](informal-proof.md), [statements](Challenge.lean) and [solution](Solution.lean). All names below are in namespace `Loom`.

| Result | Meaning |
|---|---|
| `bound`, `classification` | A cover witness and full rigidity on any finite carrier |
| `conjecture34` | Extremal bound and equivalence with existence of a plane |
| `reduction`, `attainment` | For r ≥ 1 and m ≥ 2, at most 2r^(r+1) active points even for arbitrary edge sets if no family admits a transversal smaller than r. For r,m ≥ 2 the supremum is attained if it exceeds r−1 |
| `duality` | For a finite family of nonempty edges, a fractional matching of mass at least b exists iff all fractional covers cost at least b |
| `rank_one` | Extremal value 1 for m ≥ 2 |
| `question32`, `order_six` | Affine criterion and failure at six |

## Conventions

A family is a finite set of finite sets. Only indices must be distinct in the cross condition. A family may be empty, and its cover number is then zero. At unused vertices the load is automatically zero, and a cover may give them weight zero. `Plane` uses r points per line and r(r−1)+1 active points and lines. At r=2 this means the triangle. We make no order-zero assertion at r=1. `Affine` lists the parallel classes explicitly. `Sharp` asks for matchings of weight at least r. Any opposite edge is a cover of size r, so this means equality.

The extremal set `values` consists of real lower bounds simultaneously valid for every individual cover in some tuple on some finite carrier. Its supremum is the supremum of the minima in Definition 3.3. All finite carriers admit a labeling by some Fin n. Above r−1 the finite reduction and attainment apply. An indicator of an integral cover is a fractional cover, which explains the hypothesis on small transversals in `reduction`.

## Verify

Use Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In the package run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb loomplanes/formalization.yaml
scripts/verify-comparator.sh loomplanes
```

Only Challenge contains intentional proof placeholders. The solution imports its own copy of the definitions. Comparator compares the nine statements and checks the proofs.

## Provenance

| Files | Source and changes |
|---|---|
| `Loom/Vendor/{Basic,Orthogonality,Order6,EulerConjecture}.lean` | [PaperLib LatinSquare](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/LatinSquare), Apache-2.0. Local imports and change notices. EulerConjecture retains the order-six proof through `LatinSquare.not_exists_orthogonal_fin_six` and omits the unused equivalence transfer and general existence dependency. |
| `Loom/Vendor/{Farkas,FourierMotzkin}.lean` | [Samuel Schlesinger, cslib-frontier](https://github.com/cslib-community/cslib-frontier/tree/3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c/CslibFrontier/Foundations/LinearAlgebra/Matrix), Apache-2.0. Local imports, omitting the project initialization import. See [LICENSE](LICENSE) and upstream [NOTICE](NOTICE). |
| Remaining Lean files | Proof and interfaces for this package. The finite duality proof instantiates Farkas directly. The plane predicates are incidence definitions. |

The finite duality statement is mathematically equivalent to `Hypergraph.HasNonemptyEdges.exists_isFracMatching_weight_ge_iff` in [PaperLib fractional duality](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Hypergraph/FractionalMatching.lean). Extend the matching weights by zero outside the family to pass to PaperLib’s formulation. Restriction gives the reverse translation. See also [PaperLib affine geometry](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Configuration/AffinePlane.lean). Neither module is imported.

[Yoo’s Bruck–Ryser formalization](https://github.com/yooeonwoo/bruck-ryser-lean/tree/acbe03d03b9212a90d2c12a8a34092c57cf3e569) gives another route to the order-six obstruction after completing an affine plane to a projective plane. Here the proof constructs two orthogonal Latin squares directly from the parallel classes and applies the formal Tarry theorem.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

Separate AI reviews examined the mathematical literature and related formalizations. No human review is claimed.
