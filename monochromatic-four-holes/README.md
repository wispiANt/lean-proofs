# Empty monochromatic quadrilaterals and a sharp bound for two balanced splits

Can 43 red and 43 blue points in the real plane avoid every empty monochromatic convex quadrilateral? **Yes.** We give an explicit drawing with distinct horizontal coordinates and no three collinear sites. Any four sites of one color either fail to be in convex position or contain a fifth site of either color in their convex hull.

* [Devillers, Hurtado, Károlyi and Seara](https://web.mat.upc.edu/carlos.seara/data/publications/articles/chromESFinal.pdf), Conjecture 3.1, pp. 11–12, ask whether every sufficiently large two-colored drawing in general position contains a monochromatic four-hole. They require a convex quadrilateral with interior empty of points of **either** color.
* [Koshelev](https://arxiv.org/abs/0910.2700v1), §5, pp. 7–8, asks for the maximum avoiding size and gives a 46-point example.
* Our partial answer is the explicit 86-point witness in `FourHoles.avoiding86`. In `FourHoles.threshold_lower_bound` we deduce that any natural number N forcing such a hole for every drawing of size at least N satisfies N ≥ 87. We leave the existence of N and the exact unrestricted maximum open.

The same example attains a sharp bound under a restriction on the point set. A split partitions a group into two disjoint parts whose sizes differ by at most one. Require every line through two distinct points of either part to miss the entire convex hull of the other part. Split the whole drawing this way, then split both parts this way. The directions may change and the splits need not respect colors. Among drawings in general position admitting these two levels, the largest size with no empty monochromatic convex quadrilateral is **86**.

* `FourHoles.balanced86` supplies the two levels on the example.
* `FourHoles.upper86` bounds the union of arbitrary disjoint red and blue classes satisfying the restriction. It assumes no balance between colors.

Neither cited question imposes this restriction. The novelty of the construction and the restricted bound is unknown.

[Challenge.lean](Challenge.lean) gives the definitions and four statements. A vertex must lie outside the convex hull of the other three. Every site in the closed hull must be a vertex. General position excludes further sites on edges. Devillers et al. require both colors to occur. The universal statements allow an unused color. The threshold bound applies under either convention because our counterexample uses both colors.

[Solution.lean](Solution.lean) assembles the [proof](informal-proof.md). The first two fields after each index in [Certificate.lean](FourHoles/Certificate.lean) give the integer coordinates. Indices 0–42 form one color class, 43–85 the other. The final field is auxiliary data. No external data file, solver, or generator is needed to check the result.

## Earlier bounds

The Devillers et al. manuscript gives an 18-point example in Fig. 5 and proves a forcing result for Horton sets in Theorem 3.5. [Huemer and Seara](https://web.mat.upc.edu/carlos.seara/data/publications/articles/no_convex_4gon.pdf) already discuss the maximum question on p. 1 and give 36 points in Fig. 1. They credit Brass, Friedman and van Gulik with examples of sizes 20, 30 and 32 respectively. Koshelev gives 46 points in Picture 3 and the accompanying coordinate list.

[Scheucher](https://doi.org/10.14279/depositonce-9542) reports a realizable 48-point example in his dissertation, §9.3, pp. 120–121. We could not verify the coordinates. [Koshelev and Koshka](https://arxiv.org/abs/2604.20120v1) report the same limitation on p. 4, note 4. Scheucher's 77-point example and the 90-point signotope on p. 17 of Koshelev and Koshka are abstract. Neither supplies a planar drawing of that size.

## Reading the geometric clauses

Three names in the comments refer to the original clause generators. The following Lean statements specify the rules used here. Order a, b, c, d by increasing horizontal coordinate and write A, B, C, D for the positive-turn tests on abc, abd, acd, bcd.

* `free.build` lets each site have its own color variable. Its four sign clauses are [`BetweenSigns` and `packet`](FourHoles/Sharp/Packet.lean#L9-L37). If A and C agree, B has their value. If A and D agree, C has their value. See [the clause proof](FourHoles/Sharp/Rules.lean#L75).
* In this **free-color encoding**, a blocker c in the hull of abd forces C and D to differ. A blocker b in the hull of acd forces A and B to differ. See [`witnessSigns`](FourHoles/Sharp/Blocker.lean#L51-L60) and [its application](FourHoles/Sharp/Drawing.lean#L82).
* `corner.case` adds height comparisons. For a, b, c in horizontal order, [`heights`](FourHoles/Sharp/Packet.lean#L46-L51) gives transitivity and two turn constraints. A strict local maximum at b gives a negative turn and a strict minimum gives a positive turn. See [the height clauses](FourHoles/Sharp/Vertical.lean#L54).

## Verify

Use Lean 4.36.0 and [Mathlib fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the [repository root](https://github.com/wispiANt/lean-proofs) on Linux with the Lean toolchain, Python with PyYAML, Ruby and Bubblewrap available, run

```sh
p=monochromatic-four-holes
(cd "$p" && lake exe cache get)
scripts/check-challenge.sh "$p"
(cd "$p" && lake build)
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb "$p/formalization.yaml"
python3 -I scripts/axiom-probe.py "$p"
scripts/verify-comparator.sh "$p"
```

Only the four Challenge targets have intentional placeholders. The allowed axioms are propext, Classical.choice and Quot.sound. The 22-site exclusion alone uses 1,718,163 propagation references. Allow substantial time for the Lean build and for the independent kernels. To serialize the two long proof chains, build `+FourHoles.Sharp.Input36250` and `+FourHoles.Sharp.Part348` successively with Lake before the default build.

## Provenance and review

| Files | Origin and changes |
| --- | --- |
| Challenge, Solution, FourHoles.lean, FourHoles/Defs.lean and FourHoles/Geometry.lean | Written for this result. The statement definitions are repeated in the library to keep the Challenge independent. |
| FourHoles/Certificate.lean | Generated from our integer drawing by our Python checker generator. Adapted our earlier list and mask proof with a namespace, exported definitions and a distinct-coordinate check. |
| Lake files, toolchain and Comparator configuration | Adapted from [Kiraly](https://github.com/wispiANt/lean-proofs/tree/02b984b5ef2feddbe491eb159c0eb37da0619ade/kiraly) following the [perfect-matching-diameter layout](https://github.com/wispiANt/lean-proofs/tree/02b984b5ef2feddbe491eb159c0eb37da0619ade/perfect-matching-diameter) and the same project's Lake conventions. Project name, library and targets set for this package. Apache-2.0. |
| FourHoles/Sharp | Our proofs of balanced attainment, the geometric reduction and four finite exclusions. The files Fast.lean, Raw.lean, Turbo.lean and Select.lean adapt our own propositional checker to scan packed clauses directly. |
| Generated tables, pages and propagation blocks in FourHoles/Sharp | We generated the clauses, symbol tables, rule indices and packed proofs with Python. We used [CaDiCaL 2.1.2](https://github.com/arminbiere/cadical/tree/3ff42f04384489916f017acd6d5e7cbfa7257be7) to find refutations. For the 22-site case we used [lrat-trim](https://github.com/arminbiere/lrat-trim/tree/423194927df747528d5b7364806b5b77b2660c12) and our own Python and C++ programs to shorten the trace. Both external tools are MIT-licensed. No solver or trimming code is included. See the [proof](informal-proof.md) for the kernel checks. |
| Imported library | Mathlib at the revision above, Apache-2.0. In particular we use convex hulls, finite sets and ordered sublists. Dependencies are pinned in lake-manifest.json. No third-party Lean sources vendored. |

The [uncolored hole checker](https://github.com/bsubercaseaux/EmptyHexagonLean/blob/3073981d2aa5aa1e399b382e605c0ed12a0b69af/Lean/Geo/LowerBound/HoleCheckerProof.lean) proves a related lower-bound principle for uncolored sets. The present checker handles monochromatic quartets with arbitrary-color blockers independently.

Related Lean statements include the following. We used no code from these projects.

* [`EuclideanGeometry.IsHighAbove`](https://github.com/google-deepmind/formal-papers/blob/1e485778ff7183fbda26b06d4b82a590fb6cd783/PaperLib/Geometry/Euclidean/HortonSet/Basic.lean) — Directional separation in Horton sets implies mutual avoidance. Our splits need no prescribed direction.
* [`Papers.arxiv_2603_21293.IsEmptyConvexQuad`](https://github.com/google-deepmind/formal-papers-2026/blob/323bbda9bfb64f20e1ae0644f2d8414d417c4d35/arxiv/2603.21293/Papers/arxiv_2603_21293/Triangulation.lean) — An uncolored definition using crossing diagonals.
* [`EuclideanGeometry.HasEmptyConvexNGon`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjecturesForMathlib/Geometry/2d.lean) — An uncolored definition using interior emptiness.
* [`Erdos216.Plane.five`](https://github.com/TomaszHoogendijk/lean-proofs/blob/569d82900c1aa722591c755d376810d7a8b2f673/erdos-216/Erdos216/Upper.lean) — The uncolored five-point result does not require monochromatic vertices.
* [`Aportes.Erdos216.cinco`](https://github.com/GurdjieffTrader/lean-aportes/blob/d96e749cc2cfef4dcabd7d4a108dc3ecb7f85a5c/LeanAportes/Erdos216/Solution.lean) — Applying the five-point result within one color would miss blockers of the opposite color.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.
Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

These reviews were separate from development checks. No human review is claimed. The [repository license](https://github.com/wispiANt/lean-proofs/blob/02b984b5ef2feddbe491eb159c0eb37da0619ade/LICENSE) is Apache-2.0.
