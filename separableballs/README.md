# Totally separable unit balls

[Bezdek and Lángi, Conjecture 3](https://arxiv.org/pdf/2407.20169v2#page=21) asks for the smallest volume of the convex hull of a totally separable packing of unit balls. For every integer dimension from 3 through 41 and every N > 1, [`SeparableBalls.conjectureThree`](Solution.lean) proves the comparison with the actual hull of the N balls centered at 0, 2u, …, 2(N−1)u for every unit vector u.

[Definition 14](https://arxiv.org/pdf/2407.20169v2#page=19) requires a plane for each pair that separates their closed balls and misses the interiors of **all** the balls. This permits tangency. The Lean statement uses Euclidean volume and closed balls of radius one. It makes no assertion about uniqueness or infinite packing density.

The [proof](informal-proof.md) splits the centers along a separating plane. The closest points of the two center hulls give a common axis for comparing opposite sections ray by ray. Integrating the gains closes the induction. The argument includes dimensions 3 and 4 directly.

## Prior work

[Rory Stolzenberg, Theorem 1.1](https://arxiv.org/pdf/2612.12173v1#page=2) gives the inequality for arbitrary packings in dimensions at least five. As he observes on page 2, this implies Conjecture 3 in **dimensions 5 through 41**. Indeed, the two points of a separated pair closest to the plane force a gap of at least two between the center projections, so the centers are at least two apart. An earlier bound for arbitrary packings in dimensions at least 40 also covers 40 and 41 (Ji Hoon Chun and Martin Henk, [Chun’s thesis](https://doi.org/10.14279/depositonce-25312), Part II, Theorem 8.12, p. 52).

## Related Lean work

Stolzenberg’s [`StatementSolution.sausage_inequality`](https://github.com/RoryStolzenberg/sausage-conjecture-lean/blob/cac44f89499071cdb4120a0e2fd7826c5823881e/Statement/Solution.lean) treats dimensions at least five. His [`Standalone.Challenge.sausage_inequality`](https://github.com/RoryStolzenberg/sausage-conjecture-palomar/blob/a3aa81ac6171e20aee1edb96c2100e3955acd607/Solution.lean) treats dimension 24 (PALOMAR-2026-12-03-000076). [MathDB 364138](https://github.com/mathdb-lean/problems/blob/a112aa3920fb2ca51721c59b0fb85732c340fe72/problems/364138/ATotallySeparableSausage.lean) states the separable problem in `Problem.Target` using center projections. This package proves the full comparison directly from total separability without importing these projects.

## Verify

Use Lean 4.36.0 and [mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In this directory run

```sh
lake exe cache get
lake build
```

With this folder installed as `separableballs`, run these checks from the [repository root](https://github.com/wispiANt/lean-proofs) with PyYAML, Ruby and bubblewrap available.

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb separableballs/formalization.yaml
python3 -I scripts/axiom-probe.py separableballs
bash scripts/verify-comparator.sh separableballs
```

Only the designated theorem in [Challenge.lean](Challenge.lean) has a placeholder. Solution imports the proved library separately. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Origin and use |
| --- | --- |
| Challenge.lean, Solution.lean, SeparableBalls.lean, SeparableBalls/*.lean | Written for this result from the survey question and the accompanying proof guide. No external proof code was copied or adapted. The imports use mathlib, including its polar integration and inner product volume theorems. |
| informal-proof.md, README.md, formalization.yaml | Written for this result. The references above describe related results and statements. |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json | Standard project configuration with the dependency pins above. The repository's Apache-2.0 license applies. |

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
