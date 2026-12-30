# Quadratically many separated lines in dense planar sets

Fix a real $D\ge 1$. There are $c,\eta>0$ and an integer $N\ge2$ depending only on $D$ with the following property. Suppose $n\ge N$ and $P$ consists of $n$ points in the Euclidean plane with every distance between distinct points in $[1,D\sqrt n]$. Then $P$ spans at least $cn^2$ distinct affine lines such that

* each line contains two points of $P$ at distance at least $\eta\sqrt n$, and
* for each pair of distinct lines, their smaller unoriented angle is at least $1/n$ radians or no point of the convex hull of $P$ lies within distance $1/\sqrt n$ of both lines, including equality in the distance test.

This is `Valtr.long_witnesses`. Dropping the length condition gives `Valtr.valtr`. Collinearities and repeated directions are allowed. The elementary upper bound of $n(n-1)/2$ lines makes the order sharp, since each unordered pair spans one line. This upper bound lies outside the Lean targets.

## Question and method

Pavel Valtr posed [Conjecture 5 in DIMACS 94-55](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/TechReports/1994/94-55.ps), pp. 1–2, with minimum distance normalized to one on p. 4. The theorem above allows minimum distance at least one. The [Oberwolfach restatement](https://ems.press/content/serial-article-files/46683#page=65), p. 1199, item 9, Conjecture 2, prints an undefined $m$ in $O(\sqrt m)$. We use $n$ as in the original report. We cite the technical report for numbering.

For fixed $\alpha$ in the range of Conjecture 5, Valtr’s Theorem 8 gives the lower bound $\Omega\bigl(n^2/(\log n)^{4\log\log\log n+k}\bigr)$, where $k=4\log(1000\alpha^2)+8$ and all logarithms have base two. His Lemmas 19–21 and proof of Theorem 7 use packing and count how often a pair can occur at a given distance scale. Here a wider strip allows two second moment estimates to force many strips containing long segments. A residue class then gives separation at the original resolution. See the [proof](informal-proof.md). Priority is unknown.

## Formalization

[Challenge.lean](Challenge.lean) states both targets independently with deliberate placeholders. [Solution.lean](Solution.lean) proves them. [Valtr.lean](Valtr.lean) uses canonical vertical or graph equations, perpendicular distance and the principal arcsine of the absolute normalized determinant. It proves the separation step. [Sweep.lean](Sweep.lean), [Packing.lean](Packing.lean) and [Moments.lean](Moments.lean) establish the count. [Metadata](formalization.yaml) records the correspondence.

## Verify

Use Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` as pinned. From this folder run

```sh
lake exe cache get
../scripts/check-challenge.sh .
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) with the dependencies in its CI workflow, run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb valtr-lines/formalization.yaml
python3 -I scripts/axiom-probe.py valtr-lines
scripts/verify-comparator.sh valtr-lines
```

Both Solution targets use only `propext`, `Classical.choice` and `Quot.sound`. The comparator checks the two statements and requests replay with Lean, NanoDa and con-ron.

## Provenance

| Files | Source and changes | License |
|---|---|---|
| Packing.lean | Adapts Sébastien Gouëzel’s [Besicovitch.card_le_of_separated](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Covering/BesicovitchVectorSpace.lean#L110-L153) to arbitrary radii and indexed points. The reciprocal sum is proved here. | Apache-2.0 |
| Other Lean files and documentation | Project work by wispiANt. Uses [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) unchanged as a dependency. | Apache-2.0 |
| Lake files, toolchain and comparator configuration | Project configuration with the [standard layout](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), local module roots and both targets. | Apache-2.0 |

The [root license](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/LICENSE) applies. PaperLib’s [Beck dichotomy](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/PlanarIncidence/BeckExt.lean#L619) concerns ordinary line counts. Its [tube estimates](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Analysis/TwoEndsFurstenberg/TubeGeometry.lean#L484) give related angular control. Neither file is imported.

The Mathlib source adapted in `Packing.lean` carries the following notice.

    Copyright (c) 2021 Sébastien Gouëzel. All rights reserved.
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: Sébastien Gouëzel

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
