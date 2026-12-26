# Which tournaments maximize the number of directed cycles?

Fix a length m ≥ 5 with 4 ∤ m. For all sufficiently large n ≡ 3 modulo 4 admitting a doubly regular tournament, **every maximizer is doubly regular**. In fact every doubly regular tournament beats every outsider. This does not assert that all doubly regular tournaments tie.

This answers part of [S. V. Savchenko's conjecture (14), p. 15](https://arxiv.org/pdf/2403.19555v1#page=15). [Theorem 1 of the same paper, p. 11](https://arxiv.org/pdf/2403.19555v1#page=11), already proves the five-cycle bound for every odd n ≥ 5, with equality exactly for doubly regular tournaments. The sharp upper bound there is (n+1)n(n−1)(n−2)(n−3)/160. It already implies the strict comparison at length five whenever a doubly regular tournament exists in that range.

The equality of maxima is `SavchenkoEight.savchenko_14_three_mod_four`. The proof gives no numerical threshold for a given m. The general comparison omits m = 3 and gives no finite-order classification. Mathematical and formal priority are unknown.

[Challenge](Challenge.lean) defines a cycle by its successor permutation, so rotations count once. Double regularity requires equal in- and out-degrees at every vertex, also within every in- and out-neighborhood. [Solution](Solution.lean) proves the counting identity, the order restriction for n ≥ 2, existence for primes congruent to 3 modulo 4, strict comparison, the maximizer criterion, equality of maxima and attainment at unbounded orders. See the [proof](informal-proof.md).

## The six-cycle gap at orders one modulo four

For n = 4q + 1 ≥ 9, suppose there is a nearly doubly regular tournament on n vertices. Such a tournament is regular and each in- and out-neighborhood has q vertices of internal indegree q and q of internal indegree q−1. Let M₆(n) be the maximum number of directed six-cycles over all tournaments of that order, and N₆(n) the maximum over nearly doubly regular ones. Then

> 0 ≤ M₆(n) − N₆(n) ≤ 5n(n−1)(n−5)/96.

The upper bound holds even if we replace N₆(n) by the number of six-cycles in any one nearly doubly regular tournament. At nine the bound allows a gap of 15 cycles. This package leaves eventual equality on this branch unresolved. The proof combines the general six-cycle bound with the matrix characterization of near double regularity used in the five-cycle argument.

The two parts appear together in `SavchenkoEight.savchenko_14_partial`. Its second clause uses actual maxima over nonempty classes. The pointwise comparison is `SavchenkoEight.six_cycles_ndr_gap`. The proof takes a maximizer within the nearly doubly regular class and does not assume that all members have the same count.

## Prior results

Savchenko asks for equality of maxima for each fixed eligible length at all sufficiently large odd orders admitting the corresponding class. The [source, pp. 3–4 and 14–15](https://arxiv.org/pdf/2403.19555v1#page=14), credits Kendall and Babington Smith for the triangle case. It reports a six-cycle upper bound for regular competitors in [28, Theorem 4] and evidence for a seven-cycle conjecture in [29]. These historical attributions come from the preprint. [Grzesik, Král’, Lovász and Volec, Theorem 1](https://arxiv.org/pdf/2008.06577v3#page=2), show that for fixed m ≥ 3 with 4 ∤ m the unrestricted maximum divided by the random expectation tends to one. This limit allows lower-order differences between the maxima.

Our earlier [seven- and eight-cycle project](https://github.com/wispiANt/lean-proofs/tree/31548c412710d7f8e7f8e1c2e967cbbb8e7190e6/savchenko-tournament-cycles) (PALOMAR-2026-12-24-000216) already proves the rooted-sequence identity and prime-order existence. Its seven-cycle comparison covers regular competitors from n = 17 with an explicit value. The comparison here includes irregular competitors. Length eight lies outside (14).

[Related Lean results](formalization.yaml) include PaperLib’s order formula, Paley constructions in PaperLib and Tau Ceti, and a formalization of Satake’s local conditions with an order-nine example. Ali Romman’s six-cycle minimum compares regular tournaments with the carousel from below. Here we bound the excess over any nearly doubly regular tournament from above, allowing arbitrary competitors.

## Provenance

| Files | Origin and changes |
|---|---|
| Challenge, Solution and MCycles | Project work under Apache-2.0. Defs and CycleWalks share definitions and rotation counting with [our earlier seven- and eight-cycle proof](https://github.com/wispiANt/lean-proofs/tree/31548c412710d7f8e7f8e1c2e967cbbb8e7190e6/savchenko-tournament-cycles). Basic, Bridge and Scaled adapt its matrix arguments to real entries and arbitrary tournaments. Paley shares the quadratic residue construction used in our six- and eight-cycle work. Module headers added throughout. |
| LICENSE-SavchenkoSix and NOTICE-SavchenkoSix | [Ali Romman, SavchenkoSix](https://github.com/aliromman/math/tree/ef01461f069ad1180b5857de04db8e7799612d50/conjectures/SavchenkoSix), Apache-2.0. MCycles/Six/Walks6.lean uses rational entries and shorter bookkeeping for the repeated-vertex argument from Repeated.lean and TupleSums.lean. The original identity already covers arbitrary tournaments. The general length proof uses a different collision decomposition. |
| MCycles/Six and MCycles/NearMax.lean | The six-cycle identity and upper bound come from our finite six-cycle development, with namespace SixGap. HamSix and SmallSix reuse the finite argument from our five-cycle work. Gap.lean adapts the near regularity characterization from our five-cycle development and bounds the centered cubic trace. NearMax transports the result to the same arc relation and count used for general lengths. |
| Lake files | Project configuration with Lake dependency resolution. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is an Apache-2.0 dependency. |

The project code is distributed under Apache-2.0 under the [repository license](https://github.com/wispiANt/lean-proofs/blob/73d68d93085a7607ef8646c1733cb1281f3a14cc/LICENSE). In MCycles/Six/Bound6.lean the reference to a paper proof concerns our earlier handwritten argument. Appendix A gives the squared-norm argument used here. The references to FiveCycles in the source headers describe earlier versions of the code. All required lemmas are included in this project.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.

## Verify

Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From the [repository root](https://github.com/wispiANt/lean-proofs), with CI prerequisites installed, run

```sh
folder=tournament-cycle-maxima
ruby scripts/validate-formalization.rb "$folder/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$folder" && lake exe cache get)
scripts/check-challenge.sh "$folder"
(cd "$folder" && lake build)
python3 -I scripts/axiom-probe.py "$folder"
scripts/verify-comparator.sh "$folder"
```
