# Extremal cycle counts in tournaments

How much can a tournament gain at six cycles if it loses at five? Write cₘ for the count of simple directed m-cycles up to rotation. Let T be any tournament of order n ≥ 9 and S a nearly doubly regular tournament of that order. Then

> 96(c₆(T) − c₆(S)) + 8(2n−13)(c₅(S) − c₅(T)) ≤ n(n−1)(3n−8).

The five-cycle loss is nonnegative. Thus the gap between the unrestricted and nearly doubly regular six-cycle maxima is **at most n(n−1)(3n−8)/96**. The [previous version](https://github.com/wispiANt/lean-proofs/tree/d08d54b76ac066c16177b15cf8d1d7f68ba0538e/tournament-cycle-maxima) gave 5n(n−1)(n−5)/96 and already contained the unrestricted polynomial bound at six. We retain its nine targets. [Joint.lean](MCycles/Six/Joint.lean) proves the stronger comparison.

## Exact results and open cases

- **Five.** At n ≡ 1 modulo 4 from nine, 160c₅ ≤ n(n−1)(n³−4n²+n−14), with equality precisely for nearly doubly regular tournaments. This extends [Savchenko (12), p. 13](https://arxiv.org/pdf/2403.19555v1#page=13) to arbitrary competitors. The formula fails at five. We prove maxima of 180 and 1,482 at nine and thirteen. [Savchenko, p. 13](https://arxiv.org/pdf/2403.19555v1#page=13) already reports that the unrestricted and regular maxima agree at nine by computer search. From seven onwards, whenever the appropriate class exists, its members are exactly the five-cycle maximizers. The doubly regular case follows already from Savchenko's Theorem 1.
- **Six.** For every n ≥ 7, 384c₆ ≤ (n+1)n(n−1)(n−3)(n²−6n+3). From eight, equality characterizes doubly regular tournaments. At seven a second example ties at 35. [Savchenko 2016](https://doi.org/10.1002/jgt.21914) covers regular competitors and identifies the exceptional tie. We read the [question on p. 3](https://arxiv.org/pdf/2403.07629v1#page=3) as a polynomial comparison even when there is no doubly regular tournament. The result includes even orders. It also implies the strict random-expectation comparison in (15) at six.
- **General lengths.** Fix m ≥ 5 with 4 ∤ m. At all sufficiently large n ≡ 3 modulo 4 admitting a doubly regular tournament, each such tournament beats every outsider. The threshold depends on m and is not explicit. Ties within the class are not asserted. At orders 1 modulo 4, the five-cycle result settles the comparison. At six we bound the gap, without proving eventual equality. For m ≥ 7 with 4 ∤ m, the comparison at these orders remains outside our results.

[Challenge](Challenge.lean) gives the definitions and 22 statements. [Solution](Solution.lean) proves them. See the [mathematical argument](informal-proof.md) and [alignment](formalization.yaml). The main comparison is `SavchenkoEight.joint_ndr_comparison`. The combined result is `SavchenkoEight.savchenko_14_strengthened`. No priority claim is made.

## Prior results

Savchenko asks for equality of maxima for each fixed eligible length at all sufficiently large odd orders admitting the corresponding class. The [source, pp. 3–4 and 14–15](https://arxiv.org/pdf/2403.19555v1#page=14), credits Kendall and Babington Smith for the triangle case. It reports a six-cycle upper bound for regular competitors in [28, Theorem 4] and evidence for a seven-cycle conjecture in [29]. These historical attributions come from the preprint. [Grzesik, Král’, Lovász and Volec, Theorem 1](https://arxiv.org/pdf/2008.06577v3#page=2), show that for fixed m ≥ 3 with 4 ∤ m the unrestricted maximum divided by the random expectation tends to one. This limit allows lower-order differences between the maxima.

Our earlier [seven- and eight-cycle project](https://github.com/wispiANt/lean-proofs/tree/31548c412710d7f8e7f8e1c2e967cbbb8e7190e6/savchenko-tournament-cycles) (PALOMAR-2026-12-24-000216) already proves the rooted-sequence identity and prime-order existence. Its seven-cycle comparison covers regular competitors from n = 17 with an explicit value. The comparison here includes irregular competitors. Length eight lies outside (14).

[Related Lean results](formalization.yaml) include PaperLib’s order formula, Paley constructions in PaperLib, Tau Ceti and LeanPool, and a formalization of [Satake’s work](https://arxiv.org/pdf/2502.12090v2#page=2) with nearly doubly regular examples at orders nine and thirteen. These examples supply witnesses for attainment once the five-cycle bound is known. [Ali Romman’s six-cycle minimum](https://aliromman.com/math/savchenko-six) compares regular tournaments with the carousel from below. Here we bound the excess over any nearly doubly regular tournament from above, allowing arbitrary competitors.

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
