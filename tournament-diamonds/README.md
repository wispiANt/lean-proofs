# Two counterexamples from one tournament

At order 17 the proposed upper bound is 700. The tournament `T17` has **702** diamonds. Take the four vertices of each diamond as an edge. Every five vertices contain zero or two edges, so the same example refutes the hypergraph bound.

Wiam Belkouche, Abderrahim Boussaïri, Soufiane Lakhlifi and M. Zaidi proposed both bounds for orders n congruent to 1 modulo 4. With c(n) = (n+3)(n−1)(n−2)(n−3)/96, they conjectured at most c(n)

* diamonds in a tournament ([Conjecture 17, p. 14](https://arxiv.org/pdf/1906.04672v1)), and
* edges in a four-uniform hypergraph satisfying the five-vertex condition ([Conjecture 14, part 2, p. 10](https://arxiv.org/pdf/1802.07621v1)).

A diamond consists of a directed triangle and a vertex beating or losing to all three. We count vertex sets once. The second paper (p. 2) credits Baber for the hypergraph construction and states the five-vertex property. We prove that property for any tournament.

For a skew conference matrix of order m ≥ 2, the construction gives exactly c(n)+(n−13)/2 diamonds at n = 4m+1. At m = 2 the difference is negative. Unconditionally, for every k ≥ 4 there is a tournament of order 2^k+1 with excess 2^(k−1)−6. Thus both bounds fail at arbitrarily large admissible orders. This leaves the true maxima and other orders unsettled here. Priority is unknown.

See [the argument](informal-proof.md), [statements](Challenge.lean) and [proofs](Solution.lean).

To reproduce the table, start with the directed cycle 0 → 1 → 2 → 0 and a fourth vertex beating it. Apply section 3 of the argument with p = 0 and q = 1, listing the left block first at each doubling. Keep surviving labels in order, append the four new vertices, and number from zero. Reverse all arcs crossing the cut with one side {1,2,5,6,9,10,11,12}. The proof checks the resulting lists directly.

## Related results

The conjecture numbers refer to the linked v1 preprints. For **regular** tournaments of order n = 4k+1 with k ≥ 1, [Liu and Xu, Proposition 6.1](https://arxiv.org/pdf/2610.25886v1) give a fourth coefficient bound. Using Lemma 2 and equation (1) of the Conjecture 17 paper, this implies at most c(n) − (n−1)(n+3)/16 diamonds. The counterexamples here require the unrestricted setting. [Fallon, Lemma 31](https://arxiv.org/pdf/2509.14463v1) gives a weaker strict bound for n > 1 in this residue class.

Earlier Lean work includes the [PaperLib skew conference predicate](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Analysis/EquiangularTightFrame/SkewConference.lean) and [integer matrix doubling](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2109.14995/Papers/arxiv_2109_14995/Prelims.lean). The latter gives the block construction in section 3. The tournament count requires the subsequent vertex exchange and arc reversal. This package supplies its own Lean proofs.

## Verify

Use Lean v4.36.0 with [Mathlib at fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the [repository root](https://github.com/wispiANt/lean-proofs), with the CI dependencies installed, run

```sh
ruby scripts/validate-formalization.rb tournament-diamonds/formalization.yaml
python3 -I scripts/check-lean-sources.py
(cd tournament-diamonds && lake exe cache get)
scripts/check-challenge.sh tournament-diamonds
(cd tournament-diamonds && lake build)
python3 -I scripts/axiom-probe.py tournament-diamonds
scripts/verify-comparator.sh tournament-diamonds
```

Challenge contains nine deliberate placeholders. The solution may use propext, Classical.choice and Quot.sound.

## Provenance and review

| Files | Origin and changes |
|---|---|
| Challenge.lean, Diamonds/Defs.lean, Diamonds/Count.lean, Diamonds/Orders.lean | This project's earlier tournament-cycle work supplies the tournament structure, sign convention and transport along a bijection. The diamond predicates, count and exchange argument are specific to this package. Apache-2.0. |
| Remaining Lean files and comparator.json | This project's proofs and target list, Apache-2.0. The finite witness is checked directly. |
| Lake files and lean-toolchain | Project configuration with Lake's dependency manifest. Mathlib is an external Apache-2.0 dependency. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

The only changes in Lean files were comments clarifying the Pfaffian signs, the reversal matrix and the exchange calculation. Documentation changes explain the row product and notation and update the credits. Both reviews were separate from development checks. No human review is claimed.
