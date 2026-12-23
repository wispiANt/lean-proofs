# Seven and eight cycles in regular tournaments

A single change to three arcs disproves [S. V. Savchenko’s Conjecture 1](https://arxiv.org/pdf/2403.07629v1#page=13).
In any doubly regular tournament D on n ≥ 11 vertices, reverse any directed triangle to obtain T.
All vertices keep their degrees, yet the number of directed simple 8-cycles drops by

$$c_8(D)-c_8(T)=3(n-3)(n-7)(4n^2-37n+29)/64.$$

Every such D contains a triangle. Such orders are unbounded because the quadratic residue tournament
works at every prime congruent to 3 modulo 4. Thus the lower bound in the proposed
$c_8(DR_n)≤c_8(T)≤c_8(RLT_n)$ fails even with an arbitrary threshold on n.
The upper bound is unresolved here.

For seven cycles [the same paper, p. 3](https://arxiv.org/pdf/2403.07629v1#page=3) suggests
$c_7(RLT_n)≤c_7(T)≤c_7(DR_n)$ at every odd order n ≥ 9.
We prove the upper bound for every regular T of order n ≥ 17 in the form

$$896c_7(T)≤(n+1)n(n-1)(n-3)(n-5)(n^2-6n+1).$$

Equality holds exactly for doubly regular T. This formulation applies even when no doubly regular
tournament exists at that order. It does not assert that the polynomial bound is then attained.
The lower bound and orders 9, 11, 13 and 15 are outside this result.

## Statements and credit

[Challenge.lean](Challenge.lean) gives the definitions and all eleven statements.
[Solution.lean](Solution.lean) proves them in namespace `SavchenkoEight`.
Start with `triangle_reversal`, `conjecture1_false`, `seven_cycles_upper` and `seven_cycles_le`.
The [proof guide](informal-proof.md) derives both results from a common walk count.

Savchenko’s [arXiv:2403.07629v1](https://arxiv.org/abs/2403.07629v1) supplies both questions,
the definitions and quadratic residue example on pp. 1–2, and the doubly regular 8-cycle
formula in Corollary 1, p. 10. We rederive both doubly regular counts. Page 3 credits
the 7-cycle formula to Savchenko’s *On the number of 7-cycles in regular n-tournaments*,
Discrete Mathematics 340 (2017), 264–285, reference [13]. We have not checked that article directly.

Grzesik, Král’, Lovász and Volec (arXiv:2008.06577v3, Theorems 1, 18 and 19)
give asymptotic maxima for lengths seven and eight over all tournaments.
Fang and Huang (arXiv:2608.06238v1, Theorems 1.2–1.4 and p. 11) treat lengths divisible
by four and give a finite skew-matrix trace maximum. A trace can count walks with
repeated vertices. The proof here removes those repetitions before comparing exact counts.
Priority for the two answers is unknown.

Related Lean work includes Alex Meiburg’s `BSLambda.paleyArc_isDRTournamentWith`
for the prime-order construction, PaperLib’s `Digraph.IsDoublyRegularTournament`
for common-neighbour regularity and `Papers.arxiv_2607_15260.reversesCycle_skelIndegEquiv`
for degree preservation. The reversal result here also computes the exact change in
the eight-cycle count. [Metadata](formalization.yaml) identifies the revisions and files.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.
Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Only comments changed in the Lean files. They explain the two trace calculations and the seven-cycle gap at orders at least 17. All statements, proofs and build settings stayed the same. Development checks were separate. No human review is claimed.

## Provenance

| Files | Origin and changes |
|---|---|
| `SavEight/Incl8.lean`, `SavEight/Incl7.lean` | Adapt the rotation and exclusion argument in Ali Romman’s [Repeated.lean](https://github.com/aliromman/math/blob/ef01461f069ad1180b5857de04db8e7799612d50/conjectures/SavchenkoSix/Repeated.lean) (`SavchenkoSix.repeated_count`) from six positions to eight and seven, with rational weights and verified Boolean identities. |
| `SavEight/Sums8.lean`, `SavEight/Sums7.lean` | Adapt tuple expansion from [TupleSums.lean](https://github.com/aliromman/math/blob/ef01461f069ad1180b5857de04db8e7799612d50/conjectures/SavchenkoSix/TupleSums.lean) (`sum_cons`, `sum_four`) to the new lengths and matrix products. |
| `SavEight/PairSums.lean`, `SavEight/PairSums7.lean` | Project Python generators expand rational expressions for powers of the adjacency matrix. Lean verifies the identities. See the [generation notes](informal-proof.md#generated-lemmas). |
| Remaining Lean files and package configuration | Project sources, Apache-2.0 under the repository licence. Lean and Mathlib are external dependencies. |

Both upstream files are from `aliromman/math` at `ef01461f069ad1180b5857de04db8e7799612d50`,
Copyright 2026 Ali Romman, Apache-2.0. See [licence](LICENSE-SavchenkoSix) and [notice](NOTICE-SavchenkoSix).

## Verify

Use `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
From this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with Python 3 and PyYAML, Ruby and bubblewrap installed, run

```sh
ruby scripts/validate-formalization.rb savchenko-tournament-cycles/formalization.yaml
python3 -I scripts/check-lean-sources.py
scripts/check-challenge.sh savchenko-tournament-cycles
python3 -I scripts/axiom-probe.py savchenko-tournament-cycles
scripts/verify-comparator.sh savchenko-tournament-cycles
```

Only the Challenge statements have deliberate `sorry` placeholders. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`. Comparator checks the eleven targets against
the isolated statements and replays the proofs with Lean, NanoDa and con-ron.
