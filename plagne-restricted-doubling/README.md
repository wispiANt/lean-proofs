# Restricted doubling in groups with cyclic odd part

Let G be a finite abelian group and 1 ≤ m ≤ |G|. Among m-element subsets A,
let ρ be the minimum size of A+A and ρ̂ the minimum number of different sums
a+b with a,b in A and a ≠ b. The minimizing sets can differ.

[Conjecture 11 in Bajnok v2, p. 8](https://arxiv.org/pdf/1305.2141v2#page=8)
asks whether **ρ ≤ ρ̂ + 2**. Bajnok attributes this to Alain Plagne.
We use Bajnok's formulation and have not checked Plagne's original text.

* **Partial answer.** `Plagne.plagne_oddCyclic` proves the inequality if
  every odd-order subgroup of G is cyclic. This includes every abelian
  2-group and allows an arbitrary 2-part.
* **Conditional answer.** `Plagne.plagne_of_wang` proves it for all G assuming
  [Wang v1, Proposition 6.1](https://arxiv.org/pdf/2612.06900v1).
  For every finite abelian group of odd order, every two subsets X,Y and
  every z in X+Y, the hypothesis requires the number of distinct sums x+y
  with x ≠ y, plus 2 and the number of representations of z in X×Y, to be at
  least |X|+|Y|. The odd-order proposition remains unproved in this package.

For odd-order groups the inequality follows directly from Wang's Proposition 6.1
and the ordinary upper bound ρ ≤ 2m−1. If a sum disappears on restricting
to distinct summands, its only representation is diagonal because doubling
is injective. Wang then gives at least 2m−3 restricted sums. If none
disappears, ordinary doubling already gives at least ρ.

The earlier cyclic package proves an exact minimum for m ≥ 3
(`Bajnok.restricted_minimum`). Here the cyclic case uses Wang's Proposition 2.1, already formalized in
[cyclic-restricted-doubling](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/cyclic-restricted-doubling).
The comparison for ordinary sums uses the doubling case of Eliahou,
Kervaire and Plagne's formula (Bajnok, Theorem 2). Priority for the present
results is unknown. No classification of equality is claimed.

For m ≥ 2, Károlyi's bound (Bajnok v2, Theorem 10, p. 7) suffices when
2m−3 is at most the least prime divisor of |G|. The prime-order theorem
of Dias da Silva and Hamidoune (Theorem 7 there, p. 6) covers all admissible
sizes m ≥ 2 in prime order, since ρ ≤ min(|G|,2m−1). The metadata lists
related formalizations of these special cases. They are independent
of this package's proof.

See [the statements](Challenge.lean), [the proof entry point](Solution.lean),
[the argument](informal-proof.md) and [metadata](formalization.yaml).

## Provenance

| Files | Source and licence | Changes |
|---|---|---|
| `Bajnok.lean`, `Bajnok/*.lean` except Kneser | [wispiANt, cyclic-restricted-doubling](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/cyclic-restricted-doubling), Apache-2.0 | Kept the dependencies of Wang's cyclic bound unchanged. Omitted the Minimum import and nested theorem from the root. |
| `Bajnok/Kneser.lean`, `LICENSE-Kneser` | [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Additive/Kneser.lean), [Apache-2.0](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/LICENSE) | Both unchanged via the same package. |
| Lake files, toolchain, comparator, LICENSE | Same cyclic package layout based on [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0), Apache-2.0 | Plagne library and targets, Lean and Mathlib 4.36 pins, unchanged licence. |
| Other Lean files and documents | wispiANt, Apache-2.0 | Written for this project. No generated proof data. |

## Verify

Use `leanprover/lean4:v4.36.0` and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In this directory run

```sh
lake exe cache get
lake build
```

The two intended placeholders are in Challenge. From the
[repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb plagne-restricted-doubling/formalization.yaml
scripts/check-challenge.sh plagne-restricted-doubling
python3 -I scripts/axiom-probe.py plagne-restricted-doubling
scripts/verify-comparator.sh plagne-restricted-doubling
```

The probe needs PyYAML. Comparator needs Linux with bubblewrap and user namespaces.

## Credit and review

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus (version 5.6) and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs.

Only Lean comments changed after those reviews. They clarify two fibre size conditions and replace references to unpublished notes. The documents also clarify the construction range, prior work and credit. The reviews were separate from development checks. No human review is claimed.
