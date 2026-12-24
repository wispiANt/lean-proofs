# The minimum size of a restricted double sum in a cyclic group

For a subset A of ℤ/n of size m, write A ∧ A for the sums of two **distinct**
elements of A. For every 3 ≤ m ≤ n let

    R = min { (2⌈m/d⌉ − 1)d | d divides n }.

Call h eligible if h is an even divisor of n, 2m−2 is an odd multiple of h,
and either h = 2 or h has an odd factor greater than 1. Then the minimum
of |A ∧ A| is

    min(R, 2m−4)   if some h is eligible,
    min(R, 2m−3)   otherwise.

For example, h = 12 is eligible for (n,m) = (444,19). In this case
R = 36 and the restricted minimum is 34.

## Question and result

[Béla Bajnok, Conjecture 9, p. 7](https://arxiv.org/pdf/1305.2141v2#page=7)
predicts the smaller linear term when both n and m are even, or when
2m−2 divides n and m−1 is not a power of two.
[Bajnok's Corollary 15](https://arxiv.org/pdf/1305.2141v2#page=24)
proves the predicted upper bound.
[Ali Romman](https://doi.org/10.5281/zenodo.25175367) disproved that prediction.
Romman's example gives an upper bound of 34 where the conjecture predicts 35.
Romman's [Lean disproof](https://github.com/aliromman/math/blob/ef01461f069ad1180b5857de04db8e7799612d50/conjectures/BajnokRestrictedMinimum/Solution.lean)
is independent of this code.

The sole Challenge target `Bajnok.restricted_minimum` gives the corrected
answer as an `IsLeast` statement. Membership gives a realizing set and
minimality bounds every set. Import `Solution` for this theorem,
`Bajnok.attained` and the exact example `Bajnok.romman_minimum`.

The [informal proof](informal-proof.md) explains why projecting by doubling
limits the number of missing sums to two. Kneser's theorem and two reflections
then force the divisor condition. The ordinary minimum is the cyclic doubling
case of the formula of Eliahou, Kervaire and Plagne in Bajnok's Theorem 2.
The proof includes [Yujie Wang, Proposition 2.1](https://arxiv.org/pdf/2612.06900v1#page=4).
For each z in X+Y with t ordered representations, there are at least
|X|+|Y|−2−t sums with unequal summands.

| Supporting declarations in Bajnok | Role |
|---|---|
| `Wang.span_shifts`, `wang_proposition_2_1` | Wang (2.6) and the cyclic bound |
| `two_lifts`, `exceptional` | Lower bound from the diagonal case, supplied by `nested` |
| `ordinary_minimum`, `upper` | Ordinary minimum and restricted constructions |

## Related formalizations

Cslib characterizes the orders n ≥ 2 for which every set of size m ≥ 2
has at least min(n, 2m−3) restricted sums. These are the primes, 4 and 9.
For prime n its arithmetic progression theorem gives equality with two
summands and common difference 1. Its proof of failure at even orders
n ≥ 6 uses {0, 1, n/2, n/2+1}, which has four restricted sums.
The characterization alone leaves the minimum at other sizes open.

PaperLib, TauCeti, atlas-lean and LeanPool also give prime lower bounds.
The separate TauCetiRoadmap statement has an unfinished proof at the cited
revision. PaperLib's finite abelian bound uses the least prime divisor of
the group order. At (18,10) it gives 2, while h = 6 gives the minimum 16.
See [formalization.yaml](formalization.yaml) for declarations and revisions.
Of these projects, only PaperLib supplies code here, for Kneser's theorem.

## Provenance

| Paths | Source and licence | Changes |
|---|---|---|
| `Bajnok/Kneser.lean`, `LICENSE-Kneser` | [PaperLib](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Additive/Kneser.lean) at `6fbdced1be1cb1154052f19f5ca64052e32dc819`, Apache-2.0 | File and [licence](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/LICENSE) byte-identical to upstream. Supplies `Finset.kneser_add` from source. |
| `lean-toolchain`, Lake files, `comparator.json`, `.gitignore`, `LICENSE` | [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0) at `0b86903f2555fa132465c8a5c4d9f16d9051a2e0`, Apache-2.0 | Project, library and theorem names set here. Toolchain and dependency pins unchanged. |
| Other Lean files, metadata and exposition | wispiANt, Apache-2.0 | Written directly from the mathematical arguments above using Lean and Mathlib. No generated proof data or external proof generator. |

## Verify

Use `leanprover/lean4:v4.37.0` and Mathlib `v4.37.0` at
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a` as pinned. In this folder run

```sh
lake exe cache get
lake build
```

The only `sorry` is in the designated Challenge theorem. The solution uses
only `propext`, `Classical.choice` and `Quot.sound`. From the lean-proofs
[repository root](https://github.com/wispiANt/lean-proofs) with the package in the named folder, run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb cyclic-restricted-doubling/formalization.yaml
scripts/verify-comparator.sh cyclic-restricted-doubling
```

The comparator script needs Linux with bubblewrap and user namespaces.
It checks the target against Challenge and replays the proof with Lean,
NanoDa and con-ron.

## Project credit

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

See [formalization.yaml](formalization.yaml).
