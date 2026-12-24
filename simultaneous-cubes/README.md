# Positive integer matrices and their entrywise cubes

For a square integer matrix A, `Good A` requires every entry to be at least 2, det A = 1 and det (aᵢⱼ³) = 1.

| Result in Solution.lean | Conclusion |
|---|---|
| `exists_good` | For every natural number n ≥ 4 there is a good n × n matrix. |
| `infinite_good` | For every fixed natural number n ≥ 6 the set of good n × n matrices is infinite. |

## Question and prior results

[Li, Wang, Ye and Zaharescu](https://arxiv.org/pdf/2610.14546v1) trace the cube question to Richard Guy. They give the precise condition (1.1) on p. 2. Their Theorem 1.1 proves infinitude at each fixed order n ≥ 10 and constructs a single infinite array whose leading blocks satisfy (1.1) for all those orders.

In §9 on p. 22 the authors ask about existence in orders 3 through 9. Our [two-row extension](informal-proof.md) covers orders 4 through 9. Order 3 remains open in this work. We prove infinitude from order 6, including an independent proof of the fixed-order result for n ≥ 10. We make no claim of infinitude at orders 4 or 5 or of a common array.

The authors also ask whether the minimum entry can be arbitrarily large at each fixed order n ≥ 10. Infinitely many distinct matrices do not settle this question. Every matrix in our family has minimum entry 2.

## Provenance

| Files | Source and changes |
|---|---|
| Challenge.lean, SimultaneousCubes.lean, Solution.lean | Written for this proof from the supplied witnesses and construction. No external Lean proofs copied. |
| lakefile.toml, lake-manifest.json, lean-toolchain, comparator.json | Layout from [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/perfect-matching-diameter), Apache-2.0. Project and target names changed. |
| Imported library | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0, unchanged. |

## Verify

Use Lean v4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Run `lake exe cache get` and `lake build` here. From the [repository root](https://github.com/wispiANt/lean-proofs), run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py simultaneous-cubes
bash scripts/verify-comparator.sh simultaneous-cubes
```

Only the two independent Challenge stubs use `sorry`. The solution permits only `propext`, `Classical.choice` and `Quot.sound`.

## Review

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
