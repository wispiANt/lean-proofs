# Two different biases in the cross-intersection problem

Choose two families A and B of subsets of an n-element set. Every member of A must meet every member of B in at least t points. Sample each point independently with probability p for A and q for B. How large can the product of the two membership probabilities be?

**Theorem 1** ([CrossBiased.theorem_one](Solution.lean)) answers this for **1 ≤ t ≤ n and 0 < p,q < 1/2**, including equal biases. It gives the maximum and every ordered pair attaining it. The [statement](Challenge.lean) spells out the finite calculation. See the [proof](informal-proof.md) for why it suffices.

## How to compute the answer

For i,j ≥ 0 with m = t+i+j ≤ n, choose m common labels. Allow at most i omissions from these labels in A and at most j in B. Every other label is free. Multiply the two binomial probabilities of meeting these budgets. Keep all ties.

Write δ = 1−p−q. If **t = 1**, **min(p,q) ≤ 2/5**, **p+q ≤ 7/8** or **t ≥ 2+3/(28δ)**, the largest such product is the answer. Exactly the winning blocks on arbitrary common labels attain it.

Otherwise include the additional entries specified by `Allowed` and `extra`. For each permitted core length L and tail length d, enumerate the integer heights on the d-dimensional cube. On trace X, A allows f(X) core omissions. For B use L−t−f(Xᶜ). Negative budgets reject the entire slice. Take the largest product in the combined table. Start with every winning block or layout on disjoint core and tail labels and close under the inverse shifts described in the proof, including zero moves. This gives precisely all maximizers. Every non-block winner uses strictly fewer than 1/(2δ²) active labels. The table can be large.

## Why the extra entries matter

We initially guessed that the best block always wins. **Theorem 2** ([CrossBiased.theorem_two](Solution.lean)) shows why Theorem 1 needs the rest of the table. The block guess arose in our work on Frankl and Tokushige’s question.

Take m core labels and two extra labels. Put h = (m+t−1)/2, with m and t−1 of the same parity. Both rows accept sets with more than h core labels and reject those with fewer. At exactly h, A requires at least one extra label and B requires both. This tie rule adapts the second fixed-rank construction of [Bulgakov, Kozachinskiy and Vyalyi, pp. 5–6](https://arxiv.org/pdf/2102.10277v1#page=5). At t = 2 we remove their size restrictions. For larger t we change the core threshold.

- **23 labels.** With m = 21, t = 2, p = 14/29 and q = 1/2 − 10⁻⁷ the pair beats all 253 ordered block budgets that fit.
- **Every fixed t ≥ 2.** Let C = t−1, p = 1/2 − (2C+1)/(4m) and q = 1/2 − (2C−1)/(4m). For all sufficiently large m of the stated parity the pair beats even the best block of unrestricted length. If W is its score and b is that unrestricted maximum, then m(W−b) tends to 1/(8π).

Thus every maximizing pair in these instances is a non-block. The examples themselves need not attain the maximum.

## Scope and prior work

Frankl and Tokushige ask Problem 12.11 in [Extremal Problems for Finite Sets](https://doi.org/10.1090/stml/086), §12.3, p. 75. Gupta, Mogge, Piga and Schülke ask the product question for given measures in [§4, (4.1), p. 11](https://arxiv.org/pdf/2010.11928v2#page=11). This is a partial answer to those questions. More than two families, other measures and biases at or above half are outside the theorem.

[Borg, Theorem 1.3](https://arxiv.org/abs/1512.09108v1) proves a common t-star optimum under decay and compression hypotheses. For our weights the decay test holds when both biases are at most 1/(t+1+u) for some u ≥ 0 with u > (6−t)/3. Indeed each successive weight ratio is (1−p)/p or (1−q)/q.

For t = 1 see [Chang, Liu and Liu](https://arxiv.org/abs/2607.21589v2) and [Wu and Feng](https://arxiv.org/abs/2607.26871v1). The proof here adapts the odds argument of the latter. [Wu and Feng](https://arxiv.org/abs/2608.29512v1) also treat the small-bias star range. The earlier equal-bias library below includes the fixed-dimension optimum. See [metadata](formalization.yaml) for exact locators and related Lean work. Novelty remains unsettled.

## Verify

Use Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From the [repository root](https://github.com/wispiANt/lean-proofs), run

```sh
(cd cross-biased && lake exe cache get)
scripts/check-challenge.sh cross-biased
(cd cross-biased && lake build)
python3 -I scripts/axiom-probe.py cross-biased
scripts/verify-comparator.sh cross-biased
```

Use Python with PyYAML and a Linux environment supporting Bubblewrap. Challenge contains both statements with one intentional placeholder each. Solution imports the proof library independently.

## Provenance

| Files | Origin and changes |
|---|---|
| CrossBiased/Shift.lean, Cube.lean, Curve.lean, Star.lean, Reverse.lean | Adapted from [LST at 6edad83d](https://github.com/wispiANt/lean-proofs/tree/6edad83d33810ad7c6a44effe5f5b983a7c74fa2/lee-siggers-tokushige/LST), Apache-2.0. Shift also draws on Basic and Sections. The corresponding files change the namespace, specialize sections and shifts, allow different biases in the product induction and allow distinct boundary ranks in the reversal argument. |
| Lake files, comparator.json | [Repository layout](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), Apache-2.0. Project-specific library and theorem names. |
| Remaining Lean files | Written for this problem. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is an Apache-2.0 dependency. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
