# Cross-intersecting families at the critical sum

How large can a product of biased measures be when every choice of one set from each family has at least $t$ elements in common? Each of the $r\ge2$ families lives on the same $n$ labels. In row $i$, each label is included independently with probability $0<p_i<1$. We study $q_i=1-p_i$ with $\sum_i q_i=1$, for fixed $t\ge1$.

Frankl and Tokushige ask for the maximum $M_n$ at fixed $n$ and arbitrary biases in [*Extremal Problems for Finite Sets*](https://doi.org/10.1090/stml/086), §12.3, Problem 12.11, p. 75 (2018). We read the question in transcription. This package gives a **partial answer**. It determines the limit $M$ on the critical hyperplane. General finite maxima and other bias regimes remain outside these two statements.

| Result | Content |
| --- | --- |
| [Critical.large](Critical/Large.lean) | For $t\ge r$ the limit is a Gaussian maximum, the offsets are unique and every finite product is strictly smaller. Rounded block families approach it. |
| [Critical.all](Critical/All.lean) | For all $t\ge1$, optimizing scores on $k$ labels gives a lower bound with explicit binomial error. Every feasible table has realizing families in the limit. |

The [theorem index](THEOREMS.md) lists the supporting results. For the definitions and all quantifiers see [Statements](Critical/Statements.lean). For a derivation and a map of the supporting results see [the proof guide](informal-proof.md). The finite certificate is a mathematical criterion. There is no verified executable interval search in this package.

## Related results

The [positive-drift theorem](https://github.com/wispiANt/lean-proofs/tree/b69371785baa3823f46c8fb8cc584c3c501b9a66/positive-drift-product) deals with $\sum_i q_i>1$. Its drift-dependent estimates do not apply here. For $t=1$, Chang, Liu and Liu proved the common-star bound for [common $p\le (r-1)/r$, Theorem 1.1](https://arxiv.org/abs/2606.15618v1), and then for [all $p_i\le (r-1)/r$, Theorem 1.9](https://arxiv.org/abs/2607.21589v2). On the critical hyperplane these inequalities force $p_i=(r-1)/r$ for every row. In this case the exact finite product for $n\ge1$ is $((r-1)/r)^r$.

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/829bf655c57354b315b04986a4be2a6d4e7388a4/PaperLib/Combinatorics/SetFamily/CrossIntersectingTuple.lean) proves this equal-bias bound and the matching star construction in Lean. The [metadata](formalization.yaml) lists related formal results. Novelty is unknown.

## Provenance

The project and reused Lean sources are licensed under [Apache 2.0](LICENSE).

| Local files | Origin and changes |
| --- | --- |
| Critical/Basic.lean and the corresponding statement definitions | Extracted from [positive-drift-product/Challenge.lean](https://github.com/wispiANt/lean-proofs/blob/b69371785baa3823f46c8fb8cc584c3c501b9a66/positive-drift-product/Challenge.lean). Retained the finite family, measure and product primitives. |
| Critical/Shift.lean | Combined selected definitions and proofs from [Many](https://github.com/wispiANt/lean-proofs/tree/b69371785baa3823f46c8fb8cc584c3c501b9a66/positive-drift-product/Many) files Union, Prefix, Weight, Shift and Sections. Reduced imports and scope and updated rewrite names. |
| Other Critical modules | Developed for this problem. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is a separate dependency. |
| Project layout | Follows the [positive-drift package](https://github.com/wispiANt/lean-proofs/tree/b69371785baa3823f46c8fb8cc584c3c501b9a66/positive-drift-product). |

The adapted modules come through [unequal-bias](https://github.com/wispiANt/lean-proofs/tree/aca0f3d62fcecd01d8f77e482754a68e93530b56/unequal-bias) and [biased-many](https://github.com/wispiANt/lean-proofs/tree/c8c8678908e28698bc4533ba47be4830cf580685/biased-many/Many). Earlier shifting and weight code is in [erdos-frankl-cross/EF](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68ce496eb5c167da60a756ea96177bf6/erdos-frankl-cross/EF).

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Run the following from this directory.

```sh
lake exe cache get
lake build Critical.Large
lake build Critical.All
lake build
```

The [repository root](https://github.com/wispiANt/lean-proofs) provides additional checks. Use the dependencies from its CI workflow.

```sh
scripts/check-challenge.sh critical-sum-product
python3 -I scripts/axiom-probe.py critical-sum-product
scripts/verify-comparator.sh critical-sum-product
```

Solution imports only the proved library. The two declaration holes in the standalone Challenge specify the comparison targets.
