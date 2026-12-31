# Greedy bases on uniform subsets

For $2\le r$ and $2r<n$, let $S_n$ or $A_n$ act on the $r$-subsets of $n$ letters. A base is a family of subsets whose pointwise stabilizer is trivial. Write $b$ for its minimum possible size. At every step, select any member of a largest orbit under the current stabilizer. Stop as soon as it is trivial.

**Every such run has length strictly less than $5b$.** This bounds the longest run, including all choices in a tie. The two Lean results are [CameronGreedy.symmetric_bound and CameronGreedy.alternating_bound](Solution.lean). The [proof](informal-proof.md) explains how a small orbit can force a decrease in the largest cell.

Peter J. Cameron asked whether one constant bounds the ratio of greedy length to minimum base size for all finite primitive permutation groups. Coen del Valle attributes the question to Cameron (1999) in [Greedy bases for primitive groups](https://ems.press/content/serial-article-files/51362#page=9), Conjecture 1, OWR 16/2025, pp. 697–698, [DOI 10.4171/OWR/2025/16](https://doi.org/10.4171/OWR/2025/16). Del Valle credits joint work with Sofia Brenner and Colva Roney-Dougal.

For $n\ge4r^2$, [del Valle and Roney-Dougal, Theorem 2.9, p. 7](https://arxiv.org/pdf/2503.23964v1#page=7) already give the sharper factor $17/10$. The two Lean results also cover the interval $2r<n<4r^2$ left out of their Theorem 1.2. Combining the results on paper gives factor 11 for all almost simple primitive groups with alternating socle. The general conjecture goes beyond these subset actions. For a separate case see [Huang and Roney-Dougal, Theorem 1, on diagonal type](https://arxiv.org/pdf/2605.16032v1). Priority for the subset bound in the intervening range is unknown.

## Statements

[Challenge.lean](Challenge.lean) includes two intentional statement placeholders. The solution imports its own identical definitions and supplies both proofs. The representation is the identity homomorphism for the symmetric group and subgroup inclusion for the alternating group. A group element acts by mapping the finite set of letters. The stabilizer fixes each selected subset setwise. Its orbit is the range of evaluation at the candidate. Every split of the list into a prefix, current choice and suffix must start with a nontrivial stabilizer and maximize the orbit cardinality. The last stabilizer must be trivial. A run itself witnesses that the infimum defining the minimum ranges over a nonempty set.

## Verify

Use Lean 4.36.0 with Mathlib at [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). Run from the [repository root](https://github.com/wispiANt/lean-proofs) with this folder installed.

```sh
(cd cameron-greedy && lake exe cache get)
scripts/check-challenge.sh cameron-greedy
(cd cameron-greedy && lake build)
scripts/verify-comparator.sh cameron-greedy
```

## Provenance

| Material | Origin and use |
| --- | --- |
| Lean declarations and proofs | Written for this project. The mathematical cell and ratio argument adapts §2 and Algorithm 2.1 of [del Valle and Roney-Dougal](https://arxiv.org/abs/2503.23964v1). No third-party Lean proof was copied. |
| Lake files, toolchain and Comparator configuration | Project configuration following the [repository layout](https://github.com/wispiANt/lean-proofs/tree/edc0fb5ae47b50fd1f8862c42c070c54777a46bc), Apache-2.0. The package name and theorem list are specific to this proof. |
| Dependencies | [Lean](https://github.com/leanprover/lean4/releases/tag/v4.36.0) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0. The manifest pins transitive dependencies. No dependency source is vendored. |

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/a530d936fc0a53e9ce478e3e6e5d33033104bbaf/PaperLib/GroupTheory/Perm/PermutationBase/Defs.lean) defines minimum base size using tuples. [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/20ae8a5501ee5723520886dcce0052971b6901a7/TauCeti/GroupTheory/GroupAction/Stabilizer/Chain.lean) relates group order to orbit sizes along a stabilizer chain. Neither result bounds the length of every greedy run. This project uses no code from either library.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
