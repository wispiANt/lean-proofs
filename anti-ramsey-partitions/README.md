# The anti-Ramsey number of set partitions

How many colours can the proper nonempty subsets of an $r$-element set use if every partition into at least two nonempty parts has two parts of the same colour? Write $ar^*(r)$ for this maximum.

For every integer $r\ge5$, with $m=\lceil r/2\rceil$, we prove

$$ar^*(r)=\binom{r-1}{m}+c(m).$$

Here $c(m)$ is the largest number of colours on the **nonzero residues** modulo $m$ that avoids a nonempty sequence of residues with pairwise distinct colours and sum zero. We set $c(1)=0$.

Ivan Janjić, Nina Kamčev and Tadej Petar Tukara ask for the upper bound in [Question 6.1, p. 14](https://arxiv.org/pdf/2612.30376v1#page=14) of *Anti-Ramsey problems for matchings, partitions and linear equations*. Their Theorem 4.3 gives the lower bound. Their Proposition 4.6 evaluates $c(m)$, a separate result outside this formalization. Proposition 4.7 gives a conditional upper bound for colourings that agree with their construction on the special sets of Definition 4.1. Its statement starts at $r=8$, while its proof starts with $m\ge5$. Priority is unknown.

Shuchao Li and Haojie Zheng report work on the question and expect a positive answer in [their concluding remarks, p. 18](https://arxiv.org/pdf/2612.34666v1#page=18).

| Declaration in [Solution.lean](Solution.lean) | Result |
| --- | --- |
| `ArStar.question_six_one` | Upper bound for every $r\ge5$ |
| `ArStar.theorem_four_three` | Lower bound for every $r\ge1$, extending the paper's domain to 1 and 2 |
| `ArStar.arStar_eq` | Equality for every $r\ge5$ |

[Challenge.lean](Challenge.lean) gives the definitions and statements. The [proof guide](informal-proof.md) explains the construction, cyclic orders for odd sizes, pair contraction for even sizes and the finite inequalities checked in Lean.

## Verify

Use Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the [repository root](https://github.com/wispiANt/lean-proofs) with Python 3, PyYAML, Ruby and bubblewrap available, run

```sh
FOLDER=anti-ramsey-partitions
ruby scripts/validate-formalization.rb "$FOLDER/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$FOLDER" && lake exe cache get)
scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

## Provenance and review

| Files | Origin and changes |
| --- | --- |
| `ArStar/*.lean`, `ArStar.lean`, `Solution.lean`, `Challenge.lean`, `Audit.lean` | Project code under the repository's Apache-2.0 licence, arranged as public Lean modules. The lower construction follows Theorem 4.3 of [Janjić, Kamčev and Tukara](https://arxiv.org/abs/2612.30376v1). The proof checks arbitrary partitions directly. |
| Lake files, toolchain and Comparator configuration | Project configuration and Lake dependency manifest. [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) is an imported Apache-2.0 dependency. No external proof code is vendored. |
| Documentation and metadata | Prepared for this package under Apache-2.0. |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The [AFTD project](https://github.com/rainwangphy/aftd/tree/4ce63d775e9a69081685de7268ba83f6b4b322d3/lean/AFTD/Kb/Tcs) also formalizes the two maxima. Its `anti_ramsey_partition_bipartition_color_eq` proves that complementary sets have the same colour when there is no rainbow bipartition. Its `is_rainbow_zero_sum_free_const` treats constant residue colourings. We use no code from that project.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Only comments changed in the Lean files. They now specify the degree and deficiency assumptions, the ranges and methods of the odd cases, and the attainment of c(m). The statements, proofs and build inputs stayed the same. No human review is claimed.
