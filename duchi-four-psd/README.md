# Four draws from four positive semidefinite matrices

Take four labels carrying positive semidefinite matrices of the same size over
the real or complex numbers. Labels can carry equal matrices. For each ordered
word, take the Euclidean operator norm of the product, then average. Write
$D$ for the mean over all 24 permutations, $W$ for the mean over all 256 words
and $H=\frac14\sum_i\|A_i\|^4$.

## Results

**Four.Matrices.comparison** proves

$$
1024(W-D)\ge H-D\ge 0,\qquad D\le W.
$$

In positive dimension, $D=W$ exactly when there is a number $a\ge0$ and one
unit vector $x$ such that $\|A_i\|=a$ and $A_i x=ax$ for every label $i$.
This includes the zero tuple. In dimension zero equality always holds.

**Four.Matrices.stability** gives a consequence for $H=1$. If
$\epsilon=1024(W-D)<1$, then every norm differs from one by at most
$\sqrt\epsilon$. Some unit vector $y$ satisfies
$\|A_i y-y\|\le4\sqrt\epsilon$ simultaneously for the four labels.

See the [statements](Challenge.lean), [proof entry point](FourPSD/Conclusion.lean)
and [mathematical argument](informal-proof.md). The constant 1024 is sufficient.
Its optimality is not asserted.

## Question and previous work

[J. C. Duchi](https://proceedings.mlr.press/v23/duchi12/duchi12.pdf), COLT 2012,
p. 11.25, proposes the norm of a product in (3) as a test function for (2).
The outer norm of the nonnegative scalar expectation is redundant. This
project treats four draws from four labels and adds complex scalars, a
quantitative gap, equality and stability.

[Israel, Krahmer and Ward](https://arxiv.org/abs/1411.0333v4) treat up to three
draws. [Mantra Patel, Theorem 1](https://github.com/mantrakp04/research-papers/blob/c0505c4261045f1ab5760a024f1dfc4fb8f725a8/rank_one_four_matrix_note.md)
covers rank at most one for all unitarily invariant norms. Here the rank is
unrestricted and the norm is specifically the operator norm.
[De Sa, §2.3](https://papers.nips.cc/paper/2020/file/42299f06ee419aa5d9d07798b56779e2-Paper.pdf)
gives a counterexample for six draws from six labels.
[Liu, Theorem 6.1](https://arxiv.org/abs/2611.07649v1) gives counterexamples
for each fixed draw count of at least six and sufficiently many labels.
The [related formalization](https://github.com/wispiANt/lean-proofs/tree/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/duchi-expected-norm-amgm)
includes the projection case and counterexamples for four draws from five
or more labels. Its pairing of two orientations motivates the singular path
used here. Priority is unsettled.

## Provenance

| Files | Origin and use |
|---|---|
| FourPSD/ and the Lean entry points | Project proof and statement files under Apache-2.0. No import of the earlier Duchi library. |
| FourPSD/Tables.lean, Blocks.lean, Identity.lean, Signed.lean and Conclusion.lean | Project-generated integer witnesses, block expressions and proof applications. The kernel verifies the values and cancellations directly. No search software is required. |
| Lake configuration and comparator.json | Adapted from the [earlier project](https://github.com/wispiANt/lean-proofs/tree/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/duchi-expected-norm-amgm) under Apache-2.0 with new module and target names. |
| Imported library | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55), Apache-2.0, used unchanged. |

## Verify

Use Lean 4.35.0-rc2 and the pinned Mathlib revision above. From the
[repository root](https://github.com/wispiANt/lean-proofs), with the
repository's verification dependencies installed, run

~~~sh
(cd duchi-four-psd && lake exe cache get)
scripts/check-challenge.sh duchi-four-psd
(cd duchi-four-psd && lake build)
python3 -I scripts/axiom-probe.py duchi-four-psd
scripts/verify-comparator.sh duchi-four-psd
~~~

The two placeholders in Challenge.lean present the tasks to Comparator.
Solution.lean imports the proved declarations separately.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
