# Four-factor noncommutative AM–GM for unitarily invariant norms

Let $A_1,\ldots,A_n$ be positive semidefinite matrices of the same finite size over
the real or complex numbers, with $n\ge4$. Write $S=\sum_i A_i$ and let $F_4$ sum
$A_iA_jA_kA_l$ over ordered quadruples of pairwise distinct labels. For every
seminorm $N$ invariant under independent unitary multiplication on both sides,

$$
N\!\left(\frac{F_4}{n(n-1)(n-2)(n-3)}\right)
\le N\!\left(\left(\frac Sn\right)^4\right).
$$

The left matrix is the mean product under uniform sampling without replacement.
Independent sampling gives the right matrix. Both averages are taken **before**
applying the seminorm. Equal matrices may occur at different labels. The real
case uses orthogonal invariance. No commutation or invertibility is required.

## Statements and scope

[Challenge.lean](Challenge.lean) states all four targets in a single file
with only Mathlib imports. Its ordered count names the auxiliary numeral
proofs explicitly to match the solution.
[Solution.lean](Solution.lean) imports the proofs. Write
$c=(n-1)(n-2)(n-3)/n^3$ and let $K_k$ sum the largest $k$ singular values,
truncating at the dimension.

| Declaration | Conclusion | Proof |
| --- | --- | --- |
| `UI4.four_factor_norm` | The displayed seminorm inequality | [Result](Four/Result.lean) |
| `UI4.four_factor_ky` | $K_k(F_4)\le c K_k(S^4)$ for every natural $k$ | [Result](Four/Result.lean) |
| `UI4.four_factor_eq_iff` | Equality for $k$ at most the dimension exactly when a maximizing rank-$k$ spectral subspace of $S$ has common action | [Result](Four/Result.lean) |
| `UI4.relative_sandwich` | $-c\lVert S\rVert^3 S\le F_4\le c\lVert S\rVert^3 S$ in Löwner order, using the operator norm | [Sandwich](Four/Sandwich.lean) |

Common action means $A_iP=SP/n$ for every label, where $P$ is the orthogonal
projection onto the subspace. It must commute with $S$ and satisfy
$\operatorname{tr}(PS^4)=K_k(S^4)$. At a tie one may choose a subspace of the
tied eigenspace. This characterizes equality for a single prefix. The
[proof guide](informal-proof.md) explains both size ranges and the sharp constants.

## Questions and prior results

[Recht and Ré, §3, p. 6, Conjecture 3.1, (3.1)](https://arxiv.org/pdf/1202.4184v1)
ask for the operator norm comparison. [Lai and Lim, §1, p. 5609, after (1)](https://proceedings.mlr.press/v119/lai20a/lai20a.pdf#page=2)
ask about other norms. This package addresses product length four for every
sample size $n\ge4$. Their counterexample concerns length five at $n=5$.
The comparison of expected Gram matrices is a separate question.

At length four, [Zhong, Theorem 1.2](https://doi.org/10.3934/fam.2026008)
covers the operator norm for $n\ge8$. [Eriksson, Theorems 1.1–1.2](https://airr.science/papers/ARR-2026-19FR723G7D8K9VWA/versions/v1/)
gives operator bounds for all $n\ge4$. His [sharp-constant manuscript](https://airr.science/papers/ARR-2026-5YG0TT1H3V9EP97Z/versions/v1/)
also treats the identity-weighted bound. Those lower constants and the one
here have different meanings. Here the weight is $S$ itself.
The abstracts of [Exact Low-Length Recht–Ré Inequalities](https://doi.org/10.5281/zenodo.21709239)
and [He](https://doi.org/10.5281/zenodo.25621995) also report operator results.
Their proof details have not been verified here. Related operator certificates
are described in the [Horizonfocus report](https://github.com/Horizonfocus/recht-re-m4/tree/4982457e69fa06d47fd0da4cc7278977f7316b86)
and [ipitchford project](https://github.com/ipitchford/exact-low-length-recht-re-inequalities/tree/df3cb842014210eba99d1971be48aa079367feac).
The latter two comparisons rely on the project descriptions.

For unrestricted lengths, [De Sa, §2.1, Statement 1](https://proceedings.neurips.cc/paper/2020/file/42299f06ee419aa5d9d07798b56779e2-Paper.pdf)
gives explicit counterexamples. A consequence of his formula at length and
sample size 40 is that the inequality fails simultaneously for all
nonzero two-sided invariant seminorms in that dimension. The independent average is $I$. The distinct-label average has
eigenvalues $\lambda=\operatorname{Re}(1+i/\sqrt{39})^{40}>1$ and
$1+(\lambda-1)/39>1$. Thus every singular value exceeds one. This
deduction is background, outside the Lean targets.

The four-factor operator bound controls the first prefix.
The previous [operator norm package](https://github.com/wispiANt/lean-proofs/tree/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/noncommutative-amgm-four-factors)
also treats projection sums and reductions. Here every prefix is controlled
without a restriction on $S$. The seminorm conclusion follows by Ky Fan
dominance. Prefix equality and the relative order bounds are separate
conclusions. Priority for these extensions is unknown.

## Related Lean work

[HABAI182](https://github.com/HABAI182/recht-re-m4/tree/36cd145e87dd2099d10a62d882464832fb299ac5)
covers the complex operator comparison for all $n\ge4$.
The two lowrank projects cover a large-sample operator case and a restricted
near-identity case. TauCeti proves a general Fan dominance implication.
Eriksson supplies arithmetic certificates.
[The metadata](formalization.yaml) lists revisions and declarations for
these source comparisons. The external projects were not replayed here.

## Verify

Use Lean and Lake from [lean-toolchain](lean-toolchain) and the dependency
revisions in [lake-manifest.json](lake-manifest.json). The pinned Lean version
is 4.35.0-rc2 and the Mathlib commit is
`065356127b1dc0016f66b7283ce0ce2c4055aa55`. From this directory run

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
../scripts/check-challenge.sh .
lake build
lake env lean Audit.lean
```

The challenge has four intentional `sorry` placeholders. The solution is built
separately. [Audit.lean](Audit.lean) checks the solution's dependencies and
prints axiom reports. The finite certificate proofs can take considerable time
on a cold build. Python is unnecessary for the Lean proofs.

From the [repository root](https://github.com/wispiANt/lean-proofs),
with PyYAML and Bubblewrap installed and user namespaces enabled, run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py four-factor-invariant-norms
scripts/verify-comparator.sh four-factor-invariant-norms
```

The comparator configuration lists all four statements. To rebuild the
generated Lean witnesses in a disposable copy of this directory, install
Python 3 and SymPy and run `python3 -B reproduction/regenerate.py`. This
overwrites generated sources using the bundled integer tables. Compare the
result with the original files and repeat the Lean build. The tables supply
data. Lean verifies positivity and polynomial identities.

## Reuse and license

The source of the reused code is the Apache-2.0
[four-factor operator norm formalization](https://github.com/wispiANt/lean-proofs/tree/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/noncommutative-amgm-four-factors)
at `623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e`.

| Material | Provenance |
| --- | --- |
| Modules in `Cubic/`, `Norms/`, `Recht/`, `UI3/`, `UI4/`, `Zhang/` and `Recht.lean` | 58 files from that revision with the original text and notices. They include spectral restoration, dominance and sharpness results. |
| Spectral ordering and dominance | The inherited files adapt [Freewan–Hayajneh](https://github.com/wispiANt/lean-proofs/tree/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/weighted-freewan-hayajneh/FH) (Order, Volume, Prefix and Dominance) and [Bourin](https://github.com/wispiANt/lean-proofs/blob/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/bourin-monotone-pair/Bourin/Dominance.lean). |
| [Reproduction](reproduction), [Audit](Audit.lean) and [Challenge](Challenge.lean) | Includes predecessor witness data, adapted generators and audit, and the statement definitions with an explicit count. |
| [Four](Four) | The general comparison, equality and relative bounds with their supporting certificates. |

See [LICENSE](LICENSE) and [formalization.yaml](formalization.yaml).

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the four theorem statements, their mathematical definitions, the solution proofs and the build configuration. The two initial reviews did not cover the single-file Challenge layout or the revised proof guide. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
