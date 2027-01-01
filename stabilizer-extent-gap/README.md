# The exponential rate of the stabilizer extent gap

For a unit vector, the stabilizer extent $\xi$ is the square of the least total absolute coefficient in a complex stabilizer decomposition. Let $G_n$ be the maximum of $\xi(u)\xi(v)/\xi(u\otimes v)$ over pairs of unit $n$-qubit inputs. All joint stabilizers are available in the denominator.

For every $n\ge1$ this package proves

$$
2^{n-4(10^{80}+6)\sqrt n}\le G_n\le\frac{9604\cdot 2^n}{(n+1)^2}.
$$

Consequently $G_n^{1/n}\to2$ and $G_n/2^n\to0$. The exponential rate is sharp. The bounds differ by a factor of $2^{O(\sqrt n)}$, leaving the order of $G_n$ up to constant factors open. Averaging proves the existence of a cubic sign state whose tensor square witnesses the lower bound. For $1\le n\le(4(10^{80}+6))^2$ the displayed lower bound is at most one, already implied by a basis-state pair. The upper bound depends only on the smaller width.

[Qingyun Qian, PC-004517, Theorem 2](https://github.com/QingyunQian/OpenProblemHunter/blob/2db8f033231fd5b85103f443cc15eb871e1f177a/problems/PC-004517-stabilizer-fidelity-multiplicativity/proof.md) gives $G_n>2^{n-2d}$ for $n\ge116$ and $d=\lceil(10n^2)^{1/3}\rceil+5$ by taking the reciprocal of the extent estimate for two copies of a cubic sign state. Together with the elementary slice bound $G_n\le 2^n$, this estimate already gives $G_n^{1/n}\to2$ (see Section 11 of the companion proof). The present proof improves the asymptotic exponent loss from order $n^{2/3}$ to order $\sqrt n$ and gives the inverse-square upper bound. The larger constant in the new lower estimate matters at finite widths.

## Question and scope

Arne Heimendahl, reporting joint work with Felipe Montealegre-Mora, Frank Vallentin and David Gross, asks how large the gap can get in [Oberwolfach Report 49/2021, p. 2682, Open questions](https://ems.press/content/serial-article-files/46927#page=18). The printed question repeats the first factor. We use one extent from each input, consistent with submultiplicativity. The ratio, equal-width maximum and asymptotic targets specify our interpretation. The [companion proof](informal-proof.md) gives the mathematical argument and credit. Priority is unknown.

The formal dictionary uses the binary affine-phase characterization, with global phases absorbed into coefficients. The proof takes this as its definition. It does not formalize a separate equivalence to the Pauli description. The finite sample spaces, overlap estimates and asymptotic deductions are proved in Lean without numerical experiments.

| Declaration in Solution.lean | Result |
|---|---|
| `ExtentGap.bounds` | Both explicit inequalities for positive widths |
| `ExtentGap.unequalWidths` | Upper estimate at the smaller width for any pair, including zero width |
| `ExtentGap.limits` | Both limits |
| `ExtentGap.maximum` | Attainment of the supremum at every width |

## Verify

Use Lean `v4.35.0-rc2` and [mathlib at 065356127b1dc0016f66b7283ce0ce2c4055aa55](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). From the [repository root](https://github.com/wispiANt/lean-proofs) with the dependencies installed, run

```sh
python3 -I scripts/check-lean-sources.py
(cd stabilizer-extent-gap && lake exe cache get)
bash scripts/check-challenge.sh stabilizer-extent-gap
(cd stabilizer-extent-gap && lake build)
python3 -I scripts/axiom-probe.py stabilizer-extent-gap
bash scripts/verify-comparator.sh stabilizer-extent-gap
```

Challenge.lean contains only the independent definitions and four deliberate comparison stubs. Solution.lean imports the proof library. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Provenance

| Files | Origin and changes |
|---|---|
| ExtentGap.lean, ExtentGap/*.lean | Original development for this question. Imports Lean and mathlib. No external proof files copied. The limits use `root_of_normalized` and `limits_of_bounds` in ExtentGap/Limits.lean. |
| Challenge.lean, Solution.lean, comparator.json | Package-specific parallel statements, proof wrappers and target inventory. |
| lakefile.toml, lean-toolchain, lake-manifest.json | Project settings and Lake dependency resolution for the pin above. |
| README.md, informal-proof.md, formalization.yaml | Written for these results. The repository root Apache-2.0 license applies. |

## Related formalizations

Google DeepMind’s formal-papers projects prove tensor submultiplicativity in [`stabilizerExtent_tensor_le`](https://github.com/google-deepmind/formal-papers-2024/blob/fa87d36320a2618e0579d4e98164f5dd451ec118/arxiv/2409.06659/Papers/arxiv_2409_06659/StabilizerExtent.lean) and compute the extent of the T state in [`stabilizerExtent_tState`](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2103.09999/Papers/arxiv_2103_09999/StabilizerExtent.lean). Submultiplicativity gives a lower bound of one for the ratio. The estimates here concern its maximum over pairs.

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

This is the project-wide roster.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
