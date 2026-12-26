# Edge expansion and the spectral gap of doubly stochastic matrices

For every integer **n ≥ 2**, there is a real doubly stochastic matrix with spectral gap one and edge expansion at most 2/n. Conversely, every such matrix with positive gap has expansion at least its gap divided by 4n. Thus the dimension factor in [Jenish C. Mehta’s Question 2](https://arxiv.org/pdf/2301.08181v1) (printed p. 8) is necessary, even for doubly stochastic matrices.

Write Γ(n) for the infimum of expansion divided by gap over these positive-gap matrices. The [Lean proof](Solution.lean) establishes

$$
\frac{1}{15n} \le \frac{1}{4n} \le \Gamma(n) \le \frac{2}{n}.
$$

The bounds determine the order in n. The exact infimum and whether it is attained remain outside the claim.

## Reading the result

The [challenge](Challenge.lean) defines the problem independently of the solution. Rows and columns sum to one and entries are nonnegative. Expansion is the least outgoing mass per vertex over nonempty sets of at most half the vertices. To compute the gap, remove **one** occurrence of 1 from the complex characteristic roots with multiplicity, then minimize 1 minus the real part. Thus the two-state swap has gap 2 and the identity has gap zero. We exclude zero denominators.

The citation “Definition 4.1” in [Challenge.lean](Challenge.lean#L41) refers to Jenish C. Mehta’s [thesis, arXiv:2301.08181v1](https://arxiv.org/pdf/2301.08181v1), printed pp. 49–50. Definitions 2.2 and 2.3 (pp. 17–18) give the gap and expansion used in Question 2 (p. 8).

| Target | Conclusion |
|---|---|
| `Mehta.separation` | In each dimension a matrix has gap 1 and expansion between gap/(4n) and 2 gap/n. |
| `Mehta.gamma_upper` | Γ(n) ≤ 2/n. |
| `Mehta.gamma_lower` | Γ(n) ≥ 1/(4n). |
| `Mehta.question_two` | The two-sided estimate with Mehta’s lower constant 1/15. |

The [proof guide](informal-proof.md) explains the Chet witness and the general lower bound. [Spectral.lean](Spectral.lean) bounds the trace of a shifted inverse. [Cut.lean](Cut.lean) converts that estimate into an inequality for every cut.

## Verification

Use Lean 4.37.0 and [Mathlib b19a33d](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a). In this directory run

```sh
lake exe cache get
lake build
python3 scripts/generate.py | cmp - Chet/Certificates.lean
```

The four warnings for intentional target stubs belong to Challenge alone. Solution imports the proof library independently. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The certificate proofs can take several minutes. With Python, PyYAML, Ruby and bubblewrap installed, run the shared checks from the [repository root](https://github.com/wispiANt/lean-proofs).

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb mehta-expansion/formalization.yaml
scripts/check-challenge.sh mehta-expansion
python3 -I scripts/axiom-probe.py mehta-expansion
scripts/verify-comparator.sh mehta-expansion
```

## Credit and provenance

Jenish C. Mehta posed Question 2 in *Combinatorial and Algebraic Properties of Nonnegative Matrices*, [arXiv:2301.08181v1](https://arxiv.org/abs/2301.08181v1). Construction 4.27 and Theorem 4.30 (pp. 79–82) give the order 1/n argument conditional on Chet nonnegativity. The public Chet formalization proves that premise. Its targets Chet.conjecture437 and Chet.exists_construction concern signs and parameter existence. Here the orbit basis yields the characteristic polynomial, and Bernoulli’s inequality handles the odd-dimensional cut. The resolvent proof strengthens the lower constant from Theorem 1.2 and Lemma 4.2 in the doubly stochastic setting only. [Mehta and Schulman, Theorem 16](https://arxiv.org/abs/1909.12497v1), give a different family with gap one and expansion between 1/(6√n) and 1/√n. Priority for the bounds and proof methods is undetermined.

The related formalizations listed in [the metadata](formalization.yaml) include the generator gap in PaperLib and trace identities for Kemeny’s constant. Those comparisons help distinguish the real-part gap from a variational gap. The proof here estimates a shifted inverse directly and uses no hitting-time identity.

| Files | Origin and changes | Licence |
|---|---|---|
| Chet.lean, Chet/*.lean, scripts/generate.py, lean-toolchain, LICENSE | Unchanged from [wispiANt’s Chet package](https://github.com/wispiANt/lean-proofs/tree/bc850a113f23b1bee551d18dce51ab2cd98e88b1/chet). Chet.nonnegative and Chet.uniform_first supply the witness properties. The generator produces Chet/Certificates.lean for m = 1,…,127 with scale 2²⁵⁶. | Apache-2.0 |
| Solution.lean, Challenge.lean, Cut.lean, Spectral.lean, proof guide | This project. The orbit basis in Mehta.characteristic adapts Chet.trace_one in [Stationary.lean](https://github.com/wispiANt/lean-proofs/blob/bc850a113f23b1bee551d18dce51ab2cd98e88b1/chet/Chet/Stationary.lean). | Apache-2.0 |
| lakefile.toml, lake-manifest.json, comparator.json, formalization.yaml | Adapted from the same Chet package, with new project, modules, targets and metadata. Its configuration derives from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate/tree/0b86903f2555fa132465c8a5c4d9f16d9051a2e0). | Apache-2.0 |
| Mathlib imports | Fetched by Lake at the revision above. | Apache-2.0 |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
