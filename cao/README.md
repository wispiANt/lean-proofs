# Cao’s Question 6.4 for unitarily invariant matrix norms

Let A and B be positive semidefinite complex matrices with a common orthonormal eigenbasis in which both eigenvalue lists are nondecreasing. For normal Z and every complex matrix norm ν invariant under independent unitary multipliers on the left and right, **ν(AZB) ≤ 2 ν(ZAB)**. This includes singular matrices and dimension zero.

`Bourin.cao` extends the [earlier gauge theorem](https://github.com/wispiANt/lean-proofs/tree/2cce1fa4abad69b4cf955fde1b9b732e72d99967/bourin-monotone-pair) to norms given directly on matrices. For each fixed positive Ky Fan index the constant 2 is least across all dimensions, even with Hermitian Z. In contrast, the trace norm admits the upper bound √3. Sharpness for arbitrary individual norms is not asserted.

## Sources and credit

**Posers.** Sen Cao posed Question 6.4. Bourin posed the earlier Conjecture A.

**Prior mathematics.** J.-C. Bourin, [*A Journey into Matrix Analysis*](https://arxiv.org/abs/2307.03064v1), arXiv:2307.03064v1 (2023). Monotone pair, [printed p. 13](https://arxiv.org/pdf/2307.03064v1#page=13): "A pair (A, B) in M⁺ₙ is called a monotone pair if A = f(C) and B = g(C) for two non-decreasing functions f(t), g(t) and some C ∈ M⁺ₙ." Conjecture A, [printed p. 14](https://arxiv.org/pdf/2307.03064v1#page=14): "Let Z ∈ Mₙ be a normal matrix. If (A, B) is a monotone pair in M⁺ₙ, then, for all symmetric norms, ‖AZB‖ ≤ √2 ‖ZAB‖." Bourin records there that E. Ricard proved the inequality with the constant 8. The question goes back to Bourin, [*Some inequalities for norms on matrices and operators*](https://doi.org/10.1016/S0024-3795(99)00024-5), Linear Algebra Appl. 292 (1999), 139–154, and is recalled in Bourin and Zhang, [*Matrix triangle inequalities: past, present, and future*](https://doi.org/10.1142/S0129055X26500236), Rev. Math. Phys. (2026) (Remark 3.17 of arXiv:2610.30538v1).

The constant √2 is false. Sen Cao, [*Disproof of Bourin's 1999 Norm Inequality Conjecture and Sharp Universal Constants*](https://doi.org/10.5281/zenodo.24632884) (Zenodo, 2026), gives a 4 × 4 counterexample for the operator norm (Theorem 2.1); a staircase family showing that every universal constant is at least 2 for the operator norm and for each Ky Fan k-norm (Theorem 3.2, Corollary 3.3); and the upper bounds 2 for the operator norm, 2 for all symmetric norms when Z is Hermitian, and 2√2 for all normal Z (Theorem 6.1). Zixuan He, [*A four-dimensional real symmetric counterexample to Bourin's Conjecture A*](https://doi.org/10.5281/zenodo.24776509) (Zenodo, 2026), gives another counterexample. Cao's paper ends with Question 6.4: "Let C_sym be the smallest universal constant such that ‖AZB‖ ≤ C_sym ‖ZAB‖ holds for all n ≥ 1, all (possibly non-Hermitian) normal Z ∈ Mₙ, all monotone pairs (A,B) ∈ M⁺ₙ, and all symmetric norms ‖·‖. By Theorem 6.1, C_sym ∈ [2, 2√2]. Does C_sym = 2 hold for all normal Z?"

[Cao’s v1 manuscript](https://github.com/QinDanan/bourin-1999-conjecture/blob/39b81909660a02b3bf0444ae608a8e1679ec1b40/paper/Disproof_and_Sharp_Constants_for_Bourins_1999_Conjecture.pdf#page=12) poses Question 6.4 on p. 12. The proof uses Cao’s harmonic-mean compression and shared-modulus contraction. Cao’s staircase gives the lower bound. The upper bound removes the doubling of ZAB in Cao’s Theorem 6.1(1). See the [proof](informal-proof.md).

**Prior formalization.** The earlier package already proves all six targets below other than `cao`, including the √3 trace bound. The added target is a classical consequence of `symmetric`. Restrict the norm to real diagonal matrices to obtain a symmetric gauge, then apply the singular value decomposition. The Lean proof uses Tau Ceti’s representation theorem via `Bourin/Bridge.lean`.

## Lean statements

`Challenge.lean` defines the objects independently of `Solution.lean`. The seven Comparator targets use namespace `Bourin`.

| Target | Statement |
|---|---|
| `cao` | The matrix norm bound above |
| `ky_formula` | `ky k A` is the greatest sum of at most k entries of `singular A` |
| `ky_trace` | `ky n A` is the sum of all singular values (the trace norm) |
| `bourin` | for a monotone pair A, B and normal Z: `ky k (A*Z*B) ≤ 2 * ky k (Z*(A*B))` for every k, and `ky n (A*Z*B) ≤ √3 * ky n (Z*(A*B))` |
| `symmetric` | for a monotone pair, normal Z and any `Gauge N`: `N (singular (A*Z*B)) ≤ 2 * N (singular (Z*(A*B)))` |
| `sharp_hermitian` | for k > 0, every C with `ky k (A*Z*B) ≤ C * ky k (Z*(A*B))` for all n, monotone pairs and Hermitian Z satisfies 2 ≤ C |
| `optimal` | for k > 0, 2 is the least such constant over all n, monotone pairs and normal Z |

`MonotonePair A B` asks for a unitary Q and nonnegative nondecreasing lists a, b with A = Q diag(a) Q* and B = Q diag(b) Q*. This is equivalent to Bourin's definition: diagonalize C with nondecreasing eigenvalues, or conversely take C = Q diag(0, 1, …, n − 1) Q*. `singular A` lists the square roots of the eigenvalues of A*A in eigenbasis order, unsorted; every statement is invariant under reordering. `ky k A` is defined variationally, and `ky_formula` identifies it with the Ky Fan k-norm, including k = 0 and k > n. `Gauge N` asks for nonnegativity, positive homogeneity, subadditivity and invariance under permutations and signs, so it also allows seminorms.

Together, `cao` and the lower bound at k = 1 answer Question 6.4. This deduction uses the standard identification of the largest singular value with the operator norm. Lean states the least constant separately for each fixed positive Ky Fan index. Cao’s real symmetric staircase with positive definite pairs already suffices for the lower bound.

## Provenance

| Files | Source and changes |
|---|---|
| Bourin/ except Bridge.lean, Bourin.lean, Challenge.lean, Solution.lean, Lake files, comparator.json and documentation | [Earlier package](https://github.com/wispiANt/lean-proofs/tree/2cce1fa4abad69b4cf955fde1b9b732e72d99967/bourin-monotone-pair), Apache-2.0. Updated toolchain, dependency pins, real import, Matrix.mul_apply and ite names. Added bridge import, target and documentation. |
| Bourin/Bridge.lean | New coordinate transport, spectral reindexing and application of the gauge theorem. |
| TauCeti/ | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti), 29 unmodified files imported by the gauge representation, [Apache-2.0](LICENSE-TauCeti). Original headers and attribution retained. |
| Nested contributions in TauCeti/Analysis | [Kitware DKPS](https://github.com/AIQ-Kitware/aiq-dkps-formalization/tree/35568ca27606583a70b9474664b208581cb6d684) in InnerProductSpace and [KLS](https://github.com/human-ai-mathematics/kls-lean/tree/65810c73f9dd7945fc646ab484cb19d673f5291d) in Normed/Operator/Basic.lean, both Apache-2.0. Tau Ceti documents its adaptations in the files. The DKPS link is a reference snapshot. |

## Verify

Use Lean v4.36.0 and mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this directory run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) with this folder installed as `cao`, run

```sh
python3 -I scripts/check-lean-sources.py cao
scripts/verify-comparator.sh cao
```

Only the independent Challenge targets contain deliberate holes. The seven solution targets use propext, Classical.choice and Quot.sound.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The Lean formalization was independently reviewed by Claude Opus 5.5 and GPT-6.3 Astra.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. The version supplied to Opus had the same Lean files and build inputs as this release. The version supplied to Astra had the same Lean files and build inputs as this release.

No human review is claimed.
