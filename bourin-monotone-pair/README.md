# Sharp constant 2 in Bourin's monotone-pair inequality for normal matrices (Cao's Question 6.4)

**Theorem.** Let A, B be a monotone pair of positive semidefinite n × n complex matrices (a common orthonormal eigenbasis in which both eigenvalue lists are nondecreasing) and let Z be normal. Then

- **Ky Fan norms.** ‖AZB‖₍ₖ₎ ≤ 2 ‖ZAB‖₍ₖ₎ for every k, where ‖·‖₍ₖ₎ is the sum of the min(k, n) largest singular values; and ‖AZB‖₁ ≤ √3 ‖ZAB‖₁ for the trace norm.
- **Symmetric gauges.** N(s(AZB)) ≤ 2 N(s(ZAB)) for every symmetric gauge N of the singular values (seminorms allowed).
- **Sharpness.** For each fixed k ≥ 1, no constant below 2 works in all dimensions, even for Hermitian Z; so 2 is the least universal constant for each Ky Fan k-norm.

Through von Neumann's description of unitarily invariant norms (not formalized, see below), this gives ‖AZB‖ ≤ 2 ‖ZAB‖ for every symmetric (unitarily invariant) norm and every normal Z, with 2 optimal. It answers Sen Cao's Question 6.4 (C_sym = 2) in the affirmative.

The [companion package](../cao/) proves the bound directly for two-sided unitarily invariant matrix norms in `Bourin.cao`. The present package proves the symmetric-gauge bound and sharpness.

**Source.** J.-C. Bourin, [*A Journey into Matrix Analysis*](https://arxiv.org/abs/2307.03064v1), arXiv:2307.03064v1 (2023). Monotone pair, [printed p. 13](https://arxiv.org/pdf/2307.03064v1#page=13): "A pair (A, B) in M⁺ₙ is called a monotone pair if A = f(C) and B = g(C) for two non-decreasing functions f(t), g(t) and some C ∈ M⁺ₙ." Conjecture A, [printed p. 14](https://arxiv.org/pdf/2307.03064v1#page=14): "Let Z ∈ Mₙ be a normal matrix. If (A, B) is a monotone pair in M⁺ₙ, then, for all symmetric norms, ‖AZB‖ ≤ √2 ‖ZAB‖." Bourin records there that E. Ricard proved the inequality with the constant 8. The question goes back to Bourin, [*Some inequalities for norms on matrices and operators*](https://doi.org/10.1016/S0024-3795(99)00024-5), Linear Algebra Appl. 292 (1999), 139–154, and is recalled in Bourin and Zhang, [*Matrix triangle inequalities: past, present, and future*](https://doi.org/10.1142/S0129055X26500236), Rev. Math. Phys. (2026) (Remark 3.17 of arXiv:2610.30538v1).

The constant √2 is false. Sen Cao, [*Disproof of Bourin's 1999 Norm Inequality Conjecture and Sharp Universal Constants*](https://doi.org/10.5281/zenodo.24632884) (Zenodo, 2026), gives a 4 × 4 counterexample for the operator norm (Theorem 2.1); a staircase family showing that every universal constant is at least 2 for the operator norm and for each Ky Fan k-norm (Theorem 3.2, Corollary 3.3); and the upper bounds 2 for the operator norm, 2 for all symmetric norms when Z is Hermitian, and 2√2 for all normal Z (Theorem 6.1). Zixuan He, [*A four-dimensional real symmetric counterexample to Bourin's Conjecture A*](https://doi.org/10.5281/zenodo.24776509) (Zenodo, 2026), gives another counterexample. Cao's paper ends with Question 6.4: "Let C_sym be the smallest universal constant such that ‖AZB‖ ≤ C_sym ‖ZAB‖ holds for all n ≥ 1, all (possibly non-Hermitian) normal Z ∈ Mₙ, all monotone pairs (A,B) ∈ M⁺ₙ, and all symmetric norms ‖·‖. By Theorem 6.1, C_sym ∈ [2, 2√2]. Does C_sym = 2 hold for all normal Z?"

This package proves the upper bound 2 for all normal Z in every Ky Fan norm and every symmetric gauge; with Cao's lower bound this answers Question 6.4. Cao's Theorem 6.1(1) bounds ‖AZB‖₍ₖ₎ by 2 ‖(ZAB) ⊕ (ZAB)‖₍ₖ₎. Our bound replaces that right side with 2 ‖ZAB‖₍ₖ₎. The two agree for k = 1 and can differ for k > 1. The trace-norm bound √3 improves Cao's trace-norm constants (2√2 for normal Z, 2 for Hermitian Z); it is not claimed to be sharp, and whether √2 holds for the trace norm is left open. The lower bound `sharp_hermitian` formalizes Cao's staircase. The upper bound adapts two ideas of Cao's Section 6: a compression built from the harmonic-mean functions sx/(s + x), and a contraction that uses the identity |ZAB| = |(ABZ)*| for normal Z. Our literature search (arXiv, DataCite and Zenodo, OpenAlex citation lists, GitHub, MathOverflow, formal-conjectures, openai/math and the Palomar registry, as of December 2026; Semantic Scholar was unreachable, so the search is not exhaustive) found no other answer to Question 6.4 and no earlier formalization. This is not a claim of priority. See section 9 of [the informal proof](informal-proof.md).

**Adaptations of Sen Cao’s proof.** Both rows refer to [Cao’s paper](https://doi.org/10.5281/zenodo.24632884), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

| Lean files | Source | Adaptation |
|---|---|---|
| `Bourin/Sharp.lean` | Theorem 3.2 and Corollary 3.3 | Interleaved copies of the staircase and explicit test frames for each fixed positive k |
| `Bourin/Scalar.lean`, `Bourin/Multiplier.lean`, `Bourin/Frames.lean` | §6, Lemmas 6.2–6.3 and Theorem 6.1 | Harmonic-mean compression and paired frames using the shared modulus, with scalar bounds that avoid doubling ZAB |

**Proof idea.**

1. *Ky Fan norms by frames.* The Ky Fan k-norm of X is the largest value of Re tr(R*XS) over contractions R, S with squared Frobenius norm at most k. Splitting each singular value at a threshold t and using Bessel's inequality shows that this is the sum of the min(k, n) largest singular values.
2. *Paired expansions.* Work in the common eigenbasis, with D = AB diagonal. Since Z is normal, (DZ)(DZ)* = (ZD)*(ZD), so DZ and ZD have singular expansions with the same singular values s_j and a shared family of vectors w_j: DZ = Σ s_j w_j u_j*, ZD = Σ s_j v_j w_j*.
3. *A scalar mixture.* Assume for now that all a_i and b_i are positive. With x_i = (a_i b_i)², a finite nonnegative mixture H(x) = Σ c_w x/(x + w), with companion P(x) = Σ c_w xw/(x + w)², is built one interval at a time. With p_i = P(x_i)/H(x_i) and m_i = min(p_i, 1 − p_i), both H(x_i)/b_i² and its reciprocal are at most 1 + 2m_i. A packing argument on the images of the intervals in [0, 1] gives this bound.
4. *Two multipliers.* The identity d_i F_i F_j + d_j G_i G_j = d_i F_j, for F = x/(x + w) and G² = F(1 − F), writes AZB as a sum of diagonal compressions of DZ and of ZD. The vector families cost little: the shared vectors w_j at most 4/3, the two others together at most 9/4, and every column at most 2.
5. *Main estimate.* Testing against frames, with Young's inequality at weights 3√3/4 and 4√3/9, gives ‖AZB‖₍ₖ₎ ≤ 2kt + √3 Σ_j (s_j − t)₊ for every t ≥ 0. For 1 ≤ k ≤ n, taking t = s_k, the kth largest singular value, gives the factor 2; for k > n take t = 0, and k = 0 is trivial. Taking t = 0 and k = n gives √3 for the trace norm. Adding ε to both eigenvalue lists covers zero eigenvalues, and a change of basis covers general monotone pairs.
6. *Symmetric gauges and sharpness.* A supporting functional of the gauge (Hahn–Banach) and a decomposition into level sets reduce any symmetric gauge to the Ky Fan inequalities. For the lower bound, k interleaved copies of a staircase of size 2m give a Hermitian Z with ‖ZAB‖₍ₖ₎ ≤ k(1 + 1/m) and ‖AZB‖₍ₖ₎ ≥ k(2 − 1/m).

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions the statements need (matrices `Mat n`, diagonal matrices `D`, contractions `Frame`, the variational Ky Fan norm `ky`, the singular values `singular`, `MonotonePair`, symmetric gauges `Gauge`) and the six statements, with deliberate proof placeholders.
- `Solution.lean`: imports the library, whose theorems carry the statements of `Challenge.lean` verbatim.
- `Bourin.lean` and `Bourin/`: the proof library. `Frames` and `KyFan` give the Ky Fan formula and the paired expansions; `Scalar` builds the mixture and its packing bounds; `Multiplier` proves the main estimate `positive_split`; `Bounds` removes positivity and the basis; `Dominance` passes to symmetric gauges; `Sharp` proves the lower bound.

The six Comparator targets, all in the namespace `Bourin`:

| Target | Statement |
|---|---|
| `ky_formula` | `ky k A` is the greatest sum of at most k entries of `singular A` |
| `ky_trace` | `ky n A` is the sum of all singular values (the trace norm) |
| `bourin` | for a monotone pair A, B and normal Z: `ky k (A*Z*B) ≤ 2 * ky k (Z*(A*B))` for every k, and `ky n (A*Z*B) ≤ √3 * ky n (Z*(A*B))` |
| `symmetric` | for a monotone pair, normal Z and any `Gauge N`: `N (singular (A*Z*B)) ≤ 2 * N (singular (Z*(A*B)))` |
| `sharp_hermitian` | for k > 0, every C with `ky k (A*Z*B) ≤ C * ky k (Z*(A*B))` for all n, monotone pairs and Hermitian Z satisfies 2 ≤ C |
| `optimal` | for k > 0, 2 is the least such constant over all n, monotone pairs and normal Z |

`MonotonePair A B` asks for a unitary Q and nonnegative nondecreasing lists a, b with A = Q diag(a) Q* and B = Q diag(b) Q*. This is equivalent to Bourin's definition: diagonalize C with nondecreasing eigenvalues, or conversely take C = Q diag(0, 1, …, n − 1) Q*. `singular A` lists the square roots of the eigenvalues of A*A in eigenbasis order, unsorted; every statement is invariant under reordering. `ky k A` is defined variationally, and `ky_formula` identifies it with the Ky Fan k-norm, including k = 0 and k > n. `Gauge N` asks for nonnegativity, positive homogeneity, subadditivity and invariance under permutations and signs, so it also allows seminorms. The step from `symmetric` to unitarily invariant norms on matrices uses von Neumann's theorem, in its elementary direction: for such a norm, N(x) = ‖diag(x)‖ is a symmetric gauge and ‖X‖ = N(s(X)) by the singular value decomposition. That step is not formalized. Cao's C_sym = 2 combines `symmetric` (upper bound) with `sharp_hermitian` at k = 1 (the operator norm); it is not one Lean theorem.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The six Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the six Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Opus 5.5 double-checked the Lean formalisation against the mathematical statements and documentation.

**Review.** AI agents completed one read of the whole Lean package (statements, definitions, trust and the proof against the informal proof) and two literature reads (sources, quotations, theorem and page numbers, prior work). No human review. See `formalization.yaml`.

[Repository root](../)
