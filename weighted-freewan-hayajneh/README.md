# The weighted Freewan–Hayajneh norm inequality for s, r ≥ 1 (Conjecture 3 of Freewan and Hayajneh, MIA 2024)

**Theorem.** Let m, n ≥ 1, let A₁, …, Aₘ and B₁, …, Bₘ be positive definite complex n × n matrices, and put A = Σ Aᵢ, B = Σ Bᵢ. Write X #ₜ Y = X^(1/2) (X^(−1/2) Y X^(−1/2))ᵗ X^(1/2) for the weighted geometric mean. If 0 ≤ t ≤ 1, s ≥ 1, r ≥ 1 and p > 0, then

    ‖ Σᵢ (Aᵢˢ #ₜ Bᵢˢ)ʳ ‖ ≤ ‖ (A^((1−t)srp/2) B^(tsrp) A^((1−t)srp/2))^(1/p) ‖

for every unitarily invariant norm (seminorms allowed). More precisely, for 0 ≤ k ≤ n the sum of the k largest eigenvalues of the left matrix is at most that of the right matrix, and the Ky Fan k-norm comparison holds for every natural k, using min(k, n) singular values. There is no condition on rp.

**Source.** Conjecture 3 of S. Freewan and M. Hayajneh, [*On a conjecture related to the geometric mean and norm inequalities*](https://doi.org/10.7153/mia-2024-27-15), Math. Inequal. Appl. 27(1) (2024), 193–200, [p. 195](https://files.ele-math.com/articles/mia-27-15.pdf#page=3): "Let Aᵢ, Bᵢ ∈ Pₙ for all i = 1, ···, m and let t ∈ [0,1]. Then |||Σᵢ₌₁ᵐ (Aᵢˢ ♯ₜ Bᵢˢ)ʳ||| ⩽ |||((Σᵢ₌₁ᵐ Aᵢ)^((1−t)srp/2) (Σᵢ₌₁ᵐ Bᵢ)^(tsrp) (Σᵢ₌₁ᵐ Aᵢ)^((1−t)srp/2))^(1/p)|||, for all p > 0, for all r > 0 and s > 0 such that sr ⩾ 1 and for all unitarily invariant norms." A restricted unweighted case is the t = 1/2 reading of Conjecture 3.7 of their preprint [*Norm inequalities involving geometric means*](https://arxiv.org/abs/2401.00337v1), arXiv:2401.00337v1, [p. 12](https://arxiv.org/pdf/2401.00337v1#page=12): "Let Aᵢ, Bᵢ ∈ Pₙ for all i = 1, · · · , m. Let 1 ≤ s ≤ 2. Then |||Σᵢ₌₁ᵐ (Aᵢˢ ♯ Bᵢˢ)ʳ||| ≤ |||((Σᵢ₌₁ᵐ Aᵢ)^((1−t)srp/2) (Σᵢ₌₁ᵐ Bᵢ)^(tsrp) (Σᵢ₌₁ᵐ Aᵢ)^((1−t)srp/2))^(1/p)|||, for all p > 0, for all r ≥ 1 such that rp ≥ 1 and for all unitarily invariant norms." The authors add: "The cases s ∈ (1, 2) remains open."

**Scope.** This is a partial answer to Conjecture 3, which is false in general. Colbrook (s = t = 1/2, r = 2), Kang ((s, r) = (2, 1/2) and (1/2, 2), t = 1/2) and Ma and Zhang (sr = 1 with s ≠ 1 and 0 < t < 1) give operator-norm counterexamples. All of them lie outside the region s, r ≥ 1 proved here.

- **Conjecture 3.7.** Its right side has an unbound t, while its left side uses the unweighted mean ♯ = ♯₁/₂. With m = n = 1 and B₁ = 1 the inequality reads a^(sr/2) ≤ a^((1−t)sr) for every a > 0, which forces t = 1/2. The paper's Theorem 3.6, which it cites for the case s = 2, is also at t = 1/2. Read this way, the package proves Conjecture 3.7, and in fact for every s ≥ 1 and without the condition rp ≥ 1. The other plausible reading, with ♯ₜ on the left, is Conjecture 3 on the same range; it is proved here too.
- **Known cases.** s = 1 (every t, r ≥ 1, p > 0) is Dinh's inequality (Math. Inequal. Appl. 19 (2016)), which extends a result of Dinh, Ahsani and Tam (Czechoslovak Math. J. 66 (2016)). For t = 1/2, r ≥ 1 and rp ≥ 1, the case s = 2 is due to Freewan and Hayajneh (Linear Algebra Appl. 670 (2023), with another proof in MIA 2024), and the case s ≥ 2 is Theorem 3.6 (p. 10) of arXiv:2401.00337v1. The trace-norm case for s ≥ 1 is Kang's (Zenodo, 2026; every t and p, and also r < 1 with sr ≥ 1). Kang also proves the inequality in every unitarily invariant norm for m = 1 and for commuting families. The single-pair case m = 1 already follows from Hiai, Linear Algebra Appl. 563 (2019), Proposition 5.1(a), restated in his 2026 paper (Linear Algebra Appl. 735), Theorem 3.1(e), and from Dinh, Ahsani and Tam (2016), Theorem 2.1. At t = 0 and t = 1 the inequality is the convex-power inequality of Bourin and Uchiyama (Linear Algebra Appl. 423 (2007)) for x^(sr).
- **Scope beyond the cited cases.** At t = 1/2, Freewan and Hayajneh's Theorem 3.3 and Lemmas 2.1, 2.6 and 2.8 (arXiv:2401.00337v1) together give the all-norm comparison for s, r ≥ 1 and srp ≥ 2. For arbitrary families with m ≥ 2, the ranges beyond these and the cases listed above are s > 1, r ≥ 1, p > 0 with either 0 < t < 1 and t ≠ 1/2, or t = 1/2 and srp < 2.

Ma and Zhang's record appeared on 15 December 2026, while this package was being prepared. Zhao, Positivity 28 (2024), article 33, cites the 2023 paper (its reference 7) and treats singular values and unitarily invariant norms of sums and products of matrices; its full text is paywalled and was not checked. Two Lean4Human repositories created on 11 December 2026 register Conjectures 2 and 3 as Lean targets; neither README claims a proof for s, r ≥ 1, and the one for Conjecture 2 reports a refutation with two pairs of 2 × 2 matrices. Our literature search (arXiv, Crossref, OpenAlex citations of the three Freewan–Hayajneh papers, DataCite and Zenodo, GitHub repositories and READMEs, MathOverflow; as of 15 December 2026) found no other proof for every unitarily invariant norm throughout the full range s ≥ 1, r ≥ 1, 0 ≤ t ≤ 1, p > 0 for arbitrary finite families. Semantic Scholar and OpenAlex were partly rate-limited, so the search is not exhaustive. This is not a claim of priority. See section 9 of [the informal proof](informal-proof.md).

**Proof idea.** Write Pₖ(X) for the product of the k largest singular values of X.

1. *Framed determinants.* Instead of exterior powers, bound |det(U*XV)| over all isometries U, V with k columns. These bounds multiply. If X is similar to a positive definite matrix D, a bound for X also bounds the product of the k largest eigenvalues of D. For interpolation, apply Hadamard's three-lines theorem to det(U* H^(xz) X L^(yz) V), a finite sum of exponentials bounded on the closed strip. Imaginary powers are unitary.
2. *Factorization.* With Tᵢ = Aᵢ^(−s/2) Bᵢˢ Aᵢ^(−s/2) and Zᵢ = Aᵢ^(s/2) Tᵢ^(t/2), one has Zᵢ Zᵢ* = Cᵢ := Aᵢˢ #ₜ Bᵢˢ, and both Aᵢ^(−s/2) Zᵢ Tᵢ^(−t/2) and Bᵢ^(−s/2) Zᵢ Tᵢ^((1−t)/2) are unitary. The row Z = [Z₁ … Zₘ] has ZZ* = C = Σ Cᵢ, and the block diagonal W = ⊕ Zᵢ has WW* = J = ⊕ Cᵢ.
3. *Product estimate.* Interpolating from W at 1/s, composing with the coisometries [A^(−1/2) Aᵢ^(1/2)]ᵢ and [B^(−1/2) Bᵢ^(1/2)]ᵢ, and interpolating once more from Z gives two factors X and Y. With w = srp, v = 1/(1 + w), a = (1−t)wv and b = twv, the powers of the Tᵢ cancel exactly and XY*·B^(b/2)A^(a/2) = A^(−a/2) C A^(a/2). This yields log Pₖ(C) ≤ (1 − 1/s) log Pₖ(J) + (1/w) log Pₖ(M), where M = A^((1−t)w/2) B^(tw) A^((1−t)w/2).
4. *Two prefix comparisons.* The k largest eigenvalues of J sum to at most those of C. Summation by parts and log x ≤ x − 1 then turn the product estimate into Σ_{j≤k} λⱼ(C) ≤ Σ_{j≤k} zⱼ with zⱼ = λⱼ(M)^(1/(rp)). A projection-mass argument and Young's inequality pass to Σ Cᵢʳ, and Σ_{j≤k} zⱼʳ is the Ky Fan k-norm of M^(1/p), the right-hand matrix.
5. *Norms.* A supporting functional of the norm on real diagonal matrices (Hahn–Banach), with summation by parts, turns the Ky Fan inequalities into the inequality for any unitarily invariant seminorm.

See [the informal proof](informal-proof.md).

**Files.**
- `Challenge.lean`: the definitions the statements need and the three statements, with deliberate proof placeholders. `Sq n` is the complex matrices indexed by a finite type `n`. `power X x` is the spectral real power, `geometric A B s t` is the expanded mean Aˢ #ₜ Bˢ, and `lhs` and `rhs` are the two matrices inside the norms. `desc` sorts a list in decreasing order with zero padding, `eigenSum k` is the sum of the k largest eigenvalues, and `singular` and `kyFanNorm k` are the singular values and the Ky Fan k-norm.
- `Solution.lean`: imports the library, whose theorems carry the statements of `Challenge.lean` verbatim.
- `FH.lean` and `FH/`: the proof library. `Power` bundles positive definite matrices with their complex powers. `Strip`, `Product` and `Volume` prove the framed determinant bounds. `Order` sorts spectra, `Blocks` builds rows and block diagonals, and `Mean` gives the factorization. `Core` proves the product estimate. `Trace`, `Prefix` and `KyFan` give the prefix comparisons and the powers, `Singular` converts to singular values, and `Dominance` passes to norms.

The three Comparator targets, all in the namespace `FH`, under the hypotheses that every `A i` and `B i` is positive definite, 1 ≤ s, t ∈ [0, 1], 1 ≤ r and 0 < p:

| Target | Statement |
|---|---|
| `freewanHayajneh_eigenSum` | for k ≤ n: `eigenSum k (lhs A B s t r) ≤ eigenSum k (rhs A B s t r p)` |
| `freewanHayajneh_kyFan` | for every natural k: `kyFanNorm k (lhs A B s t r) ≤ kyFanNorm k (rhs A B s t r p)` |
| `freewanHayajneh` | for every complex seminorm N on `Sq n` with N(UXV) = N(X) for all unitary U, V: `N (lhs A B s t r) ≤ N (rhs A B s t r p)` |

The definitions follow the paper: Pₙ is the positive definite complex matrices, and real powers are taken by the spectral theorem. `geometric A B s t` is A^(s/2) (A^(−s/2) Bˢ A^(−s/2))ᵗ A^(s/2), which is Aˢ #ₜ Bˢ because (Aˢ)^(±1/2) = A^(±s/2). `lhs` and `rhs` are exactly the two matrices of Conjecture 3. `power` returns 0 on non-Hermitian input, but it is only applied to positive definite matrices; the library proves this (`geometric_eq`, `identify`). The statements are more general than the paper in three ways. Matrices may be indexed by any finite type and the family by any nonempty finite type. Seminorms are allowed, and every norm is a seminorm. `kyFanNorm k` uses min(k, n) terms, so it is the trace norm when k ≥ n. The theorem `freewanHayajneh` assumes the index type `n` is nonempty.

## Verify

From this folder, using the pinned toolchain (`leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2`, commit `065356127b1dc0016f66b7283ce0ce2c4055aa55`, pinned in `lake-manifest.json`):

```sh
lake exe cache get
lake build
```

The three Solution theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The deliberate `sorry`s are confined to `Challenge.lean`. [Comparator](https://github.com/leanprover/comparator), run with `comparator.json`, checks that `Solution.lean` proves exactly the three Challenge statements with these axioms and replays the proofs with the Lean kernel, NanoDa and con-ron.

**AI disclosure.** Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification. Claude Opus 5.5 double-checked the Lean formalisation against the mathematical statements and documentation. AI agents reviewed the whole Lean package and conducted two literature reviews. The package was revised following these reviews. There has been no human mathematical review. See `formalization.yaml`.

## Reused Lean arguments

Both modules adapt the [Bourin package](https://github.com/wispiANt/lean-proofs/tree/3c9c45236276d1ed277e35fb9083cb11ceba0690/bourin-monotone-pair/Bourin) under Apache-2.0.

| Local file | Source | Changes |
| --- | --- | --- |
| `FH/Volume.lean` | `Bourin/Frames.lean` | `FH.mass` extends the column masses to rectangular matrices. |
| `FH/Dominance.lean` | `Bourin/Dominance.lean` | `FH.dominance` treats positive spectra and invariant seminorms. |

[Repository root](../)
