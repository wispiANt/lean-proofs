# Noncommutative arithmetic–geometric mean inequalities for two, three and four factors

Matrices are square, indexed by an arbitrary finite type, with entries in `ℝ` or `ℂ` (any
`RCLike` field). Under `MatrixOrder`, `0 ≤ A` means that `A` is positive semidefinite and
`A ≤ B` is the Löwner order; under `Matrix.Norms.L2Operator`, `‖A‖` is the operator norm for
the Euclidean norm (the largest singular value). `1` is the identity matrix and `spectrum ℝ M`
is the set of real eigenvalues of `M`.

See [Challenge.lean](Challenge.lean) for the definitions and all theorem statements.

## Part 1: the four-matrix block of T. Zhang

T. Zhang, ELA 34 (2018), §4, p. 287, Conjecture 1 (preprint 1411.5058v3,
Conjecture 4.1), proposes for positive semidefinite A, B, C and D the operator bound

  ‖A(BC + CB)D + D(BC + CB)A‖ ≤ (1/64)‖A + B + C + D‖⁴.

The matrix inside the left norm is `block A B C D`. J. Zhao, arXiv:2612.13728,
Theorem 2.1 (p. 2), disproves this. Proposition 3.1 (p. 3), (5), gives the maximum
(1+√2)/64 on nonnegative multiples of the outer products of e₁, e₂, e₁−e₂, e₁+e₂
with weights not all zero. Equality holds exactly at positive multiples of (2,2,1,1).
Remark 3.2 (p. 4) limits this to that family. Section 6 (p. 5) asks “whether the
coefficient (1+√2)/64 is valid beyond the four-ray family, and what alternative
four-matrix estimates might still establish or clarify the general m = 4 case of
the noncommutative arithmetic–geometric mean problem.” The rational example below
also appears in Zixuan He, doi:10.5281/zenodo.25121070, up to symmetry.
It refutes the extension. For the universal sharp bounds put

  `k = 4/27`, `f t = t^3 (1 - t) + k t`, `c = 1849/11664`, `p = 43/54`,

and let `r` be the unique root of `4 r^3 - 3 r^2 = k` in `(4/5, 1)` (`Root r`). Then

* `block_root_unique`: the root exists and is unique;
* `block_lowner_bounds`: if `A + B + C + D ≤ I` then `-f(r) I ≤ 4 block ≤ c I`;
* `block_sharp_bounds`, `block_norm_bound`: for all positive semidefinite inputs,
  `‖block‖ ≤ f(r)/4 · ‖A + B + C + D‖^4`, with both one-sided Löwner bounds scaled by
  `‖A + B + C + D‖^4`;
* `lower_endpoint_attained`, `upper_endpoint_attained` (real `3 × 3` and `4 × 4` examples),
  and `lower_endpoint_attained_over`, `upper_endpoint_attained_over` (the same over `ℝ` or
  `ℂ`, in the variables `P = A + D`, `E = A - D`, `Q = B + C`, `F = B - C`, see `Data` and
  `word`: `word (A+D) (A-D) (B+C) (B-C) = 4 block A B C D`): both constants are attained;
* `norm_equality_iff_frame`, `upper_equality_iff_frame`: equality characterization for
  `A + B + C + D ≤ I`. Norm equality holds iff there are vectors `x, y, z` on which
  `P, E, Q, F` act as in `LowerFrame`; the upper endpoint `c/4` is an eigenvalue iff there are
  `x, y, z, w` as in `UpperFrame`. `LowerFrame.orthogonal`, `UpperFrame.orthogonal` show these
  vectors are pairwise orthogonal (`ip` is the inner product) with the stated lengths, and
  `LowerFrame.reducing`, `UpperFrame.reducing` show that their orthogonal complement is
  invariant under all four matrices, so their span is a common reducing block of the stated
  form (rigidity);
* `norm_equality_dimension`, `upper_equality_dimension`: equality needs dimension at least
  three, respectively at least four and `A + B + C + D ≠ I`;
* `Counterexample.rational_two_dimensional`, `Counterexample.block_value`,
  `Counterexample.block_norm`: four rank-one rational `2 × 2` matrices with sum `I` and
  `block = diag(-24, 6)/625`, so `‖block‖ = 24/625 > (1 + √2)/64`.

## Part 2: four factors in the Recht–Ré inequality

B. Recht and C. Ré, *Toward a noncommutative arithmetic-geometric mean inequality:
conjectures, case-studies, and consequences*, COLT 2012, PMLR 23, p. 11.6,
Conjecture 1 (8), compares the operator norms of the expected ordered products
without and with replacement. The preprint *Beneath the valley of the noncommutative
arithmetic-geometric mean inequality: conjectures, case-studies, and consequences*
(arXiv:1202.4184, p. 6) calls this Conjecture 3.1,
(3.1). For four factors and n ≥ 4 positive semidefinite matrices indexed from zero,

  `‖(n-4)!/n! · Σ_{i,j,k,l distinct} A_i A_j A_k A_l‖ ≤ ‖n⁻⁴ Σ_{i,j,k,l} A_i A_j A_k A_l‖`.

`S A = Σ A_i`, `F₄ A` is the sum over ordered quadruples of distinct indices, `count n =
n (n-1) (n-2) (n-3) = n!/(n-4)!`, `withoutReplacement A = F₄ A / count n` and
`withReplacement A = (S A / n)^4`; `with_replacement_expansion` shows that the latter is the
average over all ordered quadruples. Then

* `four_factor`: the inequality holds for every `n ≥ 4`, over `ℝ` or `ℂ`, and equality holds
  iff `Extremal A`: `S A = 0`, or some nonzero `x` has `A_i x = (‖S A‖/n) x` for every `i`;
* `four_factor_unnormalized`: the same as `‖F₄ A‖ ≤ rate n ‖S A‖^4`, `rate n = (n)_4/n^4`;
* `four_factor_lowner`: if `S A ≤ I` then `-rate n I ≤ F₄ A ≤ rate n I`, as `Bounds A`: both
  differences are positive semidefinite (`Cert … .pos`), equality vectors of the upper bound
  are common eigenvectors with eigenvalue `1/n` (`Common`), and the lower bound is strict on
  every nonzero vector.

## Part 3. Ordered triples and Zhang's invariant norm question

Zhang, §4, p. 287, asks whether for all positive definite A, B and C and every
unitarily invariant norm N we have
  9 N(ABC + ACB + BAC + BCA + CAB + CBA) ≤ 2 N(A+B+C)³.
Downscaling the operator norm disproves this. Rank-one normalization suffices
even for singular PSD inputs. By rescaling, any common value at least one on
unit rank-one projections suffices. The mixed inequality is homogeneous in N.

## Part 4. Sharp dimension-dependent two-factor lower bound and stability

Zhao, arXiv:2610.00155, §8 (p. 13), asks about two extensions.
“The fixed-dimension optimum below dimension n remains an additional question:
compactness proves a strict gap but does not determine its value.
A quantitative stability version of the rigidity theorem is another natural direction, asking
whether a near-extremal eigenvalue forces an approximately canonical block.”
Stability here concerns the dimension-free endpoint.

The operator loss is the negative of the ordered sum's quadratic form.
The isometry in the stability conclusion maps the flat vector to the
specified unit vector. Error is measured on the whole domain of the isometry.

## Part 5. Two-factor invariant norms and the signed endpoint

The shared Ky Fan dominance argument adapts weighted-freewan-hayajneh and bourin-monotone-pair in wispiANt/lean-proofs.
The prefix sums use decreasing absolute eigenvalues for Hermitian matrices
and the Gram square root for arbitrary matrices. Projection ranks are written
as real traces. The model equations constrain the full action of the inputs.

## Part 6. Three factors with powers inside the norm

The ordered sum is the same moment polynomial used by Cubic. The two
descriptions of equality allow ties in the spectrum of the total.

## Part 7. Four factors

For unrestricted sums the first prefix is unconditional. Higher prefixes
have separate projection and unital theorems. Both general reductions
below have explicit hypotheses. The sharpness examples exclude smaller
constants without asserting the proposed relative sandwich.
