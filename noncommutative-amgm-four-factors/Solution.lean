module

public import Combined

public section

/-!
# Proved solution

The original Zhang and four-factor targets below wrap their library proofs.
The Cubic, Zhao, Recht.Two, Recht.Three and UI4 targets use the declarations publicly imported
through Combined directly. All families are checked against Challenge.
-/

open Matrix
open scoped MatrixOrder ComplexOrder
namespace Zhang
noncomputable section

/-- The root exists and is unique. -/
theorem block_root_unique : ∃! r, Root r := by
  exact Zhang.root_exists

variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M N : Mat n K} {x : n → K} {r : ℝ}

/-- Sharp Löwner bounds `-f(r) I ≤ 4 block ≤ c I` when `A + B + C + D ≤ I`. -/
theorem block_lowner_bounds {A B C D : Mat n K} (hr : Root r)
    (a : 0 ≤ A) (b : 0 ≤ B) (g : 0 ≤ C) (h : 0 ≤ D) (s : A+B+C+D ≤ 1) :
    -(f r • (1 : Mat n K)) ≤ (4:ℝ) • block A B C D ∧
    (4:ℝ) • block A B C D ≤ c • (1 : Mat n K) := by
  exact Zhang.sharp_bounds hr a b g h s

end
end Zhang

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M A B C D : Mat n K} {r t : ℝ}

/-- The general sharp bounds, homogeneous of degree four in the sum. -/
theorem block_sharp_bounds (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) :
    ‖block A B C D‖ ≤ f r / 4 * ‖A+B+C+D‖^4 ∧
    -(f r / 4 * ‖A+B+C+D‖^4) • (1 : Mat n K) ≤ block A B C D ∧
    block A B C D ≤ (c / 4 * ‖A+B+C+D‖^4) • (1 : Mat n K) := by
  exact Zhang.sharp_all hr ha hb hc hd

/-- The sharp operator norm bound. -/
theorem block_norm_bound (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) :
    ‖block A B C D‖ ≤ f r / 4 * ‖A+B+C+D‖^4 := by
  exact Zhang.sharp_norm hr ha hb hc hd

end
end Zhang

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M : Mat n K} {x y z w : n → K} {r q u : ℝ}

/-- The lower frame vectors are orthogonal, with `|y|² = (r/3)|x|²` and `|z|² = (1-r)|x|²`. -/
theorem LowerFrame.orthogonal (a : LowerFrame P E Q F r x y z) (d : Data P E Q F)
    (hr : Root r) :
    ip x y = 0 ∧ ip x z = 0 ∧ ip y z = 0 ∧
    ip y y = (r/3) • ip x x ∧ ip z z = (1-r) • ip x x := by
  exact a.gram d hr

/-- The upper frame vectors are orthogonal, with the stated squared lengths. -/
theorem UpperFrame.orthogonal (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    ip x y = 0 ∧ ip x z = 0 ∧ ip x w = 0 ∧ ip y z = 0 ∧ ip y w = 0 ∧ ip z w = 0 ∧
    ip y y = (2*p/3) • ip x x ∧ ip z z = (1/3:ℝ) • ip y y ∧ ip w w = δ • ip x x := by
  exact a.gram d

/-- The orthogonal complement of a lower frame is invariant under `P, E, Q, F`. -/
theorem LowerFrame.reducing (a : LowerFrame P E Q F r x y z) (d : Data P E Q F) :
    Stable P E Q F (fun v => ip x v = 0 ∧ ip y v = 0 ∧ ip z v = 0) := by
  exact a.complement d

/-- The orthogonal complement of an upper frame is invariant under `P, E, Q, F`. -/
theorem UpperFrame.reducing (a : UpperFrame P E Q F x y z w) (d : Data P E Q F) :
    Stable P E Q F (fun v => ip x v = 0 ∧ ip y v = 0 ∧ ip z v = 0 ∧ ip w v = 0) := by
  exact a.complement d

end
end Zhang

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section

/-- The lower constant is attained in dimension three, with sum equal to `I`. -/
theorem lower_endpoint_attained {r : ℝ} (hr : Root r) :
    ∃ A B C D : Mat (Fin 3) ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ A+B+C+D = 1 ∧
      ‖block A B C D‖ = f r / 4 ∧ -f r ∈ spectrum ℝ ((4:ℝ) • block A B C D) := by
  exact Zhang.attain_lower hr

/-- The upper constant is attained in dimension four, with a sum of norm one. -/
theorem upper_endpoint_attained :
    ∃ A B C D : Mat (Fin 4) ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧ A+B+C+D ≤ 1 ∧
      ‖A+B+C+D‖ = 1 ∧ c ∈ spectrum ℝ ((4:ℝ) • block A B C D) := by
  exact Zhang.attain_upper

end
end Zhang

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n] (K : Type*) [RCLike K]

/-- The lower constant is attained over `ℝ` and over `ℂ`, with `P + Q = I`. -/
theorem lower_endpoint_attained_over {r : ℝ} (hr : Root r) :
    ∃ P E Q F : Mat (Fin 3) K, Data P E Q F ∧ P+Q = 1 ∧ ‖word P E Q F‖ = f r := by
  exact Zhang.lower_model_over K hr

/-- The upper constant is attained over `ℝ` and over `ℂ`, with `‖P + Q‖ = 1`. -/
theorem upper_endpoint_attained_over :
    ∃ P E Q F : Mat (Fin 4) K, Data P E Q F ∧ c ∈ spectrum ℝ (word P E Q F) ∧
      (1:ℝ) ∈ spectrum ℝ (P+Q) := by
  exact Zhang.upper_model_over K

end
end Zhang

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Zhang
noncomputable section
variable {n K : Type*} [Fintype n] [DecidableEq n] [RCLike K]
variable {P E Q F M : Mat n K} {x y z w : n → K} {r q u : ℝ}

variable {A B C D : Mat n K}

/-- The operator norm extremizers for sums bounded by the identity. -/
theorem norm_equality_iff_frame (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1) :
    ‖block A B C D‖ = f r / 4 ↔
      ∃ x y z, LowerFrame (A+D) (A-D) (B+C) (B-C) r x y z := by
  exact Zhang.norm_classification hr ha hb hc hd hs

/-- Sharpness on the upper side means that the upper endpoint is an eigenvalue. -/
theorem upper_equality_iff_frame (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1) :
    c / 4 ∈ spectrum ℝ (block A B C D) ↔
      ∃ x y z w, UpperFrame (A+D) (A-D) (B+C) (B-C) x y z w := by
  exact Zhang.upper_classification ha hb hc hd hs

/-- Norm equality needs dimension at least three. -/
theorem norm_equality_dimension (hr : Root r) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1)
    (h : ‖block A B C D‖ = f r / 4) : 3 ≤ Fintype.card n := by
  exact Zhang.norm_minimum hr ha hb hc hd hs h

/-- Upper equality needs dimension at least four and a sum different from `I`. -/
theorem upper_equality_dimension (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hs : A+B+C+D ≤ 1)
    (h : c / 4 ∈ spectrum ℝ (block A B C D)) :
    4 ≤ Fintype.card n ∧ A+B+C+D ≠ 1 := by
  exact Zhang.upper_minimum ha hb hc hd hs h

end
end Zhang

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Zhang.Counterexample
noncomputable section

/-- The block of the four rank-one matrices. -/
theorem block_value : block A B C D = diagonal ![-24/625,6/625] := by
  exact Zhang.Counterexample.value

/-- Its operator norm is `24/625`. -/
theorem block_norm : ‖block A B C D‖ = 24/625 := by
  exact Zhang.Counterexample.norm

/-- Four rank-one PSD matrices with sum `I` whose block exceeds `(1 + √2)/64`. -/
theorem rational_two_dimensional :
    (0 ≤ A ∧ A.rank = 1) ∧ (0 ≤ B ∧ B.rank = 1) ∧ (0 ≤ C ∧ C.rank = 1) ∧
    (0 ≤ D ∧ D.rank = 1) ∧ A+B+C+D = 1 ∧
    (1+Real.sqrt 2)/64 * ‖A+B+C+D‖^4 < ‖block A B C D‖ := by
  exact Zhang.Counterexample.rational_counterexample

end
end Zhang.Counterexample

open Matrix Zhang Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Recht
noncomputable section
variable {n : ℕ} {m K : Type*} [Fintype m] [DecidableEq m] [RCLike K]
variable {A : Fin n → Mat m K}

/-- `withReplacement A` is the average over all ordered quadruples. -/
theorem with_replacement_expansion (A : Fin n → Mat m K) : withReplacement A =
    ((n:ℝ)^4)⁻¹ • ∑ i, ∑ j, ∑ k, ∑ l, A i * A j * A k * A l := by
  exact Recht.withReplacement_sum A

/-- Four-factor Recht–Ré for real or complex PSD matrices, with equality. -/
theorem four_factor (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ‖withoutReplacement A‖ ≤ ‖withReplacement A‖ ∧
      (‖withoutReplacement A‖ = ‖withReplacement A‖ ↔ Extremal A) := by
  exact Recht.recht_re hn ha

/-- The unnormalized form `‖F₄ A‖ ≤ rate n ‖S A‖⁴`, with equality. -/
theorem four_factor_unnormalized (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) :
    ‖F₄ A‖ ≤ rate n * ‖S A‖^4 ∧ (‖F₄ A‖ = rate n * ‖S A‖^4 ↔ Extremal A) := by
  exact Recht.norm_and_equality hn ha

/-- Both Löwner bounds for `S A ≤ I`. -/
theorem four_factor_lowner (hn : 4 ≤ n) (ha : ∀ i, 0 ≤ A i) (hs : S A ≤ 1) :
    Bounds A := by
  exact Recht.normalized hn ha hs

end
end Recht
