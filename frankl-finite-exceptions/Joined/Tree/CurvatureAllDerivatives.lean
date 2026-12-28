module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Joined.Tree.CurvatureSmoothInverse
public import Joined.Tree.GaussianCurvatureTest

@[expose] public section

open MeasureTheory ProbabilityTheory BoundedContinuousFunction Polynomial
open scoped NNReal BoundedContinuousFunction Polynomial

namespace WindowTree

private theorem monomial_gaussian_bounded (c : ℝ) (hc : 0 < c) (j : ℕ) (x : ℝ) :
    ‖x‖^j * curvaturePhi c x ≤ max 1 ((2/c)^j * (j.factorial : ℝ)) := by
  have hp : 0 ≤ curvaturePhi c x := (Real.exp_pos _).le
  by_cases hx : ‖x‖ ≤ 1
  · have h := pow_le_pow_left₀ (norm_nonneg x) hx j
    rw [one_pow] at h
    have hp' : curvaturePhi c x ≤ 1 := Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hc.le (sq_nonneg x)])
    exact (mul_le_mul h hp' hp (by norm_num : (0 : ℝ) ≤ 1)).trans
      (by rw [one_mul]; exact le_max_left (1 : ℝ) ((2/c)^j * j.factorial))
  · let u := c*x^2/2
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hn : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have h := (div_le_iff₀ hn).mp (Real.pow_div_factorial_le_exp (x := u) hu j)
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
    have he : Real.exp u * (j.factorial : ℝ) * Real.exp (-u) = j.factorial := by
      rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [he] at h'
    have hxs : ‖x‖ ≤ x^2 := by
      have h₁ : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge hx)
      have h₂ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg x)
      rw [one_mul, ← sq, Real.norm_eq_abs, sq_abs] at h₂
      exact h₂
    have hxU : x^2 = (2/c)*u := by dsimp [u]; field_simp
    calc
      _ ≤ (x^2)^j * curvaturePhi c x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hxs j) hp
      _ = (2/c)^j * (u^j * Real.exp (-u)) := by
        rw [hxU, mul_pow, mul_assoc]
        congr 2
        dsimp [curvaturePhi, u]
        ring
      _ ≤ (2/c)^j * (j.factorial : ℝ) := mul_le_mul_of_nonneg_left h' (by positivity)
      _ ≤ _ := le_max_right _ _

private theorem polynomial_gaussian_bounded (c : ℝ) (hc : 0 < c) (p : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖p.eval x * curvaturePhi c x‖ ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,hA,hp⟩ := hp
    obtain ⟨B,hB,hq⟩ := hq
    refine ⟨A+B, add_nonneg hA hB, fun x => ?_⟩
    rw [eval_add,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hp x) (hq x))
  | monomial j d =>
    let C := max 1 ((2/c)^j * (j.factorial : ℝ))
    have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
    refine ⟨‖d‖*C, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
    rw [eval_monomial, norm_mul, norm_mul, norm_pow, mul_assoc,
      Real.norm_of_nonneg (show 0 ≤ curvaturePhi c x from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (monomial_gaussian_bounded c hc j x) (norm_nonneg _)

private noncomputable def gaussianPoly (c : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => (gaussianPoly c j).derivative - C c * X * gaussianPoly c j

private noncomputable def gaussianDerivBounded (c : ℝ) (hc : 0 < c) (j : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (gaussianPoly c j).eval x * curvaturePhi c x,
      (gaussianPoly c j).continuous.mul (by unfold curvaturePhi; fun_prop)⟩
    (2*(polynomial_gaussian_bounded c hc (gaussianPoly c j)).choose)
    (dist_le_two_norm' (polynomial_gaussian_bounded c hc (gaussianPoly c j)).choose_spec.2)

private theorem gaussianDerivBounded_step (c : ℝ) (hc : 0 < c) (j : ℕ) (x : ℝ) :
    HasDerivAt (gaussianDerivBounded c hc j) (gaussianDerivBounded c hc (j+1) x) x := by
  have hh := (((hasDerivAt_pow 2 x).const_mul (-c)).div_const 2).exp
  have hphi : HasDerivAt (curvaturePhi c) ((-c*x) * curvaturePhi c x) x := by
    change HasDerivAt (curvaturePhi c) (Real.exp (-c*x^2/2) * (-c*((2 : ℝ)*x^(2-1))/2)) x at hh
    rw [show Real.exp (-c*x^2/2) * (-c*((2 : ℝ)*x^(2-1))/2) = (-c*x)*curvaturePhi c x by
      norm_num [curvaturePhi]; ring] at hh
    exact hh
  have h := ((gaussianPoly c j).hasDerivAt x).mul hphi
  change HasDerivAt (fun z => (gaussianPoly c j).eval z * curvaturePhi c z)
    ((gaussianPoly c (j+1)).eval x * curvaturePhi c x) x
  convert h using 1
  rw [gaussianPoly, eval_sub, eval_mul, eval_mul, eval_C, eval_X]
  ring

/-- The Gaussian curvature inverse has bounded derivatives at all
orders at least two. The bound at each order depends only on the
corresponding derivative of the fixed test, uniformly in the variance
and disjoint-row parameter. -/
private theorem gaussian_curvature_smooth_solution_aux (v : ℝ≥0) (a c : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hc : 0 < c) :
    ∃ (g g₁ : ℝ → ℝ) (gD : ℕ → ℝ →ᵇ ℝ),
      (∀ x, HasDerivAt g (g₁ x) x) ∧ (∀ x, HasDerivAt g₁ (gD 2 x) x) ∧
      (∀ i ≥ 2, ∀ x, HasDerivAt (gD i) (gD (i+1) x) x) ∧
      (∀ x, g (-x) = g x) ∧ (∫ y, g y ∂gaussianReal 0 v) = 0 ∧
      (∀ x, ‖g x‖ ≤ 6*c*(x^2+v)) ∧ (∀ x, ‖g₁ x‖ ≤ 6*c*‖x‖) ∧
      (∀ i ≥ 2, ‖gD i‖ ≤ 2*‖gaussianDerivBounded c hc i‖) ∧
      ∀ x, g x + gaussianCurvatureAverage v (-a) g x -
        2*gaussianCurvatureAverage v ((1-a)/2) g x =
      curvaturePhi c x - ∫ y, curvaturePhi c y ∂gaussianReal 0 v := by
  let f := gaussianDerivBounded c hc
  have hf₀ : (f 0 : ℝ → ℝ) = curvaturePhi c := by
    funext x
    change (gaussianPoly c 0).eval x * curvaturePhi c x = _
    simp [gaussianPoly]
  have hf₂ (x : ℝ) : f 2 x = (c^2*x^2-c)*curvaturePhi c x := by
    change (gaussianPoly c 2).eval x * curvaturePhi c x = _
    congr 1
    norm_num [gaussianPoly, derivative_mul]
    ring
  have he₀ (x : ℝ) : f 0 (-x) = f 0 x := by
    rw [hf₀]
    simp [curvaturePhi]
  have he₂ (x : ℝ) : f 2 (-x) = f 2 x := by simp only [hf₂, curvaturePhi, neg_sq]
  have hnorm : ‖f 2‖ ≤ 3*c := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro x
    rw [hf₂, norm_mul, Real.norm_of_nonneg (show 0 ≤ curvaturePhi c x from (Real.exp_pos _).le), Real.norm_eq_abs]
    have ht : |c^2*x^2-c| ≤ c^2*x^2+c := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), abs_of_nonneg hc.le]
    have he : curvaturePhi c x ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg x)])
    have hscaled : c*x^2 * curvaturePhi c x ≤ 2 := by
      let u := c*x^2/2
      have hh := mul_le_mul_of_nonneg_right (show u ≤ Real.exp u by linarith [Real.add_one_le_exp u])
        (Real.exp_pos (-u)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
      have heq : c*x^2*curvaturePhi c x = 2*(u*Real.exp (-u)) := by dsimp [u,curvaturePhi]; ring_nf
      rw [heq]
      linarith
    nlinarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ curvaturePhi c x from (Real.exp_pos _).le),
      mul_le_mul_of_nonneg_left hscaled hc.le, mul_le_mul_of_nonneg_left he hc.le]
  obtain ⟨g,g₁,gD,hg,hg₁,hD,hEven,hMean,hGrow,hGrow₁,hBound,hInv⟩ :=
    gaussianCurvatureKernelInverse_smooth v a ha ha' f he₀ he₂ (gaussianDerivBounded_step c hc)
  refine ⟨g,g₁,gD,hg,hg₁,hD,hEven,hMean,?_,?_,hBound,?_⟩
  · intro x
    exact (hGrow x).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · intro x
    exact (hGrow₁ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · simpa only [hf₀] using hInv


/-- For the fixed Gaussian test, the derivative bounds are uniform in
the variance and merger parameter. -/
theorem gaussian_curvature_smooth_solution (c : ℝ) (hc : 0 < c) :
    ∃ B : ℕ → ℝ, (∀ i, 0 ≤ B i) ∧
      ∀ (v : ℝ≥0) (a : ℝ), 0 ≤ a → a ≤ 1/2 →
      ∃ (g g₁ : ℝ → ℝ) (gD : ℕ → ℝ →ᵇ ℝ),
        (∀ x, HasDerivAt g (g₁ x) x) ∧ (∀ x, HasDerivAt g₁ (gD 2 x) x) ∧
        (∀ i ≥ 2, ∀ x, HasDerivAt (gD i) (gD (i+1) x) x) ∧
        (∀ x, g (-x) = g x) ∧ (∫ y, g y ∂gaussianReal 0 v) = 0 ∧
        (∀ x, ‖g x‖ ≤ 6*c*(x^2+v)) ∧ (∀ x, ‖g₁ x‖ ≤ 6*c*‖x‖) ∧
        (∀ i ≥ 2, ‖gD i‖ ≤ B i) ∧
        ∀ x, g x + gaussianCurvatureAverage v (-a) g x -
          2*gaussianCurvatureAverage v ((1-a)/2) g x =
        curvaturePhi c x - ∫ y, curvaturePhi c y ∂gaussianReal 0 v := by
  exact ⟨fun i => 2*‖gaussianDerivBounded c hc i‖, fun i => by positivity,
    fun v a ha ha' => gaussian_curvature_smooth_solution_aux v a c ha ha' hc⟩

end WindowTree
