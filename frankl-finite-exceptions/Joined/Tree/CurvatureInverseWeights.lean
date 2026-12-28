module

public import Joined.Tree.CurvatureAggregateDerivatives
public import Joined.Tree.CurvatureUniformSmoothInverse

@[expose] public section

open ProbabilityTheory MeasureTheory Window
open scoped NNReal BoundedContinuousFunction

namespace WindowTree

/-- A linear-growth function stays of linear growth after half-score
smoothing with bounded noise variance. -/
theorem curvature_aggregate_linear_growth (u : ℝ≥0) (hu : (u : ℝ) ≤ 1)
    (f : ℝ → ℝ) (A : ℝ) (hA : 0 ≤ A) (hb : ∀ x, ‖f x‖ ≤ A*‖x‖) (x : ℝ) :
    ‖(1/2 : ℝ)*curvatureAggregateWeight u f x‖ ≤ 2*A*(1+‖x‖) := by
  have hi₂ : Integrable (fun y : ℝ => y^2) (gaussianReal 0 u) :=
    (memLp_id_gaussianReal (μ := 0) (v := u) 2).integrable_sq
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := u)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  have hbi : Integrable (fun y : ℝ => A*((‖x‖/2+1)+y^2)) (gaussianReal 0 u) :=
    ((integrable_const _).add hi₂).const_mul _
  have h := norm_integral_le_of_norm_le (f := fun y => f (x/2+y)) hbi
    (Filter.Eventually.of_forall (fun y => (hb (x/2+y)).trans (mul_le_mul_of_nonneg_left (by
      have hh := norm_add_le (x/2) y
      have hy := sq_nonneg (|y|-1)
      simp only [Real.norm_eq_abs,norm_div,Real.norm_ofNat,sub_sq,sq_abs] at hh hy ⊢
      nlinarith only [hh,hy,abs_nonneg y]) hA)))
  rw [curvatureAggregateWeight,Nat.cast_ofNat,← mul_assoc,show (1/2 : ℝ)*2 = 1 by norm_num,one_mul]
  refine h.trans ?_
  rw [integral_const_mul,integral_add (integrable_const (‖x‖/2+1)) hi₂,hvar]
  simp only [integral_const,probReal_univ,one_smul]
  have hh : ‖x‖/2+1+(u : ℝ) ≤ 2*(1+‖x‖) := by linarith only [hu,norm_nonneg x]
  exact (mul_le_mul_of_nonneg_left hh hA).trans_eq (by ring)

theorem curvature_gaussian_aggregate_uncut_reference (v : ℝ≥0) (a x : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (f : ℝ → ℝ) (hf : Continuous f)
    (B : ℝ) (hB : ∀ z, ‖f z‖ ≤ B*(1+z^2))
    (hg : Continuous (curvatureAggregateWeight (((1+a)/2).toNNReal*v) f)) :
    gaussianMean (Real.sqrt ((1-a^2).toNNReal*v : ℝ≥0))
      (fun z => curvatureAggregateWeight (((1+a)/2).toNNReal*v) f ((1-a)*x+z)) =
      2*gaussianCurvatureAverage v ((1-a)/2) f x := by
  let u := ((1-a^2).toNNReal*v)
  let H := curvatureAggregateWeight (((1+a)/2).toNNReal*v) f
  let μ := (1-a)*x
  have h := gaussianCurvatureAggregate v a x ha ha' f hf.measurable
    (gaussian_integrable_quadratic _ B _ f hf.measurable hB)
  change (∫ z, H z ∂gaussianReal μ u) = _ at h
  have hmap := gaussianReal_map_const_add (μ := (0 : ℝ)) (v := u) μ
  rw [zero_add] at hmap
  rw [← h,← hmap,integral_map (by fun_prop) hg.aestronglyMeasurable]
  exact (WindowCompare.gaussian_integral_scaled u (f := fun y => H (μ+y)) (hg.comp (by fun_prop))).symm

/-- Supply a uniform derivative sequence for the row inverse and its
half-score Gaussian smoothing. The bounds for orders at least two
are global, and the first derivatives have linear growth. -/
theorem curvature_inverse_weights (g g₁ : ℝ → ℝ) (gD : ℕ → ℝ →ᵇ ℝ)
    (v u : ℝ≥0) (hu : (u : ℝ) ≤ 1) (hv : (v : ℝ) ≤ 1) (A : ℝ) (hA : 0 ≤ A)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j)
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (gD 2 x) x)
    (hgD : ∀ j ≥ 2, ∀ x, HasDerivAt (gD j) (gD (j+1) x) x)
    (hG : ∀ x, ‖g x‖ ≤ A*(x^2+v)) (hG₁ : ∀ x, ‖g₁ x‖ ≤ A*‖x‖)
    (hGD : ∀ j ≥ 2, ‖gD j‖ ≤ B j) :
    ∃ F H : ℕ → ℝ → ℝ, F 0 = g ∧ H 0 = curvatureAggregateWeight u g ∧
      (∀ j x, HasDerivAt (F j) (F (j+1) x) x) ∧ (∀ j x, HasDerivAt (H j) (H (j+1) x) x) ∧
      (∀ j, iteratedDeriv j (F 0) = F j) ∧ (∀ j, iteratedDeriv j (H 0) = H j) ∧
      (∀ n : ℕ, ContDiff ℝ n (F 0)) ∧ (∀ n : ℕ, ContDiff ℝ n (H 0)) ∧
      (∀ x, ‖H 0 x‖ ≤ 4*A*(x^2+(u : ℝ)+v)) ∧
      (∀ x, ‖F 1 x‖ ≤ 2*A*(1+‖x‖) ∧ ‖H 1 x‖ ≤ 2*A*(1+‖x‖)) ∧
      (∀ j ≥ 2, ∀ x, ‖F j x‖ ≤ B j ∧ ‖H j x‖ ≤ 2*B j) := by
  let F : ℕ → ℝ → ℝ := fun j => match j with
    | 0 => g
    | 1 => g₁
    | j+2 => gD (j+2)
  have hStep (j : ℕ) (x : ℝ) : HasDerivAt (F j) (F (j+1) x) x := by
    rcases j with _ | (_ | j)
    · exact hg x
    · exact hg₁ x
    · exact hgD _ (by omega) x
  have hIter (j : ℕ) : iteratedDeriv j (F 0) = F j := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      funext x
      exact (hStep j x).deriv
  have hf (n : ℕ) : ContDiff ℝ n (F 0) :=
    contDiff_of_differentiable_iteratedDeriv (n := n) fun j _ => by
      rw [hIter]
      exact fun x => (hStep j x).differentiableAt
  have hBound (j : ℕ) (hj : 2 ≤ j) (x : ℝ) : ‖F j x‖ ≤ B j := by
    rcases j with _ | (_ | j)
    · omega
    · omega
    · exact (BoundedContinuousFunction.norm_coe_le_norm _ _).trans (hGD _ (by omega))
  have hGrow (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F j x‖ ≤ C*(1+x^2) := by
    rcases j with _ | (_ | j)
    · exact ⟨A,hA,fun x => (hG x).trans (mul_le_mul_of_nonneg_left (by linarith only [hv]) hA)⟩
    · exact ⟨A,hA,fun x => (hG₁ x).trans (mul_le_mul_of_nonneg_left (by
        have h := sq_nonneg (|x|-1)
        rw [sub_sq,sq_abs] at h
        rw [Real.norm_eq_abs]
        nlinarith only [h,abs_nonneg x]) hA)⟩
    · exact ⟨B (j+2),hB _,fun x => (hBound _ (by omega) x).trans
        (le_mul_of_one_le_right (hB (j+2)) (show 1 ≤ 1+x^2 by nlinarith only [sq_nonneg x]))⟩
  have hGrow' (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F (j+1) x‖ ≤ C*(1+‖x‖) := by
    cases j with
    | zero => exact ⟨A,hA,fun x => (hG₁ x).trans (mul_le_mul_of_nonneg_left (by linarith) hA)⟩
    | succ j => exact ⟨B (j+2),hB _,fun x => (hBound _ (by omega) x).trans
        (le_mul_of_one_le_right (hB (j+2)) (show 1 ≤ 1+‖x‖ by linarith only [norm_nonneg x]))⟩
  let H (j : ℕ) (x : ℝ) := (1/2 : ℝ)^j*curvatureAggregateWeight u (F j) x
  obtain ⟨hH,hI,hHc⟩ := curvature_aggregate_derivative_sequence u F hStep hGrow hGrow'
  have hZ : H 0 = curvatureAggregateWeight u g := by funext x; simp [H,F]
  refine ⟨F,H,rfl,hZ,hStep,hH,hIter,hI,hf,hHc,?_,?_,?_⟩
  · rw [hZ]
    exact curvature_aggregate_growth u g (hf 0 |>.continuous) A v hA v.coe_nonneg hG
  · intro x
    exact ⟨(hG₁ x).trans (show A*‖x‖ ≤ 2*A*(1+‖x‖) by nlinarith only [hA,mul_nonneg hA (norm_nonneg x)]),
      by simpa only [H,F,pow_one] using curvature_aggregate_linear_growth u hu g₁ A hA hG₁ x⟩
  · intro j hj x
    exact ⟨hBound j hj x,curvature_aggregate_derivative_bound u (F j) (B j) (hB j) (hBound j hj) j x⟩

end WindowTree
