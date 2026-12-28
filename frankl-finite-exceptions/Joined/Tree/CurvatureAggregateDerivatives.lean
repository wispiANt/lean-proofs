module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Joined.Tree.CurvatureAggregateWeight

@[expose] public section

open Finset Window ProbabilityTheory MeasureTheory
open scoped BigOperators NNReal

namespace WindowTree

/-- A derivative sequence remains a derivative sequence after the
half-score Gaussian smoothing, with a factor of one half per step. -/
theorem curvature_aggregate_derivative_sequence (u : ℝ≥0) (F : ℕ → ℝ → ℝ)
    (hf : ∀ j x, HasDerivAt (F j) (F (j+1) x) x)
    (hG : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F j x‖ ≤ C*(1+x^2))
    (hD : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖F (j+1) x‖ ≤ C*(1+‖x‖)) :
    let G (j : ℕ) (x : ℝ) := (1/2 : ℝ)^j*curvatureAggregateWeight u (F j) x
    (∀ j x, HasDerivAt (G j) (G (j+1) x) x) ∧
      (∀ j, iteratedDeriv j (G 0) = G j) ∧ (∀ n : ℕ, ContDiff ℝ n (G 0)) := by
  intro G
  let v : ℝ≥0 := (4/3 : ℝ≥0)*u
  have hv : (1-(1/2 : ℝ)^2).toNNReal*v = u := by
    apply NNReal.eq
    simp only [v,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_ofNat,
      Real.coe_toNNReal _ (by norm_num : 0 ≤ 1-(1/2 : ℝ)^2)]
    ring
  have he (J : ℝ → ℝ) (x : ℝ) :
      curvatureAggregateWeight u J x = 2*gaussianCurvatureAverage v (1/2) J x := by
    rw [gaussianCurvatureAverage,hv,curvatureAggregateWeight,Nat.cast_ofNat]
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun _ => by rw [one_div,inv_mul_eq_div]
  have hFc (j : ℕ) : Continuous (F j) :=
    continuous_iff_continuousAt.mpr fun x => (hf j x).continuousAt
  have hstep (j : ℕ) (x : ℝ) : HasDerivAt (G j) (G (j+1) x) x := by
    obtain ⟨C,hC,hbound⟩ := hD j
    obtain ⟨B,hB,hgrow⟩ := hG j
    have hi : Integrable (fun y => F j ((1/2 : ℝ)*x+y)) (gaussianReal 0 ((1-(1/2 : ℝ)^2).toNNReal*v)) :=
      gaussian_integrable_affine_quadratic _ _ B _ _ (hFc j).measurable hB hgrow
    have h := (gaussianCurvature_hasDerivAt v (1/2) (F j) (F (j+1)) (hf j)
      (hFc (j+1)).measurable C hC hbound x hi).const_mul (2*(1/2 : ℝ)^j)
    have heq (i : ℕ) : G i = fun t => (2*(1/2 : ℝ)^i)*gaussianCurvatureAverage v (1/2) (F i) t := by
      funext t
      rw [show G i t = (1/2 : ℝ)^i*curvatureAggregateWeight u (F i) t from rfl,he]
      ring
    rw [heq j,heq (j+1)]
    exact h.congr_deriv (by rw [pow_succ]; ring)
  have hiter (j : ℕ) : iteratedDeriv j (G 0) = G j := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ,ih]
      funext t
      exact (hstep j t).deriv
  refine ⟨hstep,hiter,fun n => ?_⟩
  exact contDiff_of_differentiable_iteratedDeriv (n := n) fun j _ => by
    rw [hiter]
    exact fun x => (hstep j x).differentiableAt

/-- Quadratic growth and its constants are preserved by Gaussian
smoothing at half the score. -/
theorem curvature_aggregate_growth (u : ℝ≥0) (f : ℝ → ℝ) (hf : Continuous f)
    (A s : ℝ) (hA : 0 ≤ A) (hs : 0 ≤ s) (hb : ∀ x, ‖f x‖ ≤ A*(x^2+s))
    (x : ℝ) :
    ‖curvatureAggregateWeight u f x‖ ≤ 4*A*(x^2+u+s) := by
  have hi₂ : Integrable (fun y : ℝ => y^2) (gaussianReal 0 u) :=
    (memLp_id_gaussianReal (μ := 0) (v := u) 2).integrable_sq
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := u)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at hvar
  simp only [sub_zero] at hvar
  have hbi : Integrable (fun y : ℝ => A*((x^2+s)+2*y^2)) (gaussianReal 0 u) :=
    ((integrable_const _).add (hi₂.const_mul _)).const_mul _
  unfold curvatureAggregateWeight
  rw [norm_mul,Nat.cast_ofNat,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := norm_integral_le_of_norm_le (f := fun y => f (x/2+y)) hbi (Filter.Eventually.of_forall
    (fun y => (hb (x/2+y)).trans (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (x/2-y),sq_nonneg x]) hA)))
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hi₂' : Integrable (fun y : ℝ => 2*y^2) (gaussianReal 0 u) := hi₂.const_mul _
  rw [integral_const_mul,integral_add (integrable_const (x^2+s)) hi₂',integral_const_mul,hvar]
  simp only [integral_const,probReal_univ,one_smul]
  nlinarith only [mul_nonneg hA (sq_nonneg x),mul_nonneg hA hs]

/-- A bounded derivative can be moved through the aggregate
smoothing without introducing a dependence on the variance. -/
theorem curvature_aggregate_derivative_bound (u : ℝ≥0) (f : ℝ → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hb : ∀ x, ‖f x‖ ≤ A) (j : ℕ) (x : ℝ) :
    ‖(1/2 : ℝ)^j*curvatureAggregateWeight u f x‖ ≤ 2*A := by
  have h := norm_integral_le_of_norm_le_const (μ := gaussianReal 0 u)
    (f := fun y : ℝ => f (x/2+y)) (C := A) (Filter.Eventually.of_forall fun y => hb (x/2+y))
  have hs : ‖curvatureAggregateWeight u f x‖ ≤ 2*A := by
    rw [curvatureAggregateWeight,norm_mul,Nat.cast_ofNat,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (by simpa using h) (by norm_num)
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ)^j)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))).trans hs

end WindowTree
