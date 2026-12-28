module

public import Joined.Tree.CurvatureAggregateWeight
public import Joined.Tree.CurvatureExactMeanParts

@[expose] public section

open Finset Window MeasureTheory ProbabilityTheory LastTools
open scoped BigOperators NNReal

namespace WindowTree

/-- Regressing a test with linearly growing derivative costs the
shift times the size of the two Gaussian means and the noise scale. -/
theorem curvature_gaussian_growth_shift
    (f f₁ : ℝ → ℝ) (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (hb : ∀ x, |f₁ x| ≤ A*(1+|x|)) (hg : ∀ x, |f x| ≤ D*(1+|x|)^2)
    (σ μ ν : ℝ) :
    |gaussianMean σ (fun x => f (μ+x)) - gaussianMean σ (fun x => f (ν+x))| ≤
      A* |μ-ν| *(1+|μ|+|ν|+2* |σ|) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hi (a : ℝ) : Integrable (fun z => f (a+σ*z)) gau :=
    integrable_growth (hfc.comp (by fun_prop)) (growth_affine hD hg a σ)
  have hi₂ : Integrable (fun z : ℝ => z^2) gau :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h₂ : (∫ z : ℝ, z^2 ∂gau) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa only [integral_id_gaussianReal,sub_zero,NNReal.coe_one] using h
  let b (z : ℝ) := A* |μ-ν| *(1+|μ|+|ν|+|σ| *(1+z^2))
  have hbi : Integrable b gau := (Integrable.add (integrable_const _)
    ((integrable_const 1).add hi₂ |>.const_mul |σ|)).const_mul _
  change |(∫ z, f (μ+σ*z) ∂gau) - (∫ z, f (ν+σ*z) ∂gau)| ≤ _
  rw [← integral_sub (hi μ) (hi ν),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbi (Filter.Eventually.of_forall fun z => ?_)).trans_eq ?_
  · let x := ν+σ*z
    let y := μ+σ*z
    have hab : ∀ t ∈ Set.Icc (min x y) (max x y), |t| ≤ |μ|+|ν|+|σ| * |z| := by
      intro t ht
      have hX : |x| ≤ |μ|+|ν|+|σ| * |z| := by
        dsimp [x]
        calc
          _ ≤ |ν|+|σ*z| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul]; linarith only [abs_nonneg μ]
      have hY : |y| ≤ |μ|+|ν|+|σ| * |z| := by
        dsimp [y]
        calc
          _ ≤ |μ|+|σ*z| := abs_add_le _ _
          _ ≤ _ := by rw [abs_mul]; linarith only [abs_nonneg ν]
      refine abs_le.mpr ⟨?_,?_⟩
      · exact (le_min (abs_le.mp hX).1 (abs_le.mp hY).1).trans ht.1
      · exact ht.2.trans (max_le (abs_le.mp hX).2 (abs_le.mp hY).2)
    have h := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_deriv_le
      (f := f) (C := A*(1+(|μ|+|ν|+|σ| * |z|)))
      (fun t _ => (hf t).differentiableAt)
      (fun t ht => by
        rw [(hf t).deriv,Real.norm_eq_abs]
        exact (hb t).trans (mul_le_mul_of_nonneg_left (add_le_add_right (hab t ht) _) hA))
      (Set.left_mem_uIcc) (Set.right_mem_uIcc)
    simp only [Real.norm_eq_abs,show y-x = μ-ν by dsimp [x,y]; ring] at h
    rw [Real.norm_eq_abs]
    change |f y-f x| ≤ b z
    refine h.trans ?_
    dsimp only [b]
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA (abs_nonneg _))
    have hz : |z| ≤ 1+z^2 := by
      have h := sq_nonneg (|z|-1)
      rw [sub_sq,sq_abs] at h
      nlinarith only [h,abs_nonneg z]
    linarith only [mul_le_mul_of_nonneg_left hz (abs_nonneg σ)]
  · dsimp only [b]
    have hB : Integrable (fun z : ℝ => |σ| *(1+z^2)) gau :=
      ((integrable_const 1).add hi₂).const_mul _
    rw [integral_const_mul, integral_add (integrable_const (1+|μ|+|ν|)) hB,integral_const_mul,
      integral_add (integrable_const 1) hi₂,h₂]
    simp only [integral_const,probReal_univ,one_smul]
    ring

/-- A linearly growing derivative suffices when changing the mean;
the variance estimate uses only the bounded second derivative. -/
theorem curvature_gaussian_growth_parameters
    (f f₁ f₂ f₃ : ℝ → ℝ) (A D : ℝ) (hA : 0 < A) (hD : 0 ≤ D)
    (hf : ∀ x, HasDerivAt f (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x ∧ HasDerivAt f₂ (f₃ x) x)
    (hb : ∀ x, |f₁ x| ≤ A*(1+|x|) ∧ |f₂ x| ≤ A ∧ |f₃ x| ≤ A)
    (hg : ∀ x, |f x| ≤ D*(1+|x|)^2) (μ ν σ τ : ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) :
    |gaussianMean σ (fun z => f (μ+z)) - gaussianMean τ (fun z => f (ν+z))| ≤
      A* |μ-ν| *(1+|μ|+|ν|+2* |σ|)+A*(|σ^2-τ^2|/2) := by
  let F := fun x => f x/A
  have hF : SmoothTest F := by
    refine ⟨fun x => f₁ x/A,fun x => f₂ x/A,fun x => f₃ x/A,?_⟩
    intro x
    obtain ⟨h₁,h₂,h₃⟩ := hf x
    refine ⟨h₁.div_const A,h₂.div_const A,h₃.div_const A,?_,?_⟩ <;>
      rw [abs_div,abs_of_pos hA,div_le_one hA]
    · exact (hb x).2.1
    · exact (hb x).2.2
  obtain ⟨_,_,_,_,hVar⟩ := WindowCompare.smooth_normal
  have hv := hVar σ τ hσ hτ (fun x => F (ν+x)) (Window.Pairs.translated_smooth_test F hF ν)
  have hG (s : ℝ) : gaussianMean s (fun x => F (ν+x)) = gaussianMean s (fun x => f (ν+x))/A := by
    simp only [gaussianMean,F,div_eq_mul_inv,integral_mul_const]
  rw [hG σ,hG τ,← sub_div,abs_div,abs_of_pos hA,div_le_iff₀ hA] at hv
  rw [mul_comm] at hv
  exact (abs_sub_le ..).trans (add_le_add
    (curvature_gaussian_growth_shift f f₁ A D hA.le hD (fun x => (hf x).1)
      (fun x => (hb x).1) hg σ μ ν) hv)

end WindowTree
