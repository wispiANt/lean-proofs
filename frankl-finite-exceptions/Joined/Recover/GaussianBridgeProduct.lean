module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Prod
public import Joined.Recover.BridgeInputs

@[expose] public section

open Diffuse MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Window.Recover
noncomputable section

abbrev bridgeOrthogonal {n : ℕ} (u : Vec n) := (ℝ ∙ u)ᗮ

noncomputable def bridgeCombine {n : ℕ} (u : Vec n) (p : ℝ × bridgeOrthogonal u) : Vec n :=
  p.1 • u + p.2.val

theorem bridgeOrthogonal_inner {n : ℕ} (u : Vec n) (p : bridgeOrthogonal u) :
    inner ℝ u p.val = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp p.property

theorem bridgeCombine_continuous {n : ℕ} (u : Vec n) : Continuous (bridgeCombine u) := by
  unfold bridgeCombine
  fun_prop

set_option maxHeartbeats 1000000 in
/-- Standard Gaussian measure decomposes into independent scalar and
perpendicular components along any unit direction. -/
theorem bridge_gaussian_product {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1) :
    MeasurePreserving (bridgeCombine u)
      ((gaussianReal 0 1).prod (stdGaussian (bridgeOrthogonal u))) (stdGaussian (Vec n)) := by
  refine ⟨(bridgeCombine_continuous u).measurable,?_⟩
  let K := bridgeOrthogonal u
  apply Measure.ext_of_charFun
  funext v
  let w := K.orthogonalProjectionOnto v
  let c := inner ℝ u v
  have hDecomp : c • u+(w : Vec n)=v := by
    rw [← Submodule.starProjection_unit_singleton (𝕜 := ℝ) hu v]
    exact (ℝ ∙ u).starProjection_add_starProjection_orthogonal v
  have hw : inner ℝ (c • u) (w : Vec n) = 0 := by
    rw [real_inner_smul_left,bridgeOrthogonal_inner u w,mul_zero]
  have hNorm : ‖v‖^2=c^2+‖w‖^2 := by
    rw [← hDecomp,norm_add_sq_real,hw,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,mul_zero,add_zero,← Submodule.coe_norm]
  have hInner (p : ℝ × K) : inner ℝ (bridgeCombine u p) v =
      p.1*c+inner ℝ p.2 w := by
    rw [bridgeCombine,inner_add_left,real_inner_smul_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [charFun_apply,integral_map (bridgeCombine_continuous u).measurable.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : Vec n => Complex.exp (↑(inner ℝ x v)*Complex.I)) _)]
  change (∫ p : ℝ × K, Complex.exp (↑(inner ℝ (bridgeCombine u p) v)*Complex.I)
    ∂(gaussianReal 0 1).prod (stdGaussian K)) = _
  let F (t : ℝ) := Complex.exp (↑(t*c)*Complex.I)
  let G (x : K) := Complex.exp (↑(inner ℝ x w)*Complex.I)
  have hProd := integral_prod_mul (μ := gaussianReal 0 1) (ν := stdGaussian K) F G
  calc
    _ = (∫ p : ℝ × K, F p.1*G p.2 ∂(gaussianReal 0 1).prod (stdGaussian K)) := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      rw [hInner p,Complex.ofReal_add,add_mul,Complex.exp_add]
    _ = (∫ t, F t ∂gaussianReal 0 1) * ∫ x, G x ∂stdGaussian K := hProd
    _ = charFun (gaussianReal 0 1) c * charFun (stdGaussian K) w := by
      rw [charFun_apply_real, charFun_apply]
      simp only [F,G,Complex.ofReal_mul,mul_comm (c : ℂ)]
    _ = Complex.exp (-(Complex.ofReal ‖v‖)^2/2) := by
      rw [charFun_gaussianReal c, charFun_stdGaussian w, ← Complex.exp_add]
      congr 1
      simp only [NNReal.coe_one,Complex.ofReal_zero,Complex.ofReal_one,mul_zero,zero_mul,one_mul,zero_sub]
      have hCast : (Complex.ofReal ‖v‖)^2=(c : ℂ)^2+(Complex.ofReal ‖w‖)^2 := by exact_mod_cast hNorm
      rw [hCast]
      ring
    _ = _ := (charFun_stdGaussian v).symm

end

end Window.Recover
