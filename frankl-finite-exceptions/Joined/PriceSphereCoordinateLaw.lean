module

public import Joined.PriceGaussianRadialScale

@[expose] public section

/-! The first coordinate of a uniform direction, obtained by splitting
one Gaussian coordinate from the other coordinates. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

theorem priceSphereLaw_coordinate_conditional (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    ((priceSphereLaw (n+1)).map (fun x => x 0)) A =
      ∫⁻ y, ((gaussianReal 0 1).map (priceDirectionCosine (priceProductNorm y))) A
        ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let γ := gaussianReal 0 1
  let ν := Measure.pi (fun _ : Fin (n+1) => gaussianReal 0 1)
  let K := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  let f (z : ℝ × (Fin n → ℝ)) := priceDirectionCosine (priceProductNorm z.2) z.1
  have hf : Measurable f := by
    unfold f priceDirectionCosine
    have h := (price_productNorm_measurable n).comp
      (show Measurable (Prod.snd : ℝ × (Fin n → ℝ) → _) from measurable_snd)
    exact measurable_fst.div
      (Real.continuous_sqrt.measurable.comp ((measurable_fst.pow_const 2).add (h.pow_const 2)))
  have hν : ν.map K = γ.prod μ :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).map_eq
  have hEq : ((fun x : Vec (n+1) => x 0) ∘ sphereNormalize) ∘ (WithLp.toLp 2) = f ∘ K := by
    funext x
    have hN : ‖WithLp.toLp 2 x‖ = Real.sqrt ((x 0)^2+(priceProductNorm (K x).2)^2) := by
      rw [EuclideanSpace.norm_eq,price_productNorm_sq,Fin.sum_univ_succ]
      simp only [Real.norm_eq_abs,sq_abs]
      rfl
    change ‖WithLp.toLp 2 x‖⁻¹*x 0 = priceDirectionCosine (priceProductNorm (K x).2) (K x).1
    rw [hN,priceDirectionCosine,div_eq_mul_inv,mul_comm]
    rfl
  unfold priceSphereLaw
  have hProj : Measurable (fun x : Vec (n+1) => x 0) := by fun_prop
  rw [← map_pi_eq_stdGaussian,Measure.map_map hProj (sphereNormalize_measurable (n+1)),
    Measure.map_map (hProj.comp (sphereNormalize_measurable (n+1))) (by fun_prop),hEq,
    ← Measure.map_map hf K.measurable]
  change ((ν.map K).map f) A = _
  rw [hν,Measure.map_apply hf hA,Measure.prod_apply_symm (hf hA)]
  apply lintegral_congr_ae
  exact ae_of_all _ fun y => by
    have hm : Measurable (priceDirectionCosine (priceProductNorm y)) := by
      unfold priceDirectionCosine
      fun_prop
    change γ ((fun x : ℝ => (x,y)) ⁻¹' (f ⁻¹' A)) =
      ((gaussianReal 0 1).map (priceDirectionCosine (priceProductNorm y))) A
    rw [Measure.map_apply hm hA]
    rfl

theorem priceProductNorm_ae_pos (n : ℕ) (hn : 0 < n) :
    ∀ᵐ y ∂Measure.pi (fun _ : Fin n => gaussianReal 0 1), 0 < priceProductNorm y := by
  let μ := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
  let i : Fin n := ⟨0,hn⟩
  have hzero : ∀ᵐ y ∂μ, y i ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    have h := Measure.pi_map_eval (fun _ : Fin n => gaussianReal 0 1) i
    have hpre : μ ((fun y => y i) ⁻¹' ({0} : Set ℝ)) = 0 := by
      rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)]
      change (μ.map (fun y => y i)) {0} = _
      rw [show μ.map (fun y => y i) = gaussianReal 0 1 from by simpa [μ] using h]
      haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton _
    exact hpre
  filter_upwards [hzero] with y hy
  apply Real.sqrt_pos.mpr
  exact (sq_pos_of_ne_zero hy).trans_le (single_le_sum (fun j _ => sq_nonneg (y j)) (mem_univ i))

end Diffuse
