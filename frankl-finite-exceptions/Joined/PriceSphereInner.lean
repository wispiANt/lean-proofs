module

public import Joined.PriceDirectionSupport
public import Joined.PriceNoiseBounds
public import Joined.PriceSphereFourth

@[expose] public section

/-! Correlation moments for two independent sphere directions. -/

open MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace Diffuse

private theorem priceSphereLaw_inner_integral_eq {n : ℕ} (hn : 0 < n) (v : Vec n)
    (hv : ‖v‖ = 1) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ x, F ⟪v,x⟫ ∂priceSphereLaw n) =
      (∫ x : Vec n, F (x ⟨0,hn⟩) ∂priceSphereLaw n) := by
  let i : Fin n := ⟨0,hn⟩
  let e : Vec n := PiLp.single 2 i (1 : ℝ)
  have he : ‖e‖ = 1 := by unfold e; rw [PiLp.norm_single]; norm_num
  have he' (x : Vec n) : ⟪e,x⟫ = x i := by
    rw [PiLp.inner_apply]
    simp [e,PiLp.single_apply,ite_mul,Finset.sum_ite_eq']
  have hnorm := priceSphereLaw_projection_eq v e (hv.trans he.symm)
  rw [← integral_map (by fun_prop : Measurable (fun x => ⟪v,x⟫)).aemeasurable hF.aestronglyMeasurable,
    hnorm,integral_map (by fun_prop : Measurable (fun x => ⟪e,x⟫)).aemeasurable hF.aestronglyMeasurable]
  simp only [he',i]

theorem priceSphereLaw_inner_second {n : ℕ} (hn : 0 < n) (v : Vec n) (hv : ‖v‖ = 1) :
    (∫ x, ⟪v,x⟫^2 ∂priceSphereLaw n) = 1/n := by
  rw [priceSphereLaw_inner_integral_eq hn v hv (fun u => u^2) (by fun_prop)]
  exact priceSphereLaw_coordinate_second ⟨0,hn⟩

theorem priceSphereLaw_inner_fourth {n : ℕ} (hn : 0 < n) (v : Vec n) (hv : ‖v‖ = 1) :
    (∫ x, ⟪v,x⟫^4 ∂priceSphereLaw n) = 3/(n*(n+2)) := by
  rw [priceSphereLaw_inner_integral_eq hn v hv (fun u => u^4) (by fun_prop)]
  exact priceSphereLaw_coordinate_fourth ⟨0,hn⟩

set_option maxHeartbeats 900000 in
theorem priceSphereLaw_inner_abs_moments {n : ℕ} (hn : 0 < n) (v : Vec n) (hv : ‖v‖ = 1) :
    (∫ x, |⟪v,x⟫| ∂priceSphereLaw n) ≤ Real.sqrt (1/n) ∧
      (∫ x, |⟪v,x⟫|^3 ∂priceSphereLaw n) ≤ Real.sqrt ((1/n)*(3/(n*(n+2)))) := by
  let μ := priceSphereLaw n
  let f (x : Vec n) := |⟪v,x⟫|
  have hf : MemLp f ∞ μ := by
    refine memLp_top_of_bound (by unfold f; fun_prop) 1 ?_
    filter_upwards [priceSphereLaw_ae_unit hn] with x hx
    have h := abs_real_inner_le_norm v x
    simpa [f,Real.norm_of_nonneg (abs_nonneg _),hv,hx] using h
  have hq : MemLp (fun x => (f x)^2) ∞ μ := by
    refine memLp_top_of_bound (by unfold f; fun_prop) 1 ?_
    filter_upwards [priceSphereLaw_ae_unit hn] with x hx
    have h : f x ≤ 1 := by simpa [f,hv,hx] using abs_real_inner_le_norm v x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq (one_pow _)
  have hf₂ := hf.mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)
  have hq₂ := hq.mono_exponent (show (2:ℝ≥0∞) ≤ ∞ from le_top)
  have h₁ := PriceNoise.cs hf₂ (memLp_const (1:ℝ))
  have h₂ := PriceNoise.cs hf₂ hq₂
  have he₂ (x : Vec n) : f x ^ 2 = ⟪v,x⟫^2 := sq_abs _
  have he₄ (x : Vec n) : (f x ^ 2)^2 = ⟪v,x⟫^4 := by rw [he₂]; ring
  have hc : (∫ _x : Vec n, (1:ℝ) ∂μ) = 1 := by simp [μ]
  change (∫ x, f x * 1 ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ _x : Vec n, (1:ℝ)^2 ∂μ) at h₁
  change (∫ x, f x * f x^2 ∂μ)^2 ≤ (∫ x, f x^2 ∂μ) * (∫ x, (f x^2)^2 ∂μ) at h₂
  have hproduct (x : Vec n) : f x * f x ^ 2 = f x ^ 3 := by ring
  simp only [mul_one,one_pow,hc,he₂] at h₁
  simp only [hproduct,he₄] at h₂
  simp only [he₂] at h₂
  change (∫ x, f x ∂μ)^2 ≤ ∫ x, ⟪v,x⟫^2 ∂priceSphereLaw n at h₁
  change (∫ x, f x^3 ∂μ)^2 ≤
    (∫ x, ⟪v,x⟫^2 ∂priceSphereLaw n) * (∫ x, ⟪v,x⟫^4 ∂priceSphereLaw n) at h₂
  rw [priceSphereLaw_inner_second hn v hv] at h₁ h₂
  rw [priceSphereLaw_inner_fourth hn v hv] at h₂
  exact ⟨Real.le_sqrt_of_sq_le h₁,Real.le_sqrt_of_sq_le h₂⟩

end Diffuse
