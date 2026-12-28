module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory

namespace WindowMerge

noncomputable section

/-- Recentring a square-integrable split cutoff at its own mean
only decreases the quadratic moment. -/
theorem measured_variance_le_raw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : Integrable X μ) (hX₂ : Integrable (fun x => (X x)^2) μ) (m : ℝ) :
    (∫ x, (X x-(∫ y, X y ∂μ))^2 ∂μ) ≤ ∫ x, (X x-m)^2 ∂μ := by
  let M := ∫ x, X x ∂μ
  have hform (a : ℝ) :
      (∫ x, (X x-a)^2 ∂μ) = (∫ x, (X x)^2 ∂μ)-2*a*M+a^2 := by
    have he (x : Ω) : (X x-a)^2 = (X x)^2-(2*a)*X x+a^2 := by ring
    simp_rw [he]
    have hi : Integrable (fun x => (X x)^2-(2*a)*X x) μ := hX₂.sub (hX.const_mul _)
    rw [integral_add hi (integrable_const _),integral_sub hX₂ (hX.const_mul (2*a)),
      integral_const_mul,integral_const]
    simp [M,measureReal_def]
  rw [hform M,hform m]
  nlinarith only [sq_nonneg (M-m)]

/-- Independent centered cutoff scores have additive quadratic
moments under their product law. -/
theorem measured_independent_split_second {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (X : Ω → ℝ) (Y : Ω' → ℝ)
    (hX : Integrable X μ) (hY : Integrable Y ν)
    (hX₂ : Integrable (fun x => (X x)^2) μ) (hY₂ : Integrable (fun y => (Y y)^2) ν)
    (h₁ : (∫ x, X x ∂μ) = 0) (h₂ : (∫ y, Y y ∂ν) = 0) :
    (∫ p, (X p.1+Y p.2)^2 ∂μ.prod ν) =
      (∫ x, (X x)^2 ∂μ)+(∫ y, (Y y)^2 ∂ν) := by
  let f (p : Ω × Ω') := (X p.1)^2
  let g (p : Ω × Ω') := (Y p.2)^2
  let h (p : Ω × Ω') := (2*X p.1)*Y p.2
  have hf : Integrable f (μ.prod ν) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable hX₂
  have hg : Integrable g (μ.prod ν) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp_of_integrable hY₂
  have hh : Integrable h (μ.prod ν) := (hX.const_mul 2).mul_prod hY
  have he : (fun p : Ω × Ω' => (X p.1+Y p.2)^2) = fun p => (f p+g p)+h p := by
    funext p
    dsimp only [f,g,h]
    ring
  have hfg : Integrable (fun p => f p+g p) (μ.prod ν) := hf.add hg
  rw [he,integral_add hfg hh,integral_add hf hg]
  have hfi : (∫ p, f p ∂μ.prod ν) = ∫ x, (X x)^2 ∂μ := by
    simpa [measureReal_def] using (integral_fun_fst (μ := μ) (ν := ν) (fun x => (X x)^2))
  have hgi : (∫ p, g p ∂μ.prod ν) = ∫ y, (Y y)^2 ∂ν := by
    simpa [measureReal_def] using (integral_fun_snd (μ := μ) (ν := ν) (fun y => (Y y)^2))
  have hhi : (∫ p, h p ∂μ.prod ν) = 0 := by
    rw [integral_prod_mul (μ := μ) (ν := ν) (fun x => 2*X x) Y,integral_const_mul,h₁,h₂,mul_zero]
  rw [hfi,hgi,hhi,add_zero]

end
end WindowMerge
