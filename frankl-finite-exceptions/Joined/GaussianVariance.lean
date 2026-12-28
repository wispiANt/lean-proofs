module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Joined.LastTools.GaussInt

@[expose] public section

open MeasureTheory
open LastTools

namespace WindowCompare

/-- The variance comparison in §2.12 for the same smooth test, including
zero variance. The cubic derivative bound is unnecessary in this clause. -/
theorem gaussian_variance_comparison {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    {f f₁ f₂ : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hf₂ : Continuous f₂)
    (hB : ∀ x, |f₂ x| ≤ 1) :
    |(∫ z, f (σ * z) ∂gau) - (∫ z, f (τ * z) ∂gau)| ≤ |σ^2 - τ^2| / 2 := by
  suffices hordered : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      |(∫ z, f (s * z) ∂gau) - (∫ z, f (t * z) ∂gau)| ≤ |s^2 - t^2| / 2 by
    rcases le_total σ τ with h | h
    · exact hordered σ τ hσ h
    · simpa only [abs_sub_comm] using hordered τ σ hτ h
  intro s t hs hst
  rcases eq_or_lt_of_le (hs.trans hst) with ht | ht
  · have he : s = t := le_antisymm hst (ht ▸ hs)
    simp [he]
  let G (θ : ℝ) := ∫ z, f (Real.sin θ * t * z) ∂gau
  let H (θ : ℝ) := (Real.sin θ * t)^2 / 2
  have hb₂ (x : ℝ) : |f₂ x| ≤ (1 : ℝ) * (1 + |x|)^0 := by simpa using hB x
  have hb₁ := growth_of_deriv hf₁ zero_le_one hb₂
  have hc₁ := continuous_iff_continuousAt.mpr fun x => (hf₁ x).continuousAt
  have hG (θ : ℝ) : HasDerivAt G
      (Real.cos θ * Real.sin θ * t^2 * (∫ z, f₂ (Real.sin θ * t * z) ∂gau)) θ := by
    have hg := hasDerivAt_interp hf hc₁ (by positivity : 0 ≤ |f₁ 0| + 1) hb₁ 0 t θ
    simp only [zero_mul, zero_add, mul_zero, neg_zero] at hg
    refine hg.congr_deriv ?_
    have hi := (gau_ibp_affine hf₁ hf₂ zero_le_one hb₂ 0 (Real.sin θ * t) 0
      (Real.cos θ * t)).2
    simp only [zero_mul, zero_add] at hi
    rw [hi, integral_const_mul]
    ring
  have hH (θ : ℝ) : HasDerivAt H (Real.cos θ * Real.sin θ * t^2) θ := by
    convert (((Real.hasDerivAt_sin θ).mul_const t).pow 2).div_const 2 using 1 <;> ring
  have hI (θ : ℝ) : |∫ z, f₂ (Real.sin θ * t * z) ∂gau| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le (f := fun z => f₂ (Real.sin θ * t * z))
      (integrable_const (μ := gau) (1 : ℝ))
      (Filter.Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hB (Real.sin θ * t * z))
  let a := Real.arcsin (s / t)
  have ha₀ : 0 ≤ a := by
    dsimp [a]
    exact Real.arcsin_nonneg.mpr (div_nonneg hs ht.le)
  have ha₁ : a ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hasin : Real.sin a * t = s := by
    rw [Real.sin_arcsin (by linarith [div_nonneg hs ht.le]) ((div_le_one ht).mpr hst),
      div_mul_cancel₀ _ ht.ne']
  have hm : |G (Real.pi/2) - G a| ≤ H (Real.pi/2) - H a := by
    rw [← Real.norm_eq_abs]
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (a := a) (b := Real.pi/2) (f := fun θ => G θ - G a) (B := fun θ => H θ - H a)
      (f' := fun θ => Real.cos θ * Real.sin θ * t^2 * (∫ z, f₂ (Real.sin θ * t * z) ∂gau))
      (B' := fun θ => Real.cos θ * Real.sin θ * t^2)
      (fun θ _ => ((hG θ).sub_const (G a)).continuousAt.continuousWithinAt)
      (fun θ _ => ((hG θ).sub_const (G a)).hasDerivWithinAt)
      (by simp) (fun θ => (hH θ).sub_const (H a)) ?_ ⟨ha₁, le_rfl⟩
    intro θ hθ
    have h₁ := Real.sin_nonneg_of_nonneg_of_le_pi (ha₀.trans hθ.1) (by linarith [hθ.2, Real.pi_pos])
    have h₂ := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [ha₀.trans hθ.1, Real.pi_pos], hθ.2.le⟩)
    have hcoef : 0 ≤ Real.cos θ * Real.sin θ * t^2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoef]
    exact mul_le_of_le_one_right hcoef (hI θ)
  have hsq : s ^ 2 ≤ t ^ 2 := by nlinarith
  rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.mpr hsq), neg_sub, sub_div]
  simpa only [G, H, hasin, Real.sin_pi_div_two, one_mul] using hm

end WindowCompare
