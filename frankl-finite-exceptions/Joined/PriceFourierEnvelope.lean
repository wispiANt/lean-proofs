module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Joined.PriceSpectralGap

@[expose] public section

/-! Integrable bounds for the powers of a characteristic function. -/

open Set Filter MeasureTheory Complex
open scoped Topology ENNReal
noncomputable section

namespace Diffuse

theorem price_fourier_linear_envelope (u c t : ℝ) (hu : 0 ≤ u) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (ht : 0 ≤ t) (h₁ : u^2 ≤ 1-c*min 1 t^2) :
    u ≤ Real.exp (-(c/2)*min 1 t^2) := by
  let δ := c*min 1 t^2/2
  have hδ₀ : 0 ≤ δ := by unfold δ; positivity
  have hδ₁ : δ ≤ 1/2 := by
    have ht₁ : (min 1 t)^2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (le_min zero_le_one ht) (min_le_left 1 t) 2
    have h := mul_le_mul hc₁ ht₁ (by positivity) zero_le_one
    unfold δ
    linarith only [h]
  have hq : u^2 ≤ (1-δ)^2 := by
    change u^2 ≤ (1-δ)^2
    have he : 2*δ = c*min 1 t^2 := by unfold δ; ring
    nlinarith only [h₁,he,sq_nonneg δ]
  have h := le_of_sq_le_sq hq (by linarith only [hδ₁])
  refine h.trans ?_
  have hg := Real.add_one_le_exp (-δ)
  convert hg using 1 <;> unfold δ <;> ring

set_option maxHeartbeats 800000 in
theorem price_fourier_powers_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ψ : E → ℂ) (hψ : Measurable ψ) (c : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hgap : ∀ x, ‖ψ x‖^2 ≤ 1-c*min 1 ‖x‖^2)
    (hL4 : Integrable (fun x => ‖ψ x‖^4))
    (n : ℕ) (hn : 4 ≤ n) :
    Integrable (fun x => ‖ψ x‖^n) ∧
      (∫ x, ‖ψ x‖^n) ≤
        (∫ x : E, Real.exp (-(c*(n:ℝ)/2)*‖x‖^2)) +
          Real.exp (-(c*((n-4:ℕ):ℝ)/2))*(∫ x, ‖ψ x‖^4) := by
  let G (x : E) := Real.exp (-(c*(n:ℝ)/2)*‖x‖^2)
  let A := Real.exp (-(c*((n-4:ℕ):ℝ)/2))
  have hG : Integrable G := by
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hc' : 0 < c*(n:ℝ)/2 := by positivity
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by simpa only [Complex.ofReal_re] using hc' : 0 < (↑(c*(n:ℝ)/2) : ℂ).re)
      (0:ℂ) (0:E)).norm
    simpa only [G,inner_zero_right,zero_mul,add_zero,Complex.norm_exp,Complex.re_ofReal_mul,
      ← Complex.ofReal_pow,← Complex.ofReal_neg,Complex.ofReal_re] using h
  have hB (x : E) : ‖ψ x‖^n ≤ G x+A*‖ψ x‖^4 := by
    have hE := price_fourier_linear_envelope ‖ψ x‖ c ‖x‖ (norm_nonneg _) hc.le hc₁
       (norm_nonneg _) (hgap x)
    by_cases hx : ‖x‖ ≤ 1
    · rw [min_eq_right hx] at hE
      have h := pow_le_pow_left₀ (norm_nonneg _) hE n
      rw [← Real.exp_nat_mul] at h
      have he : ((n:ℝ)*(-(c/2)*‖x‖^2)) = -(c*(n:ℝ)/2)*‖x‖^2 := by ring
      rw [he] at h
      exact h.trans (le_add_of_nonneg_right (by unfold A; positivity))
    · rw [min_eq_left (lt_of_not_ge hx).le,one_pow,mul_one] at hE
      have h := pow_le_pow_left₀ (norm_nonneg _) hE (n-4)
      rw [← Real.exp_nat_mul,show (((n-4:ℕ):ℝ)*(-(c/2))) = -(c*((n-4:ℕ):ℝ)/2) by ring] at h
      have he : ‖ψ x‖^n = ‖ψ x‖^(n-4)*‖ψ x‖^4 := by
        rw [← pow_add,Nat.sub_add_cancel hn]
      rw [he]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans
        (le_add_of_nonneg_left (Real.exp_nonneg _))
  have hI : Integrable (fun x => ‖ψ x‖^n) :=
    (hG.add (hL4.const_mul A)).mono' (hψ.norm.pow_const n).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        exact hB x)
  have h := integral_mono hI (hG.add (hL4.const_mul A)) hB
  exact ⟨hI,by simpa only [Pi.add_apply,integral_add hG (hL4.const_mul A),integral_const_mul] using h⟩

end Diffuse
