module

public import Joined.PriceFourierEnvelope

@[expose] public section

/-! Bounds after the diffusive change of variables in the Fourier
inversion integral. -/

open Set Filter MeasureTheory Metric Complex
open scoped Topology ENNReal
noncomputable section

namespace Diffuse

def priceFourierScale (m : ℕ) : ℝ := (Real.sqrt (m:ℝ))⁻¹

theorem price_scaled_profile_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ψ : E → ℂ) (hψ : Measurable ψ) (c : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hgap : ∀ x, ‖ψ x‖^2 ≤ 1-c*min 1 ‖x‖^2)
    (hL4 : Integrable (fun x => ‖ψ x‖^4))
    (m : ℕ) (hm : 4 ≤ m) (S : Set E) (hS : MeasurableSet S) :
    let a := priceFourierScale m
    let f (x : E) := ‖ψ (a • x)‖^m
    let G (x : E) := Real.exp (-(c/2)*‖x‖^2)
    let B := Real.exp (-(c*((m-4:ℕ):ℝ)/2))*(Real.sqrt (m:ℝ))^(Module.finrank ℝ E)
    Integrable f ∧ (∫ x in S, f x) ≤ (∫ x in S, G x)+B*(∫ x, ‖ψ x‖^4) := by
  intro a f G B
  let g (x : E) := ‖ψ (a • x)‖^4
  let A := Real.exp (-(c*((m-4:ℕ):ℝ)/2))
  have hM : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs := Real.sqrt_pos.mpr hM
  have ha : 0 < a := inv_pos.mpr hs
  have ha₂ : (m:ℝ)*a^2 = 1 := by
    unfold a priceFourierScale
    rw [inv_pow,Real.sq_sqrt hM.le,mul_inv_cancel₀ hM.ne']
  have hG : Integrable G := by
    have hc' : 0 < c/2 := by positivity
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (by simpa only [Complex.ofReal_re] using hc' : 0 < (↑(c/2) : ℂ).re) (0:ℂ) (0:E)).norm
    simpa only [G,inner_zero_right,zero_mul,add_zero,Complex.norm_exp,
      ← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re] using h
  have hg : Integrable g := by
    have hm : Measurable (fun x : E => a • x) := by fun_prop
    have hMap := Measure.map_addHaar_smul (volume : Measure E) ha.ne'
    have hi : Integrable (fun x => ‖ψ x‖^4) ((volume : Measure E).map (fun x => a • x)) := by
      rw [hMap]
      exact hL4.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure (f := fun x : E => a • x) (g := fun x : E => ‖ψ x‖^4)
      ((hψ.norm.pow_const 4).aestronglyMeasurable) hm.aemeasurable).mp hi
  have hF (x : E) : f x ≤ G x+A*g x := by
    have hE := price_fourier_linear_envelope ‖ψ (a • x)‖ c ‖a • x‖ (norm_nonneg _) hc.le hc₁
      (norm_nonneg _) (hgap (a • x))
    by_cases hx : ‖a • x‖ ≤ 1
    · rw [min_eq_right hx] at hE
      have h := pow_le_pow_left₀ (norm_nonneg _) hE m
      rw [← Real.exp_nat_mul,norm_smul,Real.norm_of_nonneg ha.le,mul_pow,
        show (m:ℝ)*(-(c/2)*(a^2*‖x‖^2)) = -((c/2)*((m:ℝ)*a^2)*‖x‖^2) by ring,
        ha₂,mul_one] at h
      have h' : f x ≤ G x := by unfold f G; simpa only [neg_mul] using h
      exact h'.trans (le_add_of_nonneg_right (by unfold A g; positivity))
    · rw [min_eq_left (lt_of_not_ge hx).le,one_pow,mul_one] at hE
      have h := pow_le_pow_left₀ (norm_nonneg _) hE (m-4)
      rw [← Real.exp_nat_mul,show (((m-4:ℕ):ℝ)*(-(c/2))) = -(c*((m-4:ℕ):ℝ)/2) by ring] at h
      have he : f x = ‖ψ (a • x)‖^(m-4)*g x := by
        unfold f g
        rw [← pow_add,Nat.sub_add_cancel hm]
      rw [he]
      exact (mul_le_mul_of_nonneg_right h (by unfold g; positivity)).trans (le_add_of_nonneg_left (by unfold G; positivity))
  have hFi : Integrable f := (hG.add (hg.const_mul A)).mono'
    (((hψ.comp (by fun_prop : Measurable (fun x : E => a • x))).norm.pow_const m).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      change ‖f x‖ ≤ _
      rw [Real.norm_of_nonneg (by unfold f; positivity)]
      exact hF x)
  have hBound := integral_mono (μ := volume.restrict S) hFi.integrableOn
    ((hG.add (hg.const_mul A)).integrableOn) hF
  have hInt : (∫ x, g x) = (Real.sqrt (m:ℝ))^(Module.finrank ℝ E)*(∫ x, ‖ψ x‖^4) := by
    exact Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖ψ x‖^4)
      (R := Real.sqrt (m:ℝ)) hs.le
  refine ⟨hFi,?_⟩
  change _ ≤ ∫ x in S, G x+A*g x at hBound
  rw [integral_add hG.integrableOn (hg.const_mul A).integrableOn,integral_const_mul] at hBound
  exact hBound.trans (by
    have hT := setIntegral_le_integral (s := S) hg (ae_of_all _ fun x => by unfold g; positivity)
    dsimp only [B]
    rw [mul_assoc,← hInt]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hT (show 0 ≤ A from Real.exp_nonneg _)) _)

end Diffuse
