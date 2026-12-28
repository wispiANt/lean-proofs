module

public import Joined.TrialFourierDensity

@[expose] public section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace Window.Pairs
noncomputable section

private def wave {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x ξ : V) : ℂ := Complex.exp (((2 * Real.pi * ⟪ξ,x⟫ : ℝ) : ℂ) * Complex.I)

private theorem wave_unit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x ξ : V) : ‖wave x ξ‖ = 1 := by simp [wave, Complex.norm_exp]

private theorem wave_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (f : V → ℂ) (x y : V) :
    𝓕⁻ f (x+y) = ∫ ξ, f ξ * (wave x ξ * wave y ξ) := by
  rw [Real.fourierInv_eq']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only [wave, inner_add_right, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add,
    smul_eq_mul]
  ring

/-- Both frequencies use the same phase for every density, including
the derivative and the consecutive difference. -/
theorem trial_fourier_sum_representation {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] :
    ∃ (μ : Measure (V ⊕ W)) (phase : V × W → V ⊕ W → ℂ),
      (∀ x, Measurable (phase x)) ∧ (∀ x ξ, ‖phase x ξ‖ = 1) ∧
      ∀ (f : V → ℂ) (g : W → ℂ),
        Integrable (fun ξ => (1+‖ξ‖^2)*‖f ξ‖) →
        Integrable (fun ξ => (1+‖ξ‖^2)*‖g ξ‖) →
        ∃ ρ : V ⊕ W → ℂ, Integrable ρ μ ∧
          (∫ ξ, ‖ρ ξ‖ ∂μ) ≤ (∫ ξ, (1+‖ξ‖^2)*‖f ξ‖) + (∫ ξ, (1+‖ξ‖^2)*‖g ξ‖) ∧
          ∀ x y : V × W, 𝓕⁻ f (x.1+y.1) + 𝓕⁻ g (x.2+y.2) =
            ∫ ξ, ρ ξ * (phase x ξ * phase y ξ) ∂μ := by
  have hl : MeasurableEmbedding (@Sum.inl V W) :=
    ⟨Sum.inl_injective, measurable_inl, fun _ hs => measurableSet_inl_image.mpr hs⟩
  have hr : MeasurableEmbedding (@Sum.inr V W) :=
    ⟨Sum.inr_injective, measurable_inr, fun _ hs => measurableSet_inr_image.mpr hs⟩
  let μ := (volume : Measure V).map (@Sum.inl V W)
  let ν := (volume : Measure W).map (@Sum.inr V W)
  let phase (x : V × W) := Sum.elim (wave x.1) (wave x.2)
  have hm (x) : Measurable (phase x) := by
    apply Measurable.sumElim
    · exact (show Continuous (wave x.1) by unfold wave; fun_prop).measurable
    · exact (show Continuous (wave x.2) by unfold wave; fun_prop).measurable
  have hn (x : V × W) (ξ) : ‖phase x ξ‖ = 1 := by
    cases ξ <;> exact wave_unit _ _
  refine ⟨μ + ν, phase, hm, hn, ?_⟩
  intro f g hf hg
  obtain ⟨a, ha, hA, ea⟩ := trial_fourier_density f hf
  obtain ⟨b, hb, hB, eb⟩ := trial_fourier_density g hg
  let ρ := Sum.elim a b
  have h₁ : Integrable ρ μ := hl.integrable_map_iff.mpr ha
  have h₂ : Integrable ρ ν := hr.integrable_map_iff.mpr hb
  refine ⟨ρ, h₁.add_measure h₂, ?_, ?_⟩
  · rw [integral_add_measure h₁.norm h₂.norm, hl.integral_map, hr.integral_map]
    exact add_le_add hA hB
  intro x y
  have hi (ν₀ : Measure (V ⊕ W)) (h : Integrable ρ ν₀) :
      Integrable (fun ξ => ρ ξ * (phase x ξ * phase y ξ)) ν₀ :=
    h.mul_bdd ((hm x).mul (hm y)).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun ξ => by rw [norm_mul, hn, hn, one_mul])
  rw [ea, eb, wave_sum, wave_sum, integral_add_measure (hi μ h₁) (hi ν h₂),
    hl.integral_map, hr.integral_map]
  rfl

end
end Window.Pairs
