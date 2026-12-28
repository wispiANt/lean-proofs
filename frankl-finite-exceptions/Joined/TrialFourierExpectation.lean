module

public import Joined.TrialFourierTransfer

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Window.Pairs

section
attribute [local instance 1001] NormedField.toNormedCommRing
set_option maxHeartbeats 800000

private theorem finite_expect_integrable {Ω Λ : Type*} [MeasurableSpace Λ]
    (S : Finset Ω) (μ : Measure Λ) (F : Ω → Λ → ℂ)
    (hF : ∀ x ∈ S, Integrable (F x) μ) :
    Integrable (fun ξ => 𝔼 x ∈ S, F x ξ) μ := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  exact (integrable_finsetSum S hF).mul_const _

private theorem finite_expect_integral {Ω Λ : Type*} [MeasurableSpace Λ]
    (U : Finset Ω) (μ : Measure Λ) (G : Ω → Λ → ℂ)
    (hG : ∀ x ∈ U, Integrable (G x) μ) :
    (𝔼 x ∈ U, ∫ ξ, G x ξ ∂μ) = ∫ ξ, (𝔼 x ∈ U, G x ξ) ∂μ := by
  rw [expect_eq_sum_div_card]
  simp only [expect_eq_sum_div_card, div_eq_mul_inv]
  calc
    _ = (∫ ξ, ∑ x ∈ U, G x ξ ∂μ) * (U.card : ℂ)⁻¹ :=
      congrArg (fun z : ℂ => z * (U.card : ℂ)⁻¹) (integral_finsetSum U hG).symm
    _ = _ := (integral_mul_const _ _).symm

/-- A finite conditional law can integrate a Fourier representation
before or after averaging. The conditional sample space may depend
on the outer sample. -/
theorem trial_fourier_nested_expect_integral {Γ Ω Λ : Type*} [MeasurableSpace Λ]
    (S : Finset Γ) (T : Γ → Finset Ω) (μ : Measure Λ) (F : Γ → Ω → Λ → ℂ)
    (hF : ∀ a ∈ S, ∀ x ∈ T a, Integrable (F a x) μ) :
    (𝔼 a ∈ S, 𝔼 x ∈ T a, ∫ ξ, F a x ξ ∂μ) =
      ∫ ξ, (𝔼 a ∈ S, 𝔼 x ∈ T a, F a x ξ) ∂μ := by
  calc
    _ = 𝔼 a ∈ S, ∫ ξ, (𝔼 x ∈ T a, F a x ξ) ∂μ :=
      expect_congr rfl fun a ha => finite_expect_integral (T a) μ (F a) (hF a ha)
    _ = _ := finite_expect_integral S μ (fun a ξ => 𝔼 x ∈ T a, F a x ξ)
      fun a ha => finite_expect_integrable (T a) μ (F a) (hF a ha)

/-- A signed difference of two conditional orbit averages can be
bounded mode by mode and then integrated against the Fourier weight. -/
theorem trial_fourier_conditional_laws {Γ Ω Λ : Type*} [MeasurableSpace Λ]
    (S : Finset Γ) (T U : Γ → Finset Ω) (μ : Measure Λ)
    (w F : Γ → Ω → ℂ) (ρ : Λ → ℂ) (phase : Γ → Ω → Λ → ℂ)
    (C : ℝ) (hρ : Integrable ρ μ)
    (hp : ∀ a x, AEStronglyMeasurable (phase a x) μ)
    (hnorm : ∀ a x ξ, ‖phase a x ξ‖ ≤ 1)
    (hrep : ∀ a x, F a x = ∫ ξ, ρ ξ * phase a x ξ ∂μ)
    (hmode : ∀ ξ, ‖(𝔼 a ∈ S, 𝔼 x ∈ T a, w a x * phase a x ξ) -
      (𝔼 a ∈ S, 𝔼 x ∈ U a, w a x * phase a x ξ)‖ ≤ C) :
    ‖(𝔼 a ∈ S, 𝔼 x ∈ T a, w a x * F a x) -
        (𝔼 a ∈ S, 𝔼 x ∈ U a, w a x * F a x)‖ ≤ C * (∫ ξ, ‖ρ ξ‖ ∂μ) := by
  let G (a : Γ) (x : Ω) (ξ : Λ) := ρ ξ * (w a x * phase a x ξ)
  have hG (a : Γ) (x : Ω) : Integrable (G a x) μ := by
    have hi := (hρ.mul_bdd (hp a x) (ae_of_all _ (hnorm a x))).const_mul (w a x)
    convert hi using 1
    funext ξ
    dsimp only [G]
    ring
  have hweight (a : Γ) (x : Ω) : w a x * F a x = ∫ ξ, G a x ξ ∂μ := by
    rw [hrep a x, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    dsimp only [G]
    ring
  have hbranch (V : Γ → Finset Ω) :
      (𝔼 a ∈ S, 𝔼 x ∈ V a, w a x * F a x) =
        ∫ ξ, (𝔼 a ∈ S, 𝔼 x ∈ V a, G a x ξ) ∂μ := by
    simp only [hweight]
    exact trial_fourier_nested_expect_integral S V μ G fun a _ x _ => hG a x
  have hi (V : Γ → Finset Ω) : Integrable (fun ξ => 𝔼 a ∈ S, 𝔼 x ∈ V a, G a x ξ) μ :=
    finite_expect_integrable S μ _ fun a _ =>
      finite_expect_integrable (V a) μ _ fun x _ => hG a x
  rw [hbranch T, hbranch U, ← integral_sub (hi T) (hi U), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hρ.norm.const_mul C) ?_
  filter_upwards with ξ
  simp only [G, ← mul_expect, ← mul_sub, norm_mul]
  simpa only [mul_comm C] using mul_le_mul_of_nonneg_left (hmode ξ) (norm_nonneg (ρ ξ))

end
end Window.Pairs
