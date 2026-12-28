module

public import Joined.AllowedTrialFourier
public import Joined.TrialFourierSum

@[expose] public section

open MeasureTheory
open scoped FourierTransform NNReal

namespace Window.Pairs
set_option maxHeartbeats 1200000

/-- The four multipliers in the order comparison have a common
frequency space and the same separate unit phases for the two rows.
Use x=(X,z/P-X) and y=(-Y,-Y) for the trial at rank z. -/
theorem trial_allowed_product_representation (C c : ℝ) :
    ∃ K : ℝ, ∀ (F : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight F v C c →
    let Λ := ℝ ⊕ WithLp 2 (ℝ × ℝ)
    ∃ (μ : Measure Λ) (phase : ℝ × ℝ → Λ → ℂ),
      (∀ x, Measurable (phase x)) ∧ (∀ x ξ, ‖phase x ξ‖ = 1) ∧
      0 ≤ K ∧ ∀ P : ℝ, 1 ≤ P → ∀ u : Option (ℝ × ℝ),
      let D (p : ℝ × ℝ) : ℂ := (P * (F p.1 p.2 - F p.1 (p.2-1/P)) : ℝ)
      let A := u.elim D (fun v p => fderiv ℝ D p v)
      let Ddiff (p : ℝ × ℝ) := D p - D (p-(0,1/P))
      let B := u.elim Ddiff (fun v p => fderiv ℝ Ddiff p v)
      let scale := u.elim 1 (fun v => ‖v‖)
      ∃ σ ρ : Λ → ℂ, Integrable σ μ ∧ Integrable ρ μ ∧
        (∫ ξ, ‖σ ξ‖ ∂μ) ≤ K*scale ∧ (∫ ξ, ‖ρ ξ‖ ∂μ) ≤ K*scale/P ∧
        ∀ x y : ℝ × ℝ,
          A (x+y) = (∫ ξ, σ ξ * (phase x ξ * phase y ξ) ∂μ) ∧
          B (x+y) = (∫ ξ, ρ ξ * (phase x ξ * phase y ξ) ∂μ) := by
  obtain ⟨K,h₀⟩ := allowed_trial_fourier_uniform C c
  refine ⟨K, ?_⟩
  intro F v hF Λ
  let V := WithLp 2 (ℝ × ℝ)
  obtain ⟨μ, phase, hm, hn, hrep⟩ := trial_fourier_sum_representation (V := ℝ) (W := V)
  obtain ⟨hK,h⟩ := h₀ F v hF
  let lift (x : ℝ × ℝ) : ℝ × V := (x.1, WithLp.toLp 2 x)
  refine ⟨μ, fun x => phase (lift x), fun _ => hm _, fun _ => hn _, hK, ?_⟩
  intro P hP u D A Ddiff B scale
  obtain ⟨line,plane,diff,hl,hp,hd,h₁,h₂,he⟩ := h P hP u
  obtain ⟨σ,hσ,hs,es⟩ := hrep line plane hl hp
  obtain ⟨ρ,hρ,hr,er⟩ := hrep (fun _ => 0) diff (by simp) hd
  refine ⟨σ,ρ,hσ,hρ,hs.trans h₁,?_,?_⟩
  · exact hr.trans (by simpa only [norm_zero, mul_zero, integral_zero, zero_add] using h₂)
  intro x y
  refine ⟨(he (x+y)).1.trans (es (lift x) (lift y)), (he (x+y)).2.trans ?_⟩
  have hz : 𝓕⁻ (fun _ : ℝ => (0 : ℂ)) (x.1+y.1) = 0 := by simp [Real.fourierInv_eq]
  have he' := er (lift x) (lift y)
  simp only [lift, hz, zero_add] at he'
  exact he'

end Window.Pairs
