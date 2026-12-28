module

public import Joined.TrialAllowedProduct
public import Joined.TrialAllowedSecond
public import Joined.TrialLineRegular

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace Window.Pairs
set_option maxHeartbeats 1500000

/-- Simultaneous inputs for the shifted and private comparisons, with
the same phases at all ranks and for both derivatives. -/
theorem trial_allowed_shift_inputs (C c : ℝ) :
    ∃ H : ℝ, ∀ (F : ℝ → ℝ → ℝ) (v : ℝ≥0), AllowedWeight F v C c →
    let Λ := ℝ ⊕ WithLp 2 (ℝ × ℝ)
    ∃ (μ : Measure Λ) (phase : ℝ × ℝ → Λ → ℂ),
      (∀ x, Measurable (phase x)) ∧ (∀ x ξ, ‖phase x ξ‖ = 1) ∧
      0 ≤ H ∧ ∀ P : ℝ, 1 ≤ P → ∀ (u : ℝ × ℝ), ‖u‖ = 1 → ∀ mixed : Bool,
      let D (p : ℝ × ℝ) : ℂ := (P * (F p.1 p.2 - F p.1 (p.2-1/P)) : ℝ)
      let B := if mixed then (fun p => D p - D (p-(0,1/P))) else D
      let δ : ℝ := if mixed then 1/P else 1
      let G (x y : ℝ × ℝ) (t : ℝ) := (B (x+y+t • u)).re
      ∃ (σ ρ : Λ → ℂ) (G' : ℝ × ℝ → ℝ × ℝ → ℝ → ℝ) (K : ℝ≥0),
        Integrable σ μ ∧ Integrable ρ μ ∧
        (∫ ξ, ‖σ ξ‖ ∂μ) ≤ H*δ ∧ (∫ ξ, ‖ρ ξ‖ ∂μ) ≤ H*δ ∧ (K : ℝ) = C*δ ∧
        (∀ x y t, HasDerivAt (G x y) (G' x y t) t) ∧
        (∀ x y, LipschitzWith K (G' x y)) ∧
        (∀ x y, G x y 0 = (∫ ξ, σ ξ * (phase x ξ * phase y ξ) ∂μ).re) ∧
        (∀ x y, G' x y 0 = (∫ ξ, ρ ξ * (phase x ξ * phase y ξ) ∂μ).re) := by
  obtain ⟨H,h₀⟩ := trial_allowed_product_representation C c
  refine ⟨H, ?_⟩
  intro F v hF Λ
  obtain ⟨μ, phase, hm, hn, hH, hrep⟩ := h₀ F v hF
  refine ⟨μ, phase, hm, hn, hH, ?_⟩
  intro P hP u hu mixed D B δ G
  obtain ⟨σ,σ',hs,hs',h₁,h₁',es⟩ := hrep P hP none
  obtain ⟨ρ,ρ',hr,hr',h₂,h₂',er⟩ := hrep P hP (some u)
  obtain ⟨hC,hD,hB,hDC,hBC⟩ := trial_allowed_second F v C c hF P hP
  let K : ℝ≥0 := ⟨C*δ, mul_nonneg hC (by unfold δ; split <;> positivity)⟩
  let G' (x y : ℝ × ℝ) (t : ℝ) := (fderiv ℝ B (x+y+t • u) u).re
  have hd : ContDiff ℝ 2 B := by unfold B; split <;> assumption
  have hk (p) : ‖iteratedFDeriv ℝ 2 B p‖ ≤ (K : ℝ) := by
    change _ ≤ C*δ
    cases mixed
    · simpa only [B, δ, Bool.false_eq_true, ite_false, mul_one] using hDC p
    · simpa only [B, δ, ite_true, mul_one_div] using hBC p
  have reg (x y) := trial_line_regular hd K hk (x+y) u hu.le
  refine ⟨if mixed then σ' else σ, if mixed then ρ' else ρ, G', K,
    by split <;> assumption, by split <;> assumption, ?_, ?_, rfl,
    fun x y => (reg x y).1, fun x y => (reg x y).2, ?_, ?_⟩
  · cases mixed
    · exact h₁
    · simpa [δ, div_eq_mul_inv] using h₁'
  · cases mixed
    · simpa [δ, hu] using h₂
    · simpa [δ, hu, div_eq_mul_inv] using h₂'
  · intro x y
    simp only [G, zero_smul, add_zero]
    cases mixed
    · exact congrArg Complex.re (es x y).1
    · exact congrArg Complex.re (es x y).2
  · intro x y
    simp only [G', zero_smul, add_zero]
    cases mixed
    · exact congrArg Complex.re (er x y).1
    · exact congrArg Complex.re (er x y).2

end Window.Pairs
