module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Joined.RoundingRelativeError

@[expose] public section

open Filter
open scoped Topology

namespace WindowRanks

/-- A dyadic exceptional probability of order sqrt(η) gives the
relative limit using any fixed positive threshold. The threshold
can be sent to zero after taking the sequence limit. -/
theorem rounding_dyadic_probability_limit (P : ℝ → ℕ → ℝ)
    (hNonneg : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, 0 ≤ P δ i)
    (hMono : ∀ δ ε : ℝ, 0 < δ → δ ≤ ε → ∀ᶠ i in atTop, P ε i ≤ P δ i)
    (C : ℝ) (hC : 0 ≤ C) (E : ℝ → ℕ → ℝ)
    (hE : ∀ η : ℝ, 0 < η → Tendsto (E η) atTop (𝓝 0))
    (hP : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, P (η+η^(1/4 : ℝ)) i ≤ E η i+C*Real.sqrt η) :
    ∀ δ : ℝ, 0 < δ → Tendsto (P δ) atTop (𝓝 0) := by
  intro δ hδ
  apply tendsto_order.mpr
  constructor
  · intro y hy
    exact (hNonneg δ hδ).mono fun _ h => hy.trans_le h
  · intro y hy
    let η := min ((δ/2)^4) (min (δ/2) ((y/(2*(1+C)))^2))
    have hη : 0 < η := lt_min (pow_pos (by positivity) 4)
      (lt_min (by positivity) (sq_pos_of_pos (by positivity)))
    have hη₁ : η ≤ (δ/2)^4 := min_le_left _ _
    have hη₂ : η ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    have hη₃ : η ≤ (y/(2*(1+C)))^2 := (min_le_right _ _).trans (min_le_right _ _)
    have hPow : η^(1/4 : ℝ) ≤ δ/2 := by
      refine (Real.rpow_le_rpow hη.le hη₁ (by norm_num)).trans_eq ?_
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num
    have hηδ : η+η^(1/4 : ℝ) ≤ δ := by linarith only [hη₂,hPow]
    have hη₀ : 0 < η+η^(1/4 : ℝ) := add_pos_of_pos_of_nonneg hη (Real.rpow_nonneg hη.le _)
    have hSqrt : Real.sqrt η ≤ y/(2*(1+C)) :=
      (Real.sqrt_le_iff).mpr ⟨by positivity,hη₃⟩
    have hC' : C*Real.sqrt η ≤ y/2 := by
      refine (mul_le_mul_of_nonneg_left hSqrt hC).trans ?_
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 2*(1+C))).mpr
      nlinarith only [hy]
    filter_upwards [hMono _ δ hη₀ hηδ,hP η hη,(tendsto_order.mp (hE η hη)).2 (y/2) (by positivity)]
      with i h₁ h₂ h₃
    exact h₁.trans_lt (h₂.trans_lt (by linarith only [hC',h₃]))

end WindowRanks
