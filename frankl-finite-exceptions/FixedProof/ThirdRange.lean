module

public import FixedProof.MainRanges

@[expose] public section

namespace Last

/-- The Step conclusion of Proposition 64 at the cuts used by Proposition 37. -/
def RangeThreeStep (r a : ℕ) (C₁ : ℝ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δ₁ →
    ∀ (ε : ℝ) (D : ℕ), 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ ∃ T : ℕ,
      ∀ (x : Situation r), T ≤ x.t → x.Range C₁ →
      (x.t : ℝ) ^ (1 / (16 * (a + 4)) : ℝ) < Real.log (2 * x.w) →
      ∀ (m₀ K₀ : ℕ) (η₀ : ℝ), Cut r x.n x.t x.u x.d m₀ K₀ x.h η₀ x.F →
      ∀ (m K : ℕ) (η : ℝ), η ≤ η₁ → Cut r x.n x.t x.u x.d m K x.h η x.F →
        transition r m x.d K x.F δ₀ ≤ transition r m₀ x.d K₀ x.F δ₀ →
        |(m : ℝ) - m₀| * HH x.h m₀ ≤ transition r m₀ x.d K₀ x.F δ₀ →
        StepAt r x.n m x.d K x.h x.F δ₀ ε D

/-- Proposition 37 reduces range (III) to a close initial block and to Step
at the widths allowed by its reduction. The quality of the initial cut is
chosen after the quality needed for Step. -/
theorem range_three_of_step {r a : ℕ} {C₁ : ℝ} (hr : 3 ≤ r)
    (close : ∀ γ : ℝ, 0 < γ → ∃ T : ℕ, ∀ x : Situation r, T ≤ x.t → x.Range C₁ →
      (x.t : ℝ) ^ (1 / (16 * (a + 4)) : ℝ) < Real.log (2 * x.w) →
      ∃ K : ℕ, x.Near γ K)
    (step : RangeThreeStep r a C₁) :
    RangeThreeBlocks r a C₁ := by
  obtain ⟨δR, δR0, R⟩ := reduction_step hr
  obtain ⟨δS, δS0, S⟩ := step
  let δ₀ := min δR δS
  have δ0 : 0 < δ₀ := lt_min δR0 δS0
  obtain ⟨ε, D, ε0, R⟩ := R δ₀ δ0 (min_le_left _ _)
  obtain ⟨η₁, η10, T₁, S⟩ := S δ₀ δ0 (min_le_right _ _) ε D ε0
  obtain ⟨η₀, η00, R⟩ := R η₁ η10
  have r0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  let γ := min (η₀ / (4 * r)) (1 / (400 * r ^ 2))
  have γ0 : 0 < γ := by dsimp [γ]; positivity
  have hγR : 4 * r * γ ≤ η₀ := by
    have h : γ ≤ η₀ / (4 * r) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hγ : r * (4 * r * γ) ≤ 1 / 100 := by
    have h : γ ≤ 1 / (400 * r ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  obtain ⟨T₂, C⟩ := close γ γ0
  refine ⟨max T₁ T₂, fun x hT hR hIII => ?_⟩
  obtain ⟨K₀, near⟩ := C x ((le_max_right _ _).trans hT) hR hIII
  have cut := near.cut hr hγ
  exact R cut hγR (S x ((le_max_left _ _).trans hT) hR hIII (x.m K₀) K₀ (4 * r * γ) cut)

end Last
