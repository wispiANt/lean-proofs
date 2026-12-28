module

public import FixedProof.LocationInput
public import FixedProof.ThirdRange

@[expose] public section

namespace Last

/-- Proposition 64 supplies the remaining Step input. The reference cut
comes from Theorem 56, and the transition to later cuts comes from Proposition 37. -/
theorem range_three_of_location_step {r a : ℕ} {C₁ : ℝ} (hr : 3 ≤ r)
    (step : RangeThreeStep r a C₁) : RangeThreeBlocks r a C₁ := by
  let ξ : ℝ := 1 / (16 * (a + 4))
  have denom : (1 : ℝ) ≤ 16 * ((a : ℝ) + 4) := by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ (a : ℝ))]
  have ξ0 : 0 < ξ := by unfold ξ; positivity
  have ξ1 : ξ ≤ 1 := (div_le_one (by positivity)).mpr denom
  refine range_three_of_step hr (fun γ hγ => ?_) step
  obtain ⟨T, H⟩ := initial_cut_of_location hr ξ0 ξ1 γ hγ
  exact ⟨T, fun x hT _ hlog => H x hT hlog.le⟩

end Last
