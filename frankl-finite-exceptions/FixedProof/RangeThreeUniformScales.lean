module

public import FixedProof.Proposition64Interfaces
public import FixedProof.ThirdScales

@[expose] public section

namespace Last

/-- The transition ratio, the shift at square-root width, and the cut
quality are uniformly small on the range-(III) cuts. -/
theorem range_three_uniform_scales {r : ℕ} (hr : 3 ≤ r) {ξ δ₀ z : ℝ}
    (ξ0 : 0 < ξ) (δ0 : 0 < δ₀) (z0 : 0 < z) (z1 : z ≤ 1) :
    RangeThreeUniform r ξ (fun x m K η cut =>
      let S : ℝ := transition r m x.d K x.F δ₀
      let P := √(m : ℝ)
      1 ≤ S ∧ S * HH x.h m ≤ z ∧ S / P ≤ z ∧ x.h * S ≤ z ∧
        x.h * P ≤ z ∧ 1 / P ≤ z ∧ η ≤ z) := by
  obtain ⟨T, scales⟩ := range_three_scales hr ξ0 z0
  obtain ⟨γ, γ0, width⟩ := Cut.trans_spec hr δ0 z0 z1
  refine ⟨T, min γ z, lt_min γ0 z0, ?_⟩
  intro x K₀ m K η hx hl hw hn hη cut S P
  obtain ⟨S1, _, ws, _⟩ := width cut (hη.trans (min_le_left _ _))
  have e : S * HH x.h m = S * x.h + S / P := by unfold HH; rw [mul_add, mul_one_div]
  have ηz := hη.trans (min_le_right _ _)
  refine ⟨Nat.one_le_cast.mpr S1, ws, ?_, ?_, (scales x.toData hx hl cut).2, cut.P_inv_le.trans ηz, ηz⟩
  · rw [e] at ws
    nlinarith only [ws, mul_nonneg (show 0 ≤ S by positivity) x.h_pos.le]
  · rw [e] at ws
    have p0 : 0 < P := cut.P0
    linarith only [ws, div_nonneg (show 0 ≤ S by positivity) p0.le, mul_comm x.h S]

end Last
