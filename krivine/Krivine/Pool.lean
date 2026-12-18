module
public import Krivine.Power
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section


namespace Probe
theorem normalize (x : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (N.choose i : ℝ) *
      ((ascPochhammer ℝ i).eval (x/2) *
       (ascPochhammer ℝ (N-i)).eval ((1-x)/2))) =
       (ascPochhammer ℝ N).eval (1/2) := by
  rw [← ascPochhammer_eval_add_sum_range, show x/2 + (1-x)/2 = 1/2 by ring]

theorem reciprocal_diff {z w : ℂ} {m : ℝ} (hm : 0 < m)
    (hz : m ≤ ‖z‖) (hw : m ≤ ‖w‖) (n : ℕ) :
    ‖z⁻¹ ^ (n+1) - w⁻¹ ^ (n+1)‖ ≤ ((n:ℝ)+1) * (m⁻¹)^(n+2) * ‖z-w‖ := by
  have iz : ‖z⁻¹‖ ≤ m⁻¹ := by rw [norm_inv]; exact inv_anti₀ hm hz
  have iw : ‖w⁻¹‖ ≤ m⁻¹ := by rw [norm_inv]; exact inv_anti₀ hm hw
  have he : z⁻¹ - w⁻¹ = z⁻¹ * (w-z) * w⁻¹ := by
    have hnz := norm_pos_iff.mp (hm.trans_le hz)
    have hnw := norm_pos_iff.mp (hm.trans_le hw)
    field_simp
  refine (FQFP.norm_pow_sub_pow_le_of_common_bound z⁻¹ w⁻¹ iz iw (n+1)).trans ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, he, norm_mul, norm_mul, norm_sub_rev]
  calc
    _ ≤ ((n:ℝ)+1) * m⁻¹^n * (m⁻¹ * ‖z-w‖ * m⁻¹) := by gcongr
    _ = _ := by ring

end Probe
