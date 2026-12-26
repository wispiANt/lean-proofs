module

public import RadoDisk.Base
public import RadoDisk.Cap

/-! The three enlarged disks pay for their common central region only once. -/

public section
noncomputable section
namespace DiskSelection
open MeasureTheory Real Metric Set

private theorem central_charge :
    volume.real (closedBall (0 : ℂ) (7/2)) = π * (7/2)^2 := by
  rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.coe_toReal, mul_comm]
  rfl

theorem triple_cost {c d e : ℂ} {r s t : ℝ}
    (hr : 13/20 ≤ r) (hs : 13/20 ≤ s) (ht : 13/20 ≤ t)
    (hr1 : r ≤ 1) (hs1 : s ≤ 1) (ht1 : t ≤ 1)
    (hc : ‖c‖ ≤ 1+r) (hd : ‖d‖ ≤ 1+s) (he : ‖e‖ ≤ 1+t)
    (h : 3*(39/5) < (1+2*r)^2 + (1+2*s)^2 + (1+2*t)^2) :
    volume.real (closedBall c (2+r) ∪ (closedBall d (2+s) ∪ closedBall e (2+t))) ≤
      39/5 * (π*r^2 + (π*s^2 + π*t^2)) := by
  let U := closedBall c (2+r) ∪ (closedBall d (2+s) ∪ closedBall e (2+t))
  let B := closedBall (0 : ℂ) (7/2)
  have hcore : volume.real (U ∩ B) ≤ π * (7/2)^2 := by
    exact (measureReal_mono inter_subset_right (measure_closedBall_lt_top.ne)).trans_eq
      central_charge
  have hout : volume.real (U \ B) ≤ π*charge r + (π*charge s + π*charge t) := by
    unfold U
    rw [union_sdiff_distrib, union_sdiff_distrib]
    exact (measureReal_union_le _ _).trans <| add_le_add (cap_area hr hr1 hc)
      ((measureReal_union_le _ _).trans (add_le_add (cap_area hs hs1 hd) (cap_area ht ht1 he)))
  change volume.real U ≤ _
  rw [← sdiff_union_inter U B]
  refine (measureReal_union_le _ _).trans ((add_le_add hout hcore).trans ?_)
  unfold charge
  linarith only [mul_lt_mul_of_pos_left h pi_pos]

end DiskSelection
