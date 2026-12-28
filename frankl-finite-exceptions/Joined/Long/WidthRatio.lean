module

public import Joined.Window.LocationMinimum

@[expose] public section

open Finset Filter Window
open scoped Topology

namespace WindowLong

theorem location_widths_of_close {s : Sequence} (hs : s.Base) {K K' : ℕ → ℕ}
    (hLoc : LocationWidths s K) (hK : Tendsto K atTop atTop) (hPure : PureWidths s K')
    (hv : Tendsto (fun i => |(K' i : ℝ) - K i| / (K i : ℝ)) atTop (𝓝 0)) :
    LocationWidths s K' := by
  let a := s.params
  have hw : Tendsto (fun i => (width (a i) (K' i) : ℝ) / width (a i) (K i)) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hK.eventually_ge_atTop 1, Metric.tendsto_nhds.mp hv ε hε] with i hk hi
    have hkr : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i from hk)
    have hr : (0 : ℝ) < (a i).r := by
      exact_mod_cast ((by decide : 0 < 3).trans_le (hs.1 i).1.1)
    have hm : (0 : ℝ) < width (a i) (K i) := by
      exact_mod_cast (Nat.add_pos_left (show 0 < (a i).t from (hs.1 i).1.2.1) _)
    have he : (width (a i) (K' i) : ℝ) - width (a i) (K i) =
        (a i).r * ((K' i : ℝ) - K i) := by simp [width]; ring
    have hrm : ((a i).r : ℝ) * K i ≤ width (a i) (K i) := by
      simp only [width, Nat.cast_add, Nat.cast_mul]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hi
    rw [Real.dist_eq, div_sub_one hm.ne', abs_div, he, abs_mul, abs_of_pos hr, abs_of_pos hm]
    refine lt_of_le_of_lt ((div_le_div_iff₀ hm hkr).mpr ?_) hi
    have := mul_le_mul_of_nonneg_left hrm (abs_nonneg ((K' i : ℝ) - K i))
    linarith
  refine ⟨hPure, ?_⟩
  have h := hw.mul hLoc.2
  rw [one_mul] at h
  refine h.congr fun i => ?_
  have hm : (0 : ℝ) < width (a i) (K i) := by
    exact_mod_cast (Nat.add_pos_left (show 0 < (a i).t from (hs.1 i).1.2.1) _)
  rw [div_mul_div_comm, mul_comm ((width (a i) (K i) : ℕ) : ℝ), mul_div_mul_right _ _ hm.ne']

end WindowLong
