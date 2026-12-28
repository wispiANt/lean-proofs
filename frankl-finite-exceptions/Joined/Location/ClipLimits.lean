module

public import Joined.Location.ClipNormalize
public import Joined.Location.LocationSubpower

@[expose] public section

namespace Window.Location

open Filter Asymptotics
open scoped Topology

/-- The first clip has a negligible variance cost on the scale Y+z. -/
theorem first_clip_variance_scale (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0))
    (hB : ∀ᶠ i in atTop, 0 < b i) :
    IsLittleO atTop (fun i => (b i)^(17/12 : ℝ)) b := by
  have hp : Tendsto (fun i => (b i)^(5/12 : ℝ)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) (5/12:ℝ)
      (Or.inr (by norm_num))).tendsto.comp hb
    change Tendsto (fun i => (b i)^(5/12:ℝ)) atTop (𝓝 ((0:ℝ)^(5/12:ℝ))) at h
    rwa [Real.zero_rpow (by norm_num : (5/12:ℝ) ≠ 0)] at h
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hB,hp.eventually_lt_const hc] with i hi hip
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hi,abs_of_nonneg (Real.rpow_nonneg hi.le _),
    show (17/12:ℝ) = 1+5/12 by norm_num, Real.rpow_add hi,Real.rpow_one]
  simpa only [mul_comm (b i)] using mul_le_mul_of_nonneg_left hip.le hi.le

/-- The second clip costs o(1/P) even when lambda grows. -/
theorem second_clip_variance_scale {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    IsLittleO atTop
      (fun i => let P := (Split.pure (s.params i) (K i)).P
        P^(1/4:ℝ)*((s.params i).lam/P)^(5/3:ℝ))
      (fun i => ((Split.pure (s.params i) (K i)).P)⁻¹) := by
  let P (i : ℕ) := (Split.pure (s.params i) (K i)).P
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hlim := location_lambda_power_div_rank_power hs hCase hLoc (5/3) (5/12) (by norm_num) (by norm_num)
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hP.eventually_gt_atTop 0,hlim.eventually_lt_const hc] with i hi hlim
  let lam := (s.params i).lam
  have hlam : 0 ≤ lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
  change ‖(P i)^(1/4:ℝ)*(lam/P i)^(5/3:ℝ)‖ ≤ c*‖(P i)⁻¹‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hi.le _) (Real.rpow_nonneg (div_nonneg hlam hi.le) _)),
    abs_of_nonneg (inv_nonneg.mpr hi.le),
    Real.div_rpow hlam hi.le]
  change lam^(5/3:ℝ)/(P i)^(5/12:ℝ) < c at hlim
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hlim.le (inv_nonneg.mpr hi.le))
  apply le_of_eq
  calc
    _ = lam^(5/3:ℝ) * ((P i)^(1/4:ℝ)/(P i)^(5/3:ℝ)) := by ring
    _ = lam^(5/3:ℝ) * (P i)^((1/4:ℝ)-5/3) := by rw [Real.rpow_sub hi]
    _ = lam^(5/3:ℝ) * (P i)^(-(5/12:ℝ)+(-1)) := by norm_num
    _ = _ := by rw [Real.rpow_add hi,Real.rpow_neg hi.le,Real.rpow_neg_one]; ring

end Window.Location
