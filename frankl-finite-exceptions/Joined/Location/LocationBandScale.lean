module

public import Joined.Location.AuxiliaryWidth
public import Joined.Location.CentralRankBand

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

noncomputable def locationBandRadius (K : ℕ) : ℕ := ⌊√(K:ℝ)*Real.log (√(K:ℝ))⌋₊

theorem location_band_scale {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    (∀ᶠ i in atTop, 0 < locationBandRadius (K i) ∧
      (locationBandRadius (K i):ℝ) ≤ (K i:ℝ)/12) ∧
    Tendsto (fun i => ((s.params i).lam/(K i:ℝ))*(locationBandRadius (K i):ℝ)) atTop (𝓝 0) := by
  let P (i : ℕ) := (Split.pure (s.params i) (K i)).P
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (location_rank_tendsto hs hCase hLoc))
  have hlog := Real.tendsto_log_atTop.comp hP
  have hlogP : Tendsto (fun i => Real.log (P i)/P i) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero.comp hP
    simpa only [Function.comp_def,Real.rpow_one] using h
  have hlogS : Tendsto (fun i => Real.log (P i)/(P i)^(1/2:ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hP
  have hla := location_lambda_power_div_rank_power hs hCase hLoc 1 (1/2) zero_lt_one (by norm_num)
  simp only [Real.rpow_one] at hla
  have hPower : Tendsto (fun i => ((s.params i).lam/(P i)^(1/2:ℝ)) *
      (Real.log (P i)/(P i)^(1/2:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hla.mul hlogS
  have hP₂ (i : ℕ) : (P i)^2 = (K i:ℝ) := Real.sq_sqrt (by positivity)
  have hfloor (i : ℕ) (hp : 1 ≤ P i) : (locationBandRadius (K i):ℝ) ≤ P i*Real.log (P i) :=
    Nat.floor_le (mul_nonneg (zero_le_one.trans hp) (Real.log_nonneg hp))
  constructor
  · filter_upwards [hP.eventually_ge_atTop 1,hlog.eventually_ge_atTop 1,
      hlogP.eventually_lt_const (by norm_num : (0:ℝ) < 1/12)] with i hp hl hr
    change 1 ≤ Real.log (P i) at hl
    have hp' : 0 < P i := zero_lt_one.trans_le hp
    have hPLog : 1 ≤ P i*Real.log (P i) := by
      nlinarith only [mul_le_mul hp hl zero_le_one (zero_le_one.trans hp)]
    have hRad : 1 ≤ locationBandRadius (K i) := Nat.le_floor (by rw [Nat.cast_one]; exact hPLog)
    refine ⟨Nat.succ_le_iff.mp hRad,(hfloor i hp).trans ?_⟩
    have hh := (div_lt_iff₀ hp').mp hr
    rw [← hP₂]
    nlinarith only [mul_le_mul_of_nonneg_left hh.le hp'.le]
  · refine squeeze_zero' (.of_forall fun i => ?_) ?_ hPower
    · have h := (show (0:ℝ) ≤ 1/100 by norm_num).trans (Sequence.lambda_lower hs i)
      exact mul_nonneg (div_nonneg h (by positivity)) (by positivity)
    · filter_upwards [hP.eventually_ge_atTop 1] with i hp
      have hp' := zero_lt_one.trans_le hp
      have h := (show (0:ℝ) ≤ 1/100 by norm_num).trans (Sequence.lambda_lower hs i)
      refine (mul_le_mul_of_nonneg_left (hfloor i hp) (div_nonneg h (by positivity))).trans_eq ?_
      rw [← hP₂,div_mul_div_comm, ← Real.rpow_add hp',
        show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
      field_simp

end Window.Location
