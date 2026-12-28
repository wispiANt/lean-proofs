module

public import Joined.Location.EndCentralSlope
public import Joined.Location.LocationSubpower

@[expose] public section

namespace Window.Location

open Filter
open scoped Topology

/-- The two terms in the likelihood error on the rank band have
scales (i/r)/s^(1/3) and (i/r)^2/s, with s the expected end rank. -/
theorem end_band_frequency_error (r B i k : ℝ) (hr : 0 < r) (hB : 0 < B)
    (hi : 0 ≤ i) (hk : |k-B/r| ≤ (B/r)^(2/3:ℝ)) :
    4*i*|k-(1/r)*B|/B+8*(1/r)*i^2/B ≤
      4*(i/r)/(B/r)^(1/3:ℝ)+8*(i/r)^2/(B/r) := by
  let s := B/r
  have hs : 0 < s := div_pos hB hr
  have hr' : r ≠ 0 := hr.ne'
  have he : (1/r)*B = s := by dsimp [s]; ring
  rw [he]
  change 4*i*|k-s|/B+8*(1/r)*i^2/B ≤ 4*(i/r)/s^(1/3:ℝ)+8*(i/r)^2/s
  have hFirst : 4*i*|k-s|/B ≤ 4*(i/r)/s^(1/3:ℝ) := by
    have hPower : s^(2/3:ℝ) * s^(1/3:ℝ) = s := by
      rw [← Real.rpow_add hs,show (2/3:ℝ)+1/3 = 1 by norm_num,Real.rpow_one]
    have hEq : 4*i*s^(2/3:ℝ)/B = 4*(i/r)/s^(1/3:ℝ) := by
      have hD : (s^(1/3:ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
      field_simp
      rw [show i*s^(2/3:ℝ)*r*s^(1/3:ℝ) = i*r*(s^(2/3:ℝ)*s^(1/3:ℝ)) by ring,hPower]
      dsimp [s]
      field_simp
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk (by positivity)) hB.le).trans_eq hEq
  refine add_le_add hFirst (le_of_eq ?_)
  dsimp [s]
  field_simp

/-- At the second clip scale both likelihood errors tend to zero,
including when lambda is unbounded. -/
theorem second_clip_likelihood_error {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) :
    Tendsto (fun i =>
      let lam := (s.params i).lam
      let P := (Split.pure (s.params i) (K i)).P
      4*lam/(P^(1/4:ℝ))^(1/3:ℝ)+8*lam^2/P^(1/4:ℝ)) atTop (𝓝 0) := by
  have h₁ := location_lambda_power_div_rank_power hs hCase hLoc 1 (1/12) zero_lt_one (by norm_num)
  have h₂ := location_lambda_power_div_rank_power hs hCase hLoc 2 (1/4) (by norm_num) (by norm_num)
  have hh := (h₁.const_mul 4).add (h₂.const_mul 8)
  simp only [Real.rpow_one,Real.rpow_ofNat,mul_zero,add_zero] at hh
  refine hh.congr' (.of_forall fun i => ?_)
  have hp : 0 ≤ (Split.pure (s.params i) (K i)).P := Real.sqrt_nonneg _
  dsimp only
  rw [← Real.rpow_mul hp, show (1/4:ℝ)*(1/3) = 1/12 by norm_num]
  ring

end Window.Location
