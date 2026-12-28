module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Joined.Location.LocationGeometry

@[expose] public section

open Filter
open scoped Topology

namespace Window.Location

/-- In the location cases lambda is eventually bounded by every
positive power of the natural rank scale. -/
theorem location_lambda_subpower {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    (q : ℝ) (hq : 0 < q) :
    ∀ᶠ i in atTop, (s.params i).lam ≤ (s.params i).W ^ q := by
  have hWt := Sequence.width_tendsto hs
  rcases hCase with ⟨L, hL, _⟩ | hΔ
  · have hPow := (tendsto_rpow_atTop hq).comp hWt
    filter_upwards [hL.2.eventually (gt_mem_nhds (show L < L + 1 by linarith)),
      hPow.eventually_ge_atTop (L+1)] with i h₁ h₂
    exact h₁.le.trans h₂
  · filter_upwards [hΔ.2.2 q hq, hWt.eventually_ge_atTop 1] with i hLog hW
    let a := s.params i
    have hWp : 0 < a.W := zero_lt_one.trans_le hW
    have hLamPos : 0 < a.lam := (by norm_num : 0 < (1 : ℝ) / 100).trans_le
      (Sequence.lambda_lower hs i)
    have h := (le_abs_self (Real.log a.lam)).trans hLog
    rw [abs_of_nonneg (Real.log_nonneg hW)] at h
    apply (Real.log_le_log_iff hLamPos (Real.rpow_pos_of_pos hWp _)).mp
    rw [Real.log_rpow hWp]
    exact h

/-- The same subpower bound holds at any pure width asymptotic to the
location width. A smaller exponent absorbs the comparison constant. -/
theorem location_rank_lambda_subpower {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) (q : ℝ) (hq : 0 < q) :
    ∀ᶠ i in atTop, (s.params i).lam ≤ (K i : ℝ) ^ q := by
  obtain ⟨c, _, hc, _, hComp⟩ := location_rank_comparison hs hCase hLoc
  have hWt := Sequence.width_tendsto hs
  have hPow := ((tendsto_rpow_atTop (show 0 < q/2 by positivity)).comp hWt).eventually_ge_atTop
    ((c ^ q)⁻¹)
  filter_upwards [location_lambda_subpower hs hCase (q/2) (by positivity), hComp,
    hWt.eventually_gt_atTop 1, hPow] with i hLam hComp hW hPow
  let a := s.params i
  have hw : 0 < a.W := zero_lt_one.trans hW
  have hcq := Real.rpow_pos_of_pos hc q
  have hDom : 1 ≤ c ^ q * a.W ^ (q/2) := by
    have h := mul_le_mul_of_nonneg_left hPow hcq.le
    rwa [mul_inv_cancel₀ hcq.ne'] at h
  have hCompare : a.W ^ (q/2) ≤ (c * a.W) ^ q := calc
    _ = 1 * a.W ^ (q/2) := by ring
    _ ≤ (c ^ q * a.W ^ (q/2)) * a.W ^ (q/2) :=
      mul_le_mul_of_nonneg_right hDom (Real.rpow_nonneg hw.le _)
    _ = (c * a.W) ^ q := by
      rw [mul_assoc, ← Real.rpow_add hw, show q/2+q/2 = q by ring, Real.mul_rpow hc.le hw.le]
  exact hLam.trans (hCompare.trans (Real.rpow_le_rpow (by positivity) hComp.1 hq.le))

/-- Arbitrary positive powers of lambda are negligible against every
positive power of the square-root rank scale. -/
theorem location_lambda_power_div_rank_power {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i => (s.params i).lam^a / (Split.pure (s.params i) (K i)).P^b) atTop (𝓝 0) := by
  let P (i : ℕ) := (Split.pure (s.params i) (K i)).P
  let q := b/(4*a)
  have hq : 0 < q := by dsimp [q]; positivity
  have hK := location_rank_tendsto hs hCase hLoc
  have hP : Tendsto P atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hK)
  have hlim : Tendsto (fun i => (P i)^(-(b/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := b/2) (by positivity)).comp hP
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg
    (Real.rpow_nonneg (Sequence.lambda_lower hs i |>.trans' (by norm_num)) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) ?_ hlim
  filter_upwards [location_rank_lambda_subpower hs hCase hLoc q hq,
    hP.eventually_gt_atTop 0] with i hi hPi
  have hp : 0 < (P i) := hPi
  have hk : (P i)^2 = (K i : ℝ) := Real.sq_sqrt (by positivity)
  have hL : 0 ≤ (s.params i).lam := (by norm_num : (0:ℝ) ≤ 1/100).trans (Sequence.lambda_lower hs i)
  change (s.params i).lam^a / (P i)^b ≤ _
  have hNum : (s.params i).lam^a ≤ (P i)^(b/2) := by
    refine (Real.rpow_le_rpow hL hi ha.le).trans_eq ?_
    rw [← hk, ← Real.rpow_natCast_mul hp.le, ← Real.rpow_mul hp.le]
    congr 1
    unfold q
    push_cast
    field_simp
    norm_num
  refine (div_le_div_of_nonneg_right hNum (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [← Real.rpow_sub hp]
  congr 1
  ring

end Window.Location
