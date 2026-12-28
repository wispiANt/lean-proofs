module

public import Joined.Window.LocationRates
public import Joined.Window.WidthTransfer

@[expose] public section

open Filter
open scoped Topology

namespace Window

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

/-- On the diffuse location scale the precision budget also grows slower
than any fixed positive power of the square-root rank parameter. -/
theorem location_budget_subpower {s : Sequence} (hs : s.Base) (hCase : LocationCase s)
    {K : ℕ → ℕ} (hLoc : LocationWidths s K) {q : (i : ℕ) → PrecisionScore (s.params i).n}
    (hq : PrecisionBound s K q) (σ : ℝ) (hσ : 0 < σ) :
    ∀ᶠ i in atTop, (q i).budget (Split.pure (s.params i) (K i)) ≤
      (Split.pure (s.params i) (K i)).P ^ σ := by
  let b i := Split.pure (s.params i) (K i)
  have hK := (location_width_assumptionA hs hCase hLoc (c₁ := 1/3) le_rfl).1
  have hKt : Tendsto (fun i => (K i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hK
  have hBig := ((tendsto_rpow_atTop (show 0 < σ/4 by positivity)).comp hKt).eventually_ge_atTop 2
  filter_upwards [hBig, hK.eventually_ge_atTop 1, hq.2.1 1 one_pos,
    location_rank_lambda_subpower hs hCase hLoc (σ/4) (by positivity)]
    with i hBig hKi hScale hLam
  change (q i).budget (b i) ≤ (b i).P ^ σ
  have hKp : (0 : ℝ) < K i := by exact_mod_cast (show 0 < K i from hKi)
  have hLamPos : 0 ≤ (s.params i).lam := (by norm_num : 0 ≤ (1 : ℝ) / 100).trans
    (Sequence.lambda_lower hs i)
  have hSq : (q i).scale ^ 2 / (K i : ℝ) ≤ 1 := (div_le_one hKp).mpr (by
    simpa only [abs_of_nonneg (sq_nonneg ((q i).scale)), abs_of_nonneg hKp.le, one_mul] using hScale)
  have hP : (b i).P ^ σ = (K i : ℝ) ^ (σ/4) * (K i : ℝ) ^ (σ/4) := by
    change (Real.sqrt (K i : ℝ)) ^ σ = _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hKp.le, ← Real.rpow_add hKp]
    congr 1
    ring
  rw [hP, PrecisionScore.budget, mul_div_assoc]
  change 1 + (s.params i).lam * ((q i).scale^2 / (K i : ℝ)) ≤ _
  change (2 : ℝ) ≤ (K i : ℝ) ^ (σ / 4) at hBig
  have hUp := mul_le_mul_of_nonneg_left hSq hLamPos
  nlinarith only [hUp, hLam, hBig, mul_nonneg (sub_nonneg.mpr hBig)
    (show (0 : ℝ) ≤ (K i : ℝ) ^ (σ/4) from Real.rpow_nonneg hKp.le _)]

end Window
