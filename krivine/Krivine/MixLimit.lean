module
public import Krivine.MixLaw

@[expose] public section
namespace Krivine.Mix
open Filter Topology Finset

/-- Uniform error for replacing falling factorials by ordinary powers after scaling. -/
lemma scaled_bounds (i k N : ℕ) (hi : i ≤ N) (hN : 0 < N) :
    (i.descFactorial k : ℝ) / (N : ℝ)^k ≤ ((i : ℝ)/N)^k ∧
    ((i : ℝ)/N)^k ≤ (i.descFactorial k : ℝ) / (N : ℝ)^k + (k:ℝ)^2 / N := by
  have hN' : 0 < (N : ℝ) := by positivity
  constructor
  · rw [div_pow]
    exact div_le_div_of_nonneg_right (by exact_mod_cast i.descFactorial_le_pow k) (by positivity)
  have ha : ‖(i : ℝ) / N‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_one hN']
    exact_mod_cast hi
  have hb : ‖((i-k : ℕ) : ℝ) / N‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity), div_le_one hN']
    exact_mod_cast (Nat.sub_le i k).trans hi
  have hdiff : ‖(i : ℝ)/N - ((i-k : ℕ) : ℝ)/N‖ ≤ (k:ℝ)/N := by
    have hsub : ((i-k : ℕ) : ℝ) ≤ i := by exact_mod_cast Nat.sub_le i k
    rw [← sub_div, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hsub) hN'.le)]
    apply div_le_div_of_nonneg_right _ hN'.le
    rw [sub_le_iff_le_add]
    exact_mod_cast (show i ≤ k + (i-k) by omega)
  have hsmall : (((i-k : ℕ):ℝ)/N)^k ≤ (i.descFactorial k : ℝ) / (N : ℝ)^k := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast le_trans (Nat.pow_le_pow_left (show i-k ≤ i+1-k by omega) k)
      (i.pow_sub_le_descFactorial k)
  have hp := FQFP.norm_pow_sub_pow_le_of_common_bound _ _ ha hb k
  simp only [one_pow, mul_one] at hp
  have h := hp.trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
  rw [Real.norm_eq_abs, ← mul_div_assoc, ← sq] at h
  linarith [le_abs_self (((i:ℝ)/N)^k - (((i-k : ℕ):ℝ)/N)^k)]

theorem scaled_factorial_limit (k : ℕ) :
    Tendsto (fun N : ℕ => (N.descFactorial k : ℝ)/(N:ℝ)^k) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => (k:ℝ)^2/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => 1 - (k:ℝ)^2/N) atTop (𝓝 1) :=
    by simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hh := (scaled_bounds N k N le_rfl hN).2
    rw [div_self (by positivity), one_pow] at hh
    exact sub_le_iff_le_add.mpr hh
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have hh := (scaled_bounds N k N le_rfl hN).1
    rwa [div_self (by positivity), one_pow] at hh

theorem moment_limit (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    Tendsto (moment x k) atTop (𝓝 (limitMoment x k)) := by
  let g (N : ℕ) := (N.descFactorial k : ℝ)/(N:ℝ)^k * limitMoment x k
  have h : Tendsto (fun N : ℕ => (k:ℝ)^2/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hg : Tendsto g atTop (𝓝 (limitMoment x k)) := by
    simpa only [one_mul] using (scaled_factorial_limit k).mul
      (tendsto_const_nhds (x := limitMoment x k))
  have hh : Tendsto (fun N : ℕ => g N + (k:ℝ)^2/N) atTop (𝓝 (limitMoment x k)) := by
    simpa only [add_zero] using hg.add h
  have he (N : ℕ) (hn : k ≤ N) :
      g N = ∑ i ∈ range (N+1), mass x N i * ((i.descFactorial k:ℝ)/(N:ℝ)^k) := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, factorial_moment x N k hn]
    exact (div_mul_eq_mul_div _ _ _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop k] with N hN hk
    rw [he N hk]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (scaled_bounds i k N (Nat.le_of_lt_succ (mem_range.mp hi)) hN).1 (mass_nonneg hx N i)
  · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop k] with N hN hk
    rw [he N hk, ← one_mul ((k:ℝ)^2/N), ← normalized x N, Finset.sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (scaled_bounds i k N (Nat.le_of_lt_succ (mem_range.mp hi)) hN).2 (mass_nonneg hx N i)

end Krivine.Mix
