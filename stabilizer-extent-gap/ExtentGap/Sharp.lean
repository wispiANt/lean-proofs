module
public import ExtentGap.Envelope
public import ExtentGap.Upper

noncomputable section
@[expose] public section
open Classical Finset Filter Topology
namespace ExtentGap

theorem sqrt_risk
    {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hnr : n ≤ r^2) :
    totalRisk n (fun k => (k+1)*r) (threshold n ((10^80+6)*r)) < 1 := by
  unfold totalRisk
  calc
    _ ≤ ∑ _k ∈ range (n+1), (1:ℝ)/2^(n+1) := by
      apply sum_le_sum
      intro k hk
      have hkn := Nat.le_of_lt_succ (mem_range.mp hk)
      apply single_risk
      apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (moment_envelope hr (hkn.trans hnr)))).trans
      rw [← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith [Nat.mul_le_mul_right (k+1) hnr, Nat.zero_le (n*k)]
    _ < 1 := by
      rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc,mul_one,
        div_lt_iff₀ (by positivity),one_mul]
      exact_mod_cast (Nat.lt_two_pow_self (n := n+1))

theorem sqrt_at {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (hnr : n ≤ r^2) :
    (2:ℝ)^n / 2^(2*((10^80+6)*r)) ≤ gap n := by
  let L := (10^80+6)*r
  have hh := gap_from_count hn (by unfold threshold; positivity) _ (sqrt_risk hn hr hnr)
  apply le_trans _ hh
  rw [mul_comm 2 L, pow_mul, show 4 = 2 * 2 from rfl, pow_mul _ 2, div_pow, threshold,
    Real.sq_sqrt (by positivity)]
  field_simp
  exact le_rfl

theorem sqrt_lower {n : ℕ} (hn : 1 ≤ n) :
    (2:ℝ)^((n:ℝ) - (4 * ((10:ℝ)^80+6)) * Real.sqrt n) ≤ gap n := by
  let r := ⌈Real.sqrt n⌉₊
  have h1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hr : Real.sqrt n ≤ r := Nat.le_ceil _
  have hr1 : 1 ≤ r := by exact_mod_cast h1.trans hr
  have hn2 : n ≤ r^2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2
    rw [Real.sq_sqrt (by positivity)] at h
    exact_mod_cast h
  apply le_trans _ (sqrt_at hn hr1 hn2)
  rw [← Real.rpow_natCast 2 n, ← Real.rpow_natCast 2 (2*((10^80+6)*r)), ← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply sub_le_sub_left
  push_cast
  have hu : (r:ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ 2 * Real.sqrt n by linarith)
    (by positivity : (0:ℝ) ≤ (10:ℝ)^80+6)]


theorem sharp_bounds {n : ℕ} (hn : 1 ≤ n) :
    (2:ℝ)^((n:ℝ) - 4 * ((10:ℝ)^80+6) * Real.sqrt n) ≤ gap n ∧
    gap n ≤ 9604 * 2^n / ((n:ℝ)+1)^2 :=
  ⟨sqrt_lower hn,sharp_gap_upper n⟩

theorem sharp_limits :
    Tendsto (fun n => (gap n) ^ (1 / (n : ℝ))) atTop (𝓝 2) ∧
    Tendsto (fun n => gap n / 2 ^ n) atTop (𝓝 0) := by
  apply limits_of_bounds (C := 4 * ((10:ℝ)^80+6)) (D := 9604)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine ⟨sqrt_lower hn, (sharp_gap_upper n).trans ?_⟩
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

end ExtentGap
