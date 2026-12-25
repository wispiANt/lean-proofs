module

public import Shen.Structure.Circulation.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace BrualdiShen.Crossing
open Parameters

/-- Exact fractional matchings exist for every sampled partition in the stated range. -/
theorem weights_exist : WeightsExist := by
  obtain ⟨M,hM⟩ := uniform_budget (40 * (42240 * 2^32) * 96001^3)
  refine ⟨M,?_⟩
  intro r c hr hc _ _ h hrc _ A hA hd C
  obtain ⟨h1,h2,_,h4,_⟩ := hM h hrc
  set d := alphabet r with hdd
  have d0 : 0 < d := alphabet_pos hr
  have hγ : 0 < radius r ^ 4 := pow_pos (radius_pos hr) 4
  have hγ1 : radius r ^ 4 ≤ 1 := pow_le_one₀ (radius_pos hr).le (radius_le hr)
  have hd' : (0:ℝ) < d := by exact_mod_cast d0
  have h1' : (40 * (42240 * 2^32) * 96001^3 : ℝ) ≤ d := by exact_mod_cast h1
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast d0
  set γ := radius r ^ 4
  have hi : 1 ≤ γ * d := by
    have := mul_le_mul_of_nonneg_left h4 hγ.le
    rwa [mul_inv_cancel₀ hγ.ne'] at this
  have small : 1/(d:ℝ)^25 ≤ γ/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    have h16 : (16:ℝ) ≤ d := le_trans (by norm_num) h1'
    calc
      (16:ℝ) ≤ d * (γ*d) := by nlinarith
      _ = γ * d^2 := by ring
      _ ≤ γ * d^25 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by norm_num)) hγ.le
  have hL : ((1 + 96000*(d-1) : ℕ):ℝ) ≤ 96001 * d := by
    have : 1 + 96000*(d-1) ≤ 96001*d := by omega
    exact_mod_cast this
  exact C.weights hA hd (by norm_num) d0 hr hc
    ((Nat.one_le_pow _ _ d0).trans (size_lower hr)) hγ hγ1 small (by
      calc
        _ ≤ 40 * (42240 * 2^32) * (96001*(d:ℝ))^3 * (d:ℝ)^10 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 3
          have h10 : (0:ℝ) ≤ (d:ℝ)^10 := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by norm_num)) h10
        _ = (40 * (42240 * 2^32) * 96001^3) * (d:ℝ)^13 := by ring
        _ ≤ d * (d:ℝ)^13 := mul_le_mul_of_nonneg_right h1' (by positivity)
        _ = 1^3 * (d:ℝ)^14 := by ring
        _ ≤ (γ*d)^3 * (d:ℝ)^14 := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) hi 3) (by positivity)
        _ = γ^3 * (d:ℝ)^17 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d1 (by norm_num)) (by positivity))

end BrualdiShen.Crossing
