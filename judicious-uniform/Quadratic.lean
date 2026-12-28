module

public import WeightedLimits

@[expose] public section

open Finset
namespace AllColours.Large

theorem quadratic {r : ℕ} (hr : 100 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    1+r*x+49/100*((r:ℝ)*x)^2 ≤ (1+x)^r := by
  have hs : ({0,1,2} : Finset ℕ) ⊆ range (r+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    exact mem_range.mpr (by omega)
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => x^i * (1:ℝ)^(r-i) * (r.choose i:ℝ))
    hs (fun _ _ _ => by positivity)
  rw [sum_insert (by simp),sum_insert (by simp),sum_singleton,← add_pow,add_comm x] at hh
  have he : (r.choose 2:ℝ)*2 = (r:ℝ)*(r-1:ℝ) := by
    have h := congrArg Nat.cast (Nat.choose_succ_right_eq r 1) (β := ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r)] at h
    norm_num at h
    exact h
  have h1 : (100:ℝ) ≤ r := by exact_mod_cast hr
  have h2 : 49/100*(r:ℝ)^2 ≤ r.choose 2 := by nlinarith
  simp only [one_pow,pow_zero,pow_one,mul_one,Nat.choose_zero_right,Nat.cast_one,
    Nat.choose_one_right] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h2 (sq_nonneg x)]

theorem amortize {r : ℕ} (hr : 100 ≤ r) {x t z : ℝ} (hx : 0 ≤ x) (ht : 4/3 ≤ t)
    (hz : r*z ≤ r*x+1/32) : r/(1+(t-1)*(1+x)^r)*z ≤ 9/10 := by
  have ht0 : 0 ≤ t-1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h := mul_le_mul (show 1/3 ≤ t-1 by linarith) (quadratic hr hx)
    (by positivity) ht0
  linarith only [h,hz,sq_nonneg ((r:ℝ)*x-50/21)]

end AllColours.Large
