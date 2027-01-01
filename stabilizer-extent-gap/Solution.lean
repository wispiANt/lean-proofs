module
public import ExtentGap

public section
open Classical Filter Topology
namespace ExtentGap

theorem bounds (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ)^((n : ℝ) - 4 * ((10 : ℝ)^80 + 6) * Real.sqrt n) ≤ gap n ∧
    gap n ≤ 9604 * 2^n / ((n : ℝ) + 1)^2 :=
  sharp_bounds hn

theorem unequalWidths {m n : ℕ} (u : Bits m → ℂ) (v : Bits n → ℂ) :
    ratio u v ≤ 9604 * 2^(min m n) / ((min m n : ℕ) + (1 : ℝ))^2 :=
  sharp_ratio_upper u v

theorem limits :
    Tendsto (fun n => (gap n) ^ (1 / (n : ℝ))) atTop (𝓝 2) ∧
    Tendsto (fun n => gap n / 2 ^ n) atTop (𝓝 0) :=
  sharp_limits

theorem maximum (n : ℕ) : gap n ∈ ratios n n :=
  attained n

end ExtentGap
