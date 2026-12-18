module
public import Krivine

public section
namespace Krivine

theorem minimum (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    let x := 1 - a
    let y := 1 - b
    (∃! c, Inverts x y c) ∧
    ∀ c, Inverts x y c →
      PowerSeries.coeff 1 c = 1 ∧ PowerSeries.coeff 3 c = -(x*y)/6 ∧
      (x*y = 0 → c = PowerSeries.X) ∧
      (x*y = 1 → ∀ i : ℕ, PowerSeries.coeff (2*i) c = 0 ∧
        PowerSeries.coeff (2*i+1) c = (-1 : ℝ)^i / (Nat.factorial (2*i+1) : ℝ)) ∧
      (∃! r, Level c r) ∧
      ∀ r, Level c r → Real.arsinh 1 ≤ r ∧ (r = Real.arsinh 1 ↔ a = 0 ∧ b = 0) := by
  exact reduction interior_proof a b ha hb

end Krivine
