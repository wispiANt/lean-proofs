module

public import Mathlib.Analysis.Real.Sqrt
public import Joined.BridgePathEnergy

@[expose] public section

/-! The centered square-root count recursion and its terminal estimate. -/

namespace Diffuse

theorem bridge_balanced_child_lengths {r l : ℕ} (hl : 2 ≤ l) (hr : 2*r ≤ l) :
    r ≤ l/2 ∧ r ≤ l-l/2 ∧
      l ≤ 3*(l/2) ∧ 3*(l/2) ≤ 2*l ∧ l ≤ 3*(l-l/2) ∧ 3*(l-l/2) ≤ 2*l := by
  omega

/-- Subtracting the global-rate square root gives a contractive
recursion plus the centered conditional innovation. -/
theorem bridge_count_innovation_identity (l m h k a : ℝ)
    (hl : 0 < l) (hm : 0 ≤ m) (_hh : 0 ≤ h) (_ha : 0 ≤ a) :
    Real.sqrt k - Real.sqrt (a*m) =
      Real.sqrt (m/l) * (Real.sqrt h - Real.sqrt (a*l)) +
        (Real.sqrt k - Real.sqrt (h*m/l)) := by
  have hm₀ : 0 ≤ m/l := div_nonneg hm hl.le
  have hH : Real.sqrt (m/l) * Real.sqrt h = Real.sqrt (h*m/l) := by
    rw [← Real.sqrt_mul hm₀]
    congr 1
    ring
  have haL : Real.sqrt (m/l) * Real.sqrt (a*l) = Real.sqrt (a*m) := by
    rw [← Real.sqrt_mul hm₀]
    congr 1
    field_simp
  rw [mul_sub, hH, haL]
  ring

/-- The mass in a terminal block is bounded by twice its propagated
energy plus eight, at the original sampling-rate range. -/
theorem bridge_terminal_count_bound (r l a h : ℝ)
    (hr : 0 < r) (hl : 0 ≤ l) (hlt : l ≤ 2*r)
    (ha : 0 ≤ a) (ha' : a ≤ 2/r) (hh : 0 ≤ h) :
    h ≤ 2*(Real.sqrt h - Real.sqrt (a*l))^2+8 := by
  have haL : a*l ≤ 4 := by
    have h := mul_le_mul ha' hlt hl (by positivity : 0 ≤ (2/r : ℝ))
    refine h.trans_eq ?_
    field_simp
    ring
  have hs := Real.sq_sqrt hh
  have hm := Real.sq_sqrt (mul_nonneg ha hl)
  nlinarith [sq_nonneg (Real.sqrt h - 2*Real.sqrt (a*l))]

end Diffuse
