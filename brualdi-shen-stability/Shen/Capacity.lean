module

import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Parity

@[expose] public section
namespace BrualdiShen.Long

/-- k is half the height. The reserve per switch direction is m³/2 + 2m. -/
def reserve (k : ℕ) := 4*k^3 + 4*k

/-- At height six take every permutation, including both extensions
of each individual passage. -/
def factors (k : ℕ) := if k = 3 then 6 else k

def internalDim (k : ℕ) := k * (k-1)

theorem internal_budget {k : ℕ} (hk : 2 ≤ k) :
    4 * internalDim k = (2*k) * (2*k-2) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold internalDim
  rw [show 2+a-1 = 1+a by omega, show 2*(2+a)-2 = 2+2*a by omega]
  ring

theorem reserve_budget {k : ℕ} (hk : 2 ≤ k) :
    2 * (2*k)^2 + (2*k-2) * (2 * internalDim k) = reserve k := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold internalDim reserve
  rw [show 2+a-1 = 1+a by omega, show 2*(2+a)-2 = 2+2*a by omega]
  ring

theorem capacity {k n : ℕ} (hk : 2 ≤ k) (hl : (2*k)^6 ≤ 2*n) :
    2 * (2*k-2) * (2*k-3) * factors k * reserve k ≤ n := by
  by_cases h : k = 3
  · subst k
    change 46656 ≤ 2*n at hl
    change 17280 ≤ n
    omega
  rw [factors, ite_eq_right h]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold reserve
  rw [show 2*(2+a)-2 = 2+2*a by omega, show 2*(2+a)-3 = 1+2*a by omega]
  ring_nf at hl ⊢
  omega

end BrualdiShen.Long
