module

public import Shen.Structure.Balance.Restore
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace BrualdiShen
open Staircase

def radius (m : ℕ) : ℝ := (m : ℝ) ^ (-(1 / 400000) : ℝ)

theorem radius_pos {m : ℕ} (hm : 0 < m) : 0 < radius m :=
  Real.rpow_pos_of_pos (by exact_mod_cast hm) _

theorem radius_le {m : ℕ} (hm : 0 < m) : radius m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ m from hm)) (by norm_num)

theorem radius_anti {m n : ℕ} (hm : 0 < m) (h : m ≤ n) : radius n ≤ radius m :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hm) (by exact_mod_cast h) (by norm_num)

theorem radius_pow (m : ℕ) : radius m ^ 400000 = (m : ℝ)⁻¹ := by
  unfold radius
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m),
    show -(1 / 400000 : ℝ) * ((400000:ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]

theorem edit_power {m n d : ℕ} (hm : 0 < m)
    (h : (d : ℝ) ≤ 390 * radius m * m * n) :
    m * d^400000 ≤ (390*m*n)^400000 := by
  have h' : (d : ℝ) ≤ radius m * (390 * (m : ℝ) * n) := h.trans_eq (by ring)
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg d) h' 400000
  rw [mul_pow,radius_pow] at hp
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh := (le_inv_mul_iff₀ hpos).mp hp
  exact_mod_cast hh

theorem radius_fourth (m : ℕ) : radius m ^ 4 = (m : ℝ) ^ (-(1 / 100000) : ℝ) := by
  unfold radius
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg m),
    show -(1 / 400000 : ℝ) * ((4:ℕ) : ℝ) = -(1 / 100000) by norm_num]

end BrualdiShen
