module

public import Inducibility.Model
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section
namespace Inducibility
open Finset
open scoped Classical

def quadratic (a m : ℕ) : Coeff :=
  Z a + (m : ℝ) • timesW (Z a) + (m.choose 2 : ℝ) • timesW (timesW (Z a))

theorem truncation (a m : ℕ) :
    size (Z (a+m) - quadratic a m) ≤
      if a ≤ 1 then 16 * (m.choose 3 : ℝ) else 0 := by
  by_cases ha : a ≤ 1
  · rw [ite_eq_left ha]
    by_cases hm : m ≤ 2
    · have h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      have h' : a = 0 ∨ a = 1 := by omega
      rcases h' with rfl | rfl <;> rcases h with rfl | rfl | rfl <;>
        norm_num [quadratic, Z, timesW, size, Nat.choose]
    have H : m ≤ m.choose 2 := by
      have h := Nat.choose_succ_right_eq m 1
      norm_num [Nat.choose_one_right] at h
      have := Nat.mul_le_mul_left m (show 2 ≤ m - 1 by omega)
      omega
    have J : m.choose 2 ≤ m.choose 3 * 3 := by
      rw [Nat.choose_succ_right_eq m 2]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have u : (m : ℝ) ≤ m.choose 2 := by exact_mod_cast H
    have j : (m.choose 2 : ℝ) ≤ (m.choose 3 : ℝ) * 3 := by exact_mod_cast J
    have l : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    have hz : Z (a+m) = (0,0) := by
      obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a+m by omega)
      rw [hb, Nat.add_comm, Z]
    rw [hz]
    have h' : a = 0 ∨ a = 1 := by omega
    rcases h' with rfl | rfl <;>
      simp [size, quadratic, Z, timesW, smul_eq_mul] <;>
      simp only [abs_eq_max_neg, max_def] <;> split_ifs <;> linarith
  · rw [ite_eq_right ha]
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a by omega)
    rw [Nat.add_comm 2 b, show b + 2 + m = b + m + 2 by omega]
    simp [size, quadratic, Z, timesW]

end Inducibility
