module

public import EK.Basic

@[expose] public section


open Finset
noncomputable section
namespace EK.Size

def w (k j : ℕ) : ℝ := (4*k+1).choose j

variable {k j : ℕ}

theorem pos (hj : j ≤ 4*k+1) : 0 < w k j := by
  unfold w
  exact_mod_cast Nat.choose_pos hj

theorem step (hj : j ≤ 4*k+1) :
    w k (j+1) * (j+1 : ℝ) = w k j * (4*k+1-j : ℝ) := by
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq (4*k+1) j)
  push_cast [Nat.cast_sub hj] at e
  exact e

/-- Sum the tail by induction using the ratio (k-1)/(3k+3). -/
theorem tail (hk : 3 ≤ k) :
    (∑ i ∈ range (k-1), w k i) ≤ ((k:ℝ)-1)/(2*k+4) * w k (k-1) := by
  have hi (j : ℕ) (hj : j ≤ k-1) :
      (2*k+4 : ℝ) * (∑ i ∈ range j, w k i) ≤ ((k:ℝ)-1) * w k j := by
    induction j with
    | zero =>
      have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      simp only [range_zero, sum_empty, mul_zero]
      exact mul_nonneg (sub_nonneg.mpr h) (pos (by omega)).le
    | succ j ih =>
      rw [sum_range_succ]
      have h : (j:ℝ)+2 ≤ k := by exact_mod_cast (show j+2 ≤ k by omega)
      have hj₀ : 0 < w k j := pos (by omega)
      have hj₁ : 0 < w k (j+1) := pos (by omega)
      nlinarith only [ih (by omega), step (k:=k) (j:=j) (by omega),
        mul_nonneg (sub_nonneg.mpr h) hj₀.le, mul_nonneg (sub_nonneg.mpr h) hj₁.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact hi _ le_rfl

theorem prev (hk : 3 ≤ k) :
    w k (k-1) = (k:ℝ)/(3*k+2) * w k k := by
  have e := step (k:=k) (j:=k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega), Nat.cast_sub (by omega), Nat.cast_one] at e
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination -e

theorem next (k : ℕ) :
    w k (k+1) = (3*k+1 : ℝ)/(k+1) * w k k := by
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination step (k:=k) (j:=k) (by omega)

theorem next₂ (k : ℕ) :
    w k (k+2) = (3*k*(3*k+1) : ℝ)/((k+1)*(k+2)) * w k k := by
  have e := step (k:=k) (j:=k+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at e
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linear_combination (k+1 : ℝ) * e + (3*k : ℝ) * step (k:=k) (j:=k) (by omega)

theorem middle (hk : 3 ≤ k) :
    (((4*k+1).choose k - (4*k+1-2).choose k : ℕ) : ℝ) =
      (7*k+1 : ℝ)/(4*(4*k+1)) * w k k := by
  have e : (4*k+1-2)+1 = 4*k := by omega
  have h₁ := Nat.choose_mul_succ_eq (4*k+1-2) k
  rw [e] at h₁
  have h₂ := Nat.choose_mul_succ_eq (4*k) k
  have a := congrArg (Nat.cast : ℕ → ℝ) h₁
  have b := congrArg (Nat.cast : ℕ → ℝ) h₂
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ 4*k)] at a
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ 4*k+1)] at b
  push_cast at a b
  rw [Nat.cast_sub (Nat.choose_le_choose k (by omega)), div_mul_eq_mul_div,
    eq_div_iff (by positivity)]
  unfold w
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply mul_left_cancel₀ hp.ne'
  rw [show 4*k+1-2 = 4*k-1 by omega]
  linear_combination -(4*k+1 : ℝ) * a - (3*k : ℝ) * b

theorem lower (hk : 3 ≤ k) :
    ((4*k+1-2).choose (k-3) : ℝ) =
      ((k:ℝ)-1)*(k-2)/(4*k*(4*k+1)) * w k (k-1) := by
  have h₁ := Nat.add_one_mul_choose_eq (4*k+1-2) (k-3)
  rw [show 4*k+1-2+1 = 4*k by omega, show k-3+1 = k-2 by omega] at h₁
  have h₂ := Nat.add_one_mul_choose_eq (4*k) (k-2)
  rw [show k-2+1 = k-1 by omega] at h₂
  have a := congrArg (Nat.cast : ℕ → ℝ) h₁
  have b := congrArg (Nat.cast : ℕ → ℝ) h₂
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)] at a
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] at b
  push_cast at a b
  have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  unfold w
  rw [show 4*k+1-2 = 4*k-1 by omega]
  linear_combination (4*k+1 : ℝ) * a + ((k:ℝ)-2) * b

end EK.Size
