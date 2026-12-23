module

public import SavEight.Sign
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# Powers of the adjacency matrix in terms of the sign matrix

For a regular tournament `B = (J - I + A) / 2`. The powers up to the fifth are combinations of
`J, I, A, M, N, L` and `A * L`.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The adjacency matrix belonging to the sign matrix `A`. -/
def bOf (A : Matrix V V ℚ) : Matrix V V ℚ := (1 / 2 : ℚ) • (mJ - 1 + A)

theorem JJ : (mJ : Matrix V V ℚ) * mJ = ord V • mJ := by
  ext i j; simp [Matrix.mul_apply, mJ, ord]

namespace IsSign
variable {A : Matrix V V ℚ} (h : IsSign A)
include h

theorem mul_powers {c d : ℚ} {S T : Matrix V V ℚ} (hS : S * mJ = 0) (hT : mJ * T = 0) (s t : ℚ) :
    (c • mJ + S + s • 1) * (d • mJ + T + t • 1) =
      (c * d * ord V + c * t + s * d) • mJ + (S * T + t • S + s • T) + (s * t) • 1 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, JJ, hS, hT, mul_one, one_mul]
  module

theorem AA : A * A = -mM A := by simp [mM]
theorem MA : mM A * A = mN A := by simp [mN, mM, Matrix.mul_assoc]
theorem AM : A * mM A = mN A := rfl
theorem MM : mM A * mM A = mL A := rfl
theorem MN : mM A * mN A = A * mL A := by simp [mN, mL, mM, Matrix.mul_assoc]
theorem NM : mN A * mM A = A * mL A := by simp [mN, mL, mM, Matrix.mul_assoc]
theorem AN : A * mN A = -mL A := by simp [mN, mL, mM, Matrix.mul_assoc]
theorem NA : mN A * A = -mL A := by simp [mN, mL, mM, Matrix.mul_assoc]
theorem LA : mL A * A = A * mL A := by simp [mL, mM, Matrix.mul_assoc]
theorem NJ : mN A * mJ = 0 := by rw [mN, Matrix.mul_assoc, h.MJ, Matrix.mul_zero]
theorem LJ : mL A * mJ = 0 := by rw [mL, Matrix.mul_assoc, h.MJ, Matrix.mul_zero]

theorem two_B : (2 : ℚ) • bOf A = (1 : ℚ) • mJ + A + (-1 : ℚ) • 1 := by
  simp only [bOf]; module

theorem four_P : (4 : ℚ) • (bOf A * bOf A) =
    (ord V - 2) • mJ + (-mM A - (2 : ℚ) • A) + (1 : ℚ) • 1 := by
  have e : (4 : ℚ) • (bOf A * bOf A) = ((2 : ℚ) • bOf A) * ((2 : ℚ) • bOf A) := by
    rw [smul_mul_smul_comm]; norm_num
  rw [e, h.two_B, h.mul_powers h.AJ h.JA, h.AA]; module

theorem eight_Q : (8 : ℚ) • (bOf A * bOf A * bOf A) =
    (ord V ^ 2 - 3 * ord V + 3) • mJ + (-mN A + (3 : ℚ) • mM A + (3 : ℚ) • A) + (-1 : ℚ) • 1 := by
  have e : (8 : ℚ) • (bOf A * bOf A * bOf A) =
      ((4 : ℚ) • (bOf A * bOf A)) * ((2 : ℚ) • bOf A) := by
    rw [smul_mul_smul_comm]; norm_num
  rw [e, h.two_B, h.four_P, h.mul_powers (by simp [sub_mul, h.AJ, h.MJ]) h.JA]
  simp only [sub_mul, neg_mul, smul_mul_assoc, h.AA, h.MA]; module

theorem sixteen_R : (16 : ℚ) • (bOf A * bOf A * (bOf A * bOf A)) =
    ((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2)) • mJ +
      (mL A + (4 : ℚ) • mN A - (6 : ℚ) • mM A - (4 : ℚ) • A) + (1 : ℚ) • 1 := by
  have e : (16 : ℚ) • (bOf A * bOf A * (bOf A * bOf A)) =
      ((4 : ℚ) • (bOf A * bOf A)) * ((4 : ℚ) • (bOf A * bOf A)) := by
    rw [smul_mul_smul_comm]; norm_num
  rw [e, h.four_P, h.mul_powers (by simp [sub_mul, h.AJ, h.MJ]) (by simp [mul_sub, h.JA, h.JM])]
  simp only [sub_mul, mul_sub, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, h.AA, h.MA, h.AM, h.MM]
  module

theorem thirtytwo_U : (32 : ℚ) • (bOf A * bOf A * (bOf A * bOf A) * bOf A) =
    ((ord V - 1) * (ord V - 2) * (ord V ^ 2 - 2 * ord V + 2) + 1) • mJ +
      (A * mL A - (5 : ℚ) • mL A - (10 : ℚ) • mN A + (10 : ℚ) • mM A + (5 : ℚ) • A) + (-1 : ℚ) • 1 := by
  have e : (32 : ℚ) • (bOf A * bOf A * (bOf A * bOf A) * bOf A) =
      ((16 : ℚ) • (bOf A * bOf A * (bOf A * bOf A))) * ((2 : ℚ) • bOf A) := by
    rw [smul_mul_smul_comm]; norm_num
  rw [e, h.two_B, h.sixteen_R, h.mul_powers (by simp [sub_mul, add_mul, h.AJ, h.MJ, h.NJ, h.LJ]) h.JA]
  simp only [sub_mul, add_mul, smul_mul_assoc, h.AA, h.MA, h.NA, h.LA]; module

/-! ### Entries -/

theorem B_entry (a b : V) : bOf A a b = (1 - (if a = b then 1 else 0) + A a b) / 2 := by
  simp [bOf, mJ, Matrix.one_apply]; ring

theorem P_entry (a b : V) : (bOf A * bOf A) a b =
    (ord V - 2 - mM A a b - 2 * A a b + (if a = b then 1 else 0)) / 4 := by
  have := congrFun (congrFun h.four_P a) b
  simp [mJ, Matrix.one_apply] at this
  linear_combination this / 4

theorem Q_entry (a b : V) : (bOf A * bOf A * bOf A) a b =
    (ord V ^ 2 - 3 * ord V + 3 - mN A a b + 3 * mM A a b + 3 * A a b - (if a = b then 1 else 0)) / 8 := by
  have := congrFun (congrFun h.eight_Q a) b
  simp [mJ, Matrix.one_apply] at this
  linear_combination this / 8

theorem R_entry (a b : V) : (bOf A * bOf A * (bOf A * bOf A)) a b =
    ((ord V - 2) * (ord V ^ 2 - 2 * ord V + 2) + mL A a b + 4 * mN A a b - 6 * mM A a b - 4 * A a b
      + (if a = b then 1 else 0)) / 16 := by
  have := congrFun (congrFun h.sixteen_R a) b
  simp [mJ, Matrix.one_apply] at this
  linear_combination this / 16

theorem U_diag (a : V) : (bOf A * bOf A * (bOf A * bOf A) * bOf A) a a =
    ((ord V - 1) * (ord V - 2) * (ord V ^ 2 - 2 * ord V + 2) + 1 - 5 * mL A a a
      + 10 * (ord V - 1) - 1) / 32 := by
  have := congrFun (congrFun h.thirtytwo_U a) a
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, mJ, Matrix.one_apply_eq,
    smul_eq_mul, h.O_diag, h.N_diag, h.M_diag, h.diag] at this
  linear_combination this / 32

end IsSign
end SavchenkoEight
