module

public import SavEight.PairSums

@[expose] public section

/-!
# Two walk counts with three summation indices
Both `eval_j` and `eval_k` give `tr (B G G)` for the entrywise product `G = B ∘ B²`.
Transpose and cyclicity give zero trace for `A S²` and `A K²`.
Since `A S = S A`, the mixed terms give `2 tr (A S K)`, which we evaluate as a sum over pairs.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The entrywise product of `B` and `B²`. -/
def mG (A : Matrix V V ℚ) : Matrix V V ℚ := fun a b => bOf A a b * (bOf A * bOf A) a b
/-- The symmetric part of `8 G`, without the multiple of `J`. -/
def mS (A : Matrix V V ℚ) : Matrix V V ℚ := (3 : ℚ) • 1 - mM A
/-- The skew part of `8 G`. -/
def mK (A : Matrix V V ℚ) : Matrix V V ℚ := fun a b => (ord V - 4) * A a b - A a b * mM A a b

theorem sq_shift {Z : Matrix V V ℚ} (h1 : Z * mJ = (3 : ℚ) • mJ) (h2 : mJ * Z = (3 : ℚ) • mJ) (g : ℚ) :
    (g • mJ + Z) * (g • mJ + Z) = (g ^ 2 * ord V + 6 * g) • mJ + Z * Z := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, JJ, h1, h2]
  module

theorem triple_shift {A Z : Matrix V V ℚ} (h2 : mJ * Z = (3 : ℚ) • mJ) (h3 : A * mJ = 0) (c : ℚ) :
    ((1 : ℚ) • mJ + A + (-1 : ℚ) • 1) * (c • mJ + Z * Z) =
      (c * ord V + 9 - c) • mJ - Z * Z + A * (Z * Z) := by
  have e : mJ * (Z * Z) = (9 : ℚ) • mJ := by
    rw [← Matrix.mul_assoc, h2, smul_mul_assoc, h2, smul_smul]; norm_num
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, JJ, h3, e, one_mul]
  module

namespace IsSign
variable {A : Matrix V V ℚ} (h : IsSign A)
include h

theorem S_entry (a b : V) : mS A a b = 3 * (if a = b then 1 else 0) - mM A a b := by
  simp [mS, Matrix.one_apply]

theorem eight_G : (8 : ℚ) • mG A = (ord V - 4) • mJ + (mS A + mK A) := by
  ext a b
  simp only [mG, mK, Matrix.smul_apply, Matrix.add_apply, h.S_entry, h.B_entry, h.P_entry, mJ, smul_eq_mul]
  by_cases e : a = b
  · subst e; simp only [ite_true, h.diag, h.M_diag]; ring
  · simp only [ite_eq_right e]; linear_combination (-2) * h.sq a b e

theorem S_symm (a b : V) : mS A b a = mS A a b := by
  simp only [h.S_entry, h.M_symm a b, eq_comm]
theorem K_skew (a b : V) : mK A b a = -mK A a b := by
  simp only [mK, h.M_symm a b, h.skew a b]; ring

theorem K_row (a : V) : ∑ b, mK A a b = 0 := by
  simp only [mK, sum_sub_distrib, ← mul_sum, h.row, mul_zero, zero_sub, neg_eq_zero]
  have := h.N_diag a
  rw [mN, Matrix.mul_apply] at this
  rw [← this]; exact sum_congr rfl fun b _ => by rw [h.M_symm a b]
theorem S_row (a : V) : ∑ b, mS A a b = 3 := by
  simp [h.S_entry, sum_sub_distrib, h.M_row]
theorem ZJ : (mS A + mK A) * mJ = (3 : ℚ) • mJ := by
  ext a b
  simp only [Matrix.mul_apply, mJ, Matrix.add_apply, mul_one, sum_add_distrib, h.S_row, h.K_row,
    Matrix.smul_apply, smul_eq_mul, add_zero]
theorem JZ : mJ * (mS A + mK A) = (3 : ℚ) • mJ := by
  ext a b
  have e1 : ∑ c, mS A c b = 3 := by
    rw [← h.S_row b]; exact sum_congr rfl fun c _ => h.S_symm b c
  have e2 : ∑ c, mK A c b = 0 := by
    rw [← neg_eq_zero, ← sum_neg_distrib, ← h.K_row b]
    exact sum_congr rfl fun c _ => by rw [h.K_skew b c]; ring
  simp only [Matrix.mul_apply, mJ, Matrix.add_apply, one_mul, sum_add_distrib, e1, e2,
    Matrix.smul_apply, smul_eq_mul, mul_one, add_zero]

theorem GG : ((8 : ℚ) • mG A) * ((8 : ℚ) • mG A) =
    ((ord V - 4) ^ 2 * ord V + 6 * (ord V - 4)) • mJ + (mS A + mK A) * (mS A + mK A) := by
  rw [h.eight_G, sq_shift h.ZJ h.JZ]

theorem trace_ZZ : ((mS A + mK A) * (mS A + mK A)).trace =
    -ord V ^ 4 + 8 * ord V ^ 3 - 22 * ord V ^ 2 + 24 * ord V := by
  rw [trace_mul_sum]
  have key := h.pair_sum (fun a b => (mS A + mK A) a b * (mS A + mK A) b a)
    (-2 * (ord V - 4) ^ 2) (4 * (ord V - 4)) 0 0 0 0 0 0 0 0 0 0 (-12 * (ord V - 4)) 0 0 (by
      intro a b
      simp only [Matrix.add_apply, h.S_entry, mK]
      by_cases e : a = b
      · subst e; simp only [ite_true, h.diag, h.M_diag]; ring
      · simp only [ite_eq_right e, ite_eq_right (Ne.symm e), h.M_symm a b, h.skew a b]
        linear_combination (-2 * (mM A a b - ord V + 4) ^ 2) * h.sq a b e)
  linear_combination key / 2

theorem trace_ASK : (A * mS A * mK A).trace =
    S4 A * ord V - 4 * S4 A - Th A - 3 * ord V ^ 3 + 12 * ord V ^ 2 - 9 * ord V := by
  rw [trace_mul_sum]
  have e0 : A * mS A = (3 : ℚ) • A - mN A := by
    simp [mS, mul_sub, h.AM]
  have key := h.pair_sum (fun a b => (A * mS A) a b * mK A b a)
    (-6 * (ord V - 4)) 6 0 0 0 0 0 0 0 (2 * (ord V - 4)) (-2) 0 (-18) 0 0 (by
      intro a b
      simp only [e0, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mK]
      by_cases e : a = b
      · subst e; simp only [ite_true, h.diag, h.M_diag, h.N_diag]; ring
      · simp only [ite_eq_right e, h.M_symm a b, h.skew a b, h.N_skew a b]
        linear_combination (6 * (mM A a b - ord V + 4)) * h.sq a b e)
  linear_combination key / 2

theorem trace_AZZ : (A * ((mS A + mK A) * (mS A + mK A))).trace = 2 * (A * mS A * mK A).trace := by
  have hS : (mS A)ᵀ = mS A := by ext a b; exact h.S_symm a b
  have hK : (mK A)ᵀ = -mK A := by ext a b; exact h.K_skew a b
  have t1 : (A * mS A * mS A).trace = 0 := by
    have := Matrix.trace_transpose (A * mS A * mS A)
    simp only [transpose_mul, hS, h.tr, mul_neg, trace_neg] at this
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc] at this
    linarith
  have t2 : (A * mK A * mK A).trace = 0 := by
    have := Matrix.trace_transpose (A * mK A * mK A)
    simp only [transpose_mul, hK, h.tr, mul_neg, neg_mul, neg_neg, trace_neg] at this
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc] at this
    linarith
  have com : mS A * A = A * mS A := by simp [mS, sub_mul, mul_sub, h.AM, h.MA]
  have t3 : (A * mK A * mS A).trace = (A * mS A * mK A).trace := by
    rw [Matrix.trace_mul_cycle, com]
  simp only [mul_add, add_mul, ← Matrix.mul_assoc, trace_add, t1, t2, t3]
  ring

theorem trace_BGG : (bOf A * mG A * mG A).trace = S4 A * ord V / 64 - S4 A / 16 - Th A / 64
    + ord V ^ 5 / 128 - ord V ^ 4 / 16 + ord V ^ 3 / 8 - 9 * ord V / 128 := by
  have e : (128 : ℚ) • (bOf A * mG A * mG A) =
      ((2 : ℚ) • bOf A) * (((8 : ℚ) • mG A) * ((8 : ℚ) • mG A)) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]; norm_num
  have tJ : (mJ : Matrix V V ℚ).trace = ord V := by simp [Matrix.trace, mJ, ord]
  have e2 : (128 : ℚ) • (bOf A * mG A * mG A) =
      (((ord V - 4) ^ 2 * ord V + 6 * (ord V - 4)) * (ord V - 1) + 9) • mJ
        - (mS A + mK A) * (mS A + mK A) + A * ((mS A + mK A) * (mS A + mK A)) := by
    rw [e, h.GG, h.two_B, triple_shift h.JZ h.AJ]; module
  have := congrArg Matrix.trace e2
  simp only [trace_add, trace_sub, trace_smul, tJ, h.trace_ZZ, h.trace_AZZ, h.trace_ASK, smul_eq_mul] at this
  linear_combination this / 128

theorem eval_j : ∑ a, ∑ b, ∑ c, (bOf A * bOf A) b c * ((bOf A * bOf A) c a *
    (bOf A a b * bOf A b c * bOf A c a)) = S4 A * ord V / 64 - S4 A / 16 - Th A / 64
    + ord V ^ 5 / 128 - ord V ^ 4 / 16 + ord V ^ 3 / 8 - 9 * ord V / 128 := by
  rw [← h.trace_BGG, Matrix.mul_assoc, trace_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, mul_sum]
  exact sum_congr rfl fun c _ => by simp only [mG]; ring

theorem eval_k : ∑ a, ∑ b, ∑ c, (bOf A * bOf A) a b * ((bOf A * bOf A) c a *
    (bOf A a b * bOf A b c * bOf A c a)) = S4 A * ord V / 64 - S4 A / 16 - Th A / 64
    + ord V ^ 5 / 128 - ord V ^ 4 / 16 + ord V ^ 3 / 8 - 9 * ord V / 128 := by
  rw [← h.trace_BGG, Matrix.trace_mul_comm, ← Matrix.mul_assoc, trace_mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply (M := mG A) (N := bOf A), sum_mul]
  exact sum_congr rfl fun b _ => by simp only [mG]; ring

end IsSign
end SavchenkoEight
