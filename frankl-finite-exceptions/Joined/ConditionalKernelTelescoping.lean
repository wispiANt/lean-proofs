module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset

namespace WindowRanks

/-- Evaluate the remaining transitions after rank i. The transitions
may have different laws at each rank. -/
def backwardTest {E : Type*} (T : ℕ → E → E) (f : E) (top : ℕ) :
    (i : ℕ) → E
  | i => if _ : i < top then T i (backwardTest T f top (i+1)) else f
termination_by i => top-i

private theorem backwardTest_step {E : Type*} (T : ℕ → E → E) (f : E)
    (top i : ℕ) (hi : i < top) :
    backwardTest T f top i = T i (backwardTest T f top (i+1)) := by
  rw [backwardTest, dif_pos hi]

private theorem backwardTest_terminal {E : Type*} (T : ℕ → E → E) (f : E) (top : ℕ) :
    backwardTest T f top top = f := by rw [backwardTest,dif_neg (lt_irrefl _)]

/-- The discrepancy between composing the actual transitions and
using the final ideal kernel is the sum of the one-step discrepancies
applied to the remaining actual transitions. -/
theorem conditional_kernel_telescoping {E F : Type*} [AddCommGroup F]
    (T : ℕ → E → E) (P : ℕ → E → F) (f : E) (top : ℕ) :
    P 0 (backwardTest T f top 0)-P top f =
    ∑ i ∈ range top,
      (P i (T i (backwardTest T f top (i+1)))-P (i+1) (backwardTest T f top (i+1))) := by
  let g (i : ℕ) := P i (backwardTest T f top i)
  have h (i : ℕ) (hi : i ∈ range top) :
      P i (T i (backwardTest T f top (i+1)))-P (i+1) (backwardTest T f top (i+1)) =
      g i-g (i+1) := by
    dsimp only [g]
    rw [backwardTest_step T f top i (mem_range.mp hi)]
  have hSum (n : ℕ) : (∑ i ∈ range n, (g i-g (i+1))) = g 0-g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih,sub_add_sub_cancel]
  rw [sum_congr rfl h,hSum]
  dsimp only [g]
  rw [backwardTest_terminal]

/-- A uniform norm bound for one-step defects accumulates only
linearly along the actual transitions. The test at each step is
contracted in the prescribed rankwise norm. -/
theorem conditional_kernel_telescoping_norm {E F : Type*} [SeminormedAddCommGroup F]
    (T : ℕ → E → E) (P : ℕ → E → F) (f : E) (top : ℕ)
    (N : ℕ → E → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hStep : ∀ i < top, ∀ x, N i (T i x) ≤ N (i+1) x)
    (hDefect : ∀ i < top, ∀ x, ‖P i (T i x)-P (i+1) x‖ ≤ C*N (i+1) x) :
    ‖P 0 (backwardTest T f top 0)-P top f‖ ≤ (top : ℝ)*C*N top f := by
  have hN (i : ℕ) (hi : i ≤ top) : N i (backwardTest T f top i) ≤ N top f := by
    induction hi using Nat.decreasingInduction with
    | self => rw [backwardTest_terminal]
    | of_succ i hlt ih =>
      rw [backwardTest_step T f top i hlt]
      exact (hStep i hlt _).trans ih
  rw [conditional_kernel_telescoping]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum (fun i hi => (hDefect i (mem_range.mp hi) _).trans
    (mul_le_mul_of_nonneg_left (hN (i+1) (by have := mem_range.mp hi; omega)) hC))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

/-- A seminorm on the fixed observed slice can be supplied directly.
This permits differing input slices without coercing the tests into a
single Hilbert space. -/
theorem conditional_kernel_telescoping_seminorm {E F : Type*} [AddCommGroup F]
    (T : ℕ → E → E) (P : ℕ → E → F) (f : E) (top : ℕ)
    (N : ℕ → E → ℝ) (ν : F → ℝ)
    (hZero : ν 0 = 0) (hAdd : ∀ x y, ν (x+y) ≤ ν x+ν y)
    (C : ℝ) (hC : 0 ≤ C)
    (hStep : ∀ i < top, ∀ x, N i (T i x) ≤ N (i+1) x)
    (hDefect : ∀ i < top, ∀ x, ν (P i (T i x)-P (i+1) x) ≤ C*N (i+1) x) :
    ν (P 0 (backwardTest T f top 0)-P top f) ≤ (top : ℝ)*C*N top f := by
  classical
  have hN (i : ℕ) (hi : i ≤ top) : N i (backwardTest T f top i) ≤ N top f := by
    induction hi using Nat.decreasingInduction with
    | self => rw [backwardTest_terminal]
    | of_succ i hlt ih =>
      rw [backwardTest_step T f top i hlt]
      exact (hStep i hlt _).trans ih
  have hSum (S : Finset ℕ) (g : ℕ → F) : ν (∑ i ∈ S, g i) ≤ ∑ i ∈ S, ν (g i) := by
    induction S using Finset.induction_on with
    | empty => simp [hZero]
    | insert i S hi ih =>
      simp only [sum_insert hi]
      exact (hAdd _ _).trans (add_le_add (le_refl _) ih)
  rw [conditional_kernel_telescoping]
  refine (hSum _ _).trans ?_
  refine (sum_le_sum (fun i hi => (hDefect i (mem_range.mp hi) _).trans
    (mul_le_mul_of_nonneg_left (hN (i+1) (by have := mem_range.mp hi; omega)) hC))).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end WindowRanks
