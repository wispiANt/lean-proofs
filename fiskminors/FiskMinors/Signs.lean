module
public import FiskMinors.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public section
open Polynomial
namespace Fisk

theorem printed_eq (f g : P) : printed f g = -D f g := by
  unfold printed D series
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← map_neg, neg_sub]

theorem slice_eq (F : B) : slice F = -D (F.coeff 0) (F.coeff 1) := by
  rw [← printed_eq]
  simp only [slice, printed, mul_comm]

theorem degreeF : witnessF.natDegree = 1 := by
  rw [witnessF, add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp

theorem goodF : Good witnessF := by
  constructor
  · rw [degreeF]
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl <;> norm_num [witnessF, coeff_one]
  · intro z hz
    simp [val, witnessF] at hz
    have hi := congrArg Complex.im hz
    have hr := congrArg Complex.re hz
    norm_num at hi hr
    constructor <;> linarith

theorem degreeG : witnessG.natDegree = 1 := by
  rw [witnessG, add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp

theorem goodG : Good witnessG := by
  constructor
  · rw [degreeG]
    intro k hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl <;> norm_num [witnessG, coeff_one]
  · intro z hz
    simp [val, witnessG] at hz
    have hi := congrArg Complex.im hz
    have hr := congrArg Complex.re hz
    norm_num at hi hr
    constructor <;> linarith

theorem stablePencil : Pencil witnessF witnessG := by
  intro x y hx hy he
  simp [val, witnessF, witnessG] at he
  have h : (2+y)*(1+x) = 1 := by
    calc
      _ = (1 + 2*x + y*(1+x)) + 1 := by ring
      _ = 1 := by rw [he, zero_add]
  have hi := congrArg Complex.im (eq_inv_of_mul_eq_one_left h)
  rw [Complex.inv_im] at hi
  norm_num at hi
  have := div_nonneg hx.le (Complex.normSq_nonneg (1+x))
  rw [neg_div] at hi
  linarith

theorem determinant : printed witnessF witnessG = -1 := by
  unfold printed series
  rw [degreeF]
  norm_num [Finset.sum_range_succ, witnessF, witnessG, coeff_X, coeff_one, monomial_zero_left]
  rw [map_ofNat]
  ring

theorem bad : ¬ Good (-1) := by
  intro h
  have := h.1 0 (Nat.zero_le _)
  norm_num at this

theorem fullB : Full witnessB := by
  have hn : witnessG ≠ 0 := by
    intro h
    have := degreeG
    simp [h] at this
  have hb : witnessB.natDegree = 1 := by
    rw [witnessB, add_comm, natDegree_add_eq_left_of_natDegree_lt] <;> simp [hn]
  unfold Full
  rw [hb]
  intro j hj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
  · simpa [witnessB] using goodF.1
  · simp [witnessB, degreeF, degreeG]
    simpa [degreeG] using goodG.1

theorem stableB : Stable witnessB := by
  intro x y hx hy
  have h := stablePencil x y hx hy
  rw [mul_comm y] at h
  simpa [witnessB, val] using h

theorem sliceB : slice witnessB = -1 := by
  rw [slice_eq, ← printed_eq]
  simpa [witnessB] using determinant
end Fisk
