module

public import SavEight.Count7
public import SavEight.DoublyRegular
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The seven-cycle upper bound for regular tournaments of order at least 17

For `E = M - n I + J`, the gap involves a sum of squares, a mixed quadratic term `2 Ze`
and two cubic terms. We use entry bounds, completion of squares and a projection argument
for the norm of `A`. Equality holds exactly for doubly regular tournaments.
-/

namespace SavchenkoEight
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unusedSectionVars false

/-- The deviation of `M` from its value for a doubly regular tournament. -/
def dE (A : Matrix V V ℚ) : Matrix V V ℚ := mM A - ord V • 1 + mJ

def E2 (A : Matrix V V ℚ) : ℚ := ∑ i, ∑ j, dE A i j ^ 2
def E3 (A : Matrix V V ℚ) : ℚ := ∑ i, ∑ j, dE A i j ^ 3
def Tr3 (A : Matrix V V ℚ) : ℚ := (dE A * (dE A * dE A)).trace
def Ze (A : Matrix V V ℚ) : ℚ := ∑ i, ∑ j, A i j * dE A i j * (A * dE A) i j

namespace IsSign
variable {A : Matrix V V ℚ} (h : IsSign A)
include h

theorem dE_apply (i j : V) : dE A i j = mM A i j - ord V * (if i = j then 1 else 0) + 1 := by
  simp [dE, mJ, Matrix.one_apply]
theorem dE_diag (i : V) : dE A i i = 0 := by rw [h.dE_apply, h.M_diag]; simp
theorem dE_symm (i j : V) : dE A j i = dE A i j := by
  simp only [h.dE_apply, h.M_symm i j, eq_comm]
theorem dE_row (i : V) : ∑ j, dE A i j = 0 := by
  simp only [h.dE_apply, sum_add_distrib, sum_sub_distrib, h.M_row, ← mul_sum, sum_ite_eq, mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul, ord]; ring
theorem dEJ : dE A * mJ = 0 := by
  simp only [dE, add_mul, sub_mul, h.MJ, smul_mul_assoc, one_mul, JJ]; module
theorem JdE : mJ * dE A = 0 := by
  simp only [dE, mul_add, mul_sub, h.JM, mul_smul_comm, mul_one, JJ]; module
theorem M_dE : mM A = ord V • 1 - mJ + dE A := by simp only [dE]; module
theorem M_dE_apply (i j : V) : mM A i j = ord V * (if i = j then 1 else 0) - 1 + dE A i j := by
  rw [h.dE_apply]; ring
theorem trace_dE : (dE A).trace = 0 := by simp [Matrix.trace, h.dE_diag]
theorem trace_dE2 : (dE A * dE A).trace = E2 A := by
  rw [← sum_mul_symm _ _ h.dE_symm]; simp only [E2, pow_two]
theorem sum_dE : ∑ i, ∑ j, dE A i j = 0 := by simp [h.dE_row]

theorem S4_dE : S4 A = ord V ^ 2 * (ord V - 1) + E2 A := by
  have e : ∀ i j, mM A i j ^ 2 =
      1 + (if i = j then (ord V - 1) ^ 2 - 1 else 0) + dE A i j ^ 2 - 2 * dE A i j := by
    intro i j; rw [h.M_dE_apply]
    by_cases g : i = j
    · subst g; simp only [ite_true, h.dE_diag]; ring
    · simp only [ite_eq_right g]; ring
  simp only [S4, E2, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.sum_dE, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

theorem K3_dE : K3 A = ord V * (ord V - 1) ^ 3 - ord V * (ord V - 1) - 3 * E2 A + E3 A := by
  have e : ∀ i j, mM A i j ^ 3 =
      -1 + (if i = j then (ord V - 1) ^ 3 + 1 else 0) - 3 * dE A i j ^ 2 + dE A i j ^ 3
        + 3 * dE A i j := by
    intro i j; rw [h.M_dE_apply]
    by_cases g : i = j
    · subst g; simp only [ite_true, h.dE_diag]; ring
    · simp only [ite_eq_right g]; ring
  simp only [K3, E2, E3, e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h.sum_dE, sum_ite_eq,
    mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]
  simp only [ord]; ring

theorem S6_dE : S6 A = ord V ^ 3 * (ord V - 1) + 3 * ord V * E2 A + Tr3 A := by
  have e : mM A * mL A = ord V ^ 3 • 1 - ord V ^ 2 • mJ + (3 * ord V ^ 2) • dE A
      + (3 * ord V) • (dE A * dE A) + dE A * (dE A * dE A) := by
    rw [mL, h.M_dE]
    simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      JJ, h.dEJ, h.JdE, Matrix.mul_zero, ← Matrix.mul_assoc mJ, zero_mul]
    module
  rw [← h.trace_ML, e]
  simp only [trace_add, trace_sub, trace_smul, Tri.trace_J, Tri.trace_I, h.trace_dE, h.trace_dE2,
    smul_eq_mul, Tr3]
  ring

theorem Th_dE : Th A = -S4 A + Ze A := by
  have nN : mN A = ord V • A + A * dE A := by
    have e : A * mM A = A * (ord V • 1 - mJ + dE A) := by rw [← h.M_dE]
    rw [mN, e]; simp only [mul_add, mul_sub, mul_smul_comm, mul_one, h.AJ, sub_zero]
  have e : ∀ i j, A i j * mM A i j * mN A i j =
      -(A i j * mN A i j) + ord V * dE A i j + A i j * dE A i j * (A * dE A) i j := by
    intro i j
    rw [h.M_dE_apply, nN]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases g : i = j
    · subst g; simp only [h.diag, h.dE_diag]; ring
    · simp only [ite_eq_right g]; linear_combination ord V * dE A i j * h.sq i j g
  simp only [Th, Ze, e, sum_add_distrib, sum_neg_distrib, ← mul_sum, h.sum_AN, h.sum_dE]
  ring

/-! ### The norm bound -/

theorem quad_zero (v : V → ℚ) : ∑ i, v i * ∑ j, A i j * v j = 0 := by
  have e : ∑ i, v i * ∑ j, A i j * v j = -∑ i, v i * ∑ j, A i j * v j := by
    conv_lhs => simp only [mul_sum]; rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [h.skew i j]; ring
  linarith

theorem sum_sq_entries : ∑ i, ∑ j, A i j ^ 2 = ord V * (ord V - 1) := by
  have e : ∀ i, ∑ j, A i j ^ 2 = ord V - 1 := by
    intro i; rw [← h.M_diag i, h.M_eq]; exact sum_congr rfl fun j _ => by ring
  simp only [e, sum_const, card_univ, nsmul_eq_mul, ord]

/-- A skew matrix has paired eigenvalues, so `2 |A v|² ≤ ‖A‖² |v|²`. -/
theorem norm_bound (v : V → ℚ) :
    2 * ∑ i, (∑ j, A i j * v j) ^ 2 ≤ ord V * (ord V - 1) * ∑ j, v j ^ 2 := by
  set w : V → ℚ := fun i => ∑ j, A i j * v j with hw
  set s := ∑ j, v j ^ 2 with hs
  set t := ∑ j, w j ^ 2 with ht
  have s0 : 0 ≤ s := sum_nonneg fun _ _ => sq_nonneg _
  have t0 : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have orth : ∑ j, v j * w j = 0 := h.quad_zero v
  have nn : 0 ≤ ord V * (ord V - 1) := by
    rw [← h.sum_sq_entries]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le t0 with t1 | t1
  · rw [← t1]; nlinarith
  rcases eq_or_lt_of_le s0 with s1 | s1
  · exfalso
    have : ∀ j, v j = 0 := fun j => by
      have := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp s1.symm j (mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    have : t = 0 := by simp [ht, hw, this]
    linarith
  -- Bessel's inequality for each row
  set z : V → ℚ := fun i => ∑ j, A i j * w j with hz
  have bessel : ∀ i, w i ^ 2 / s + z i ^ 2 / t ≤ ∑ j, A i j ^ 2 := by
    intro i
    have e : ∑ j, (A i j - w i / s * v j - z i / t * w j) ^ 2 =
        ∑ j, A i j ^ 2 - w i ^ 2 / s - z i ^ 2 / t := by
      have e1 : ∀ j, (A i j - w i / s * v j - z i / t * w j) ^ 2 =
          A i j ^ 2 + (w i / s) ^ 2 * v j ^ 2 + (z i / t) ^ 2 * w j ^ 2
          - 2 * (w i / s) * (A i j * v j) - 2 * (z i / t) * (A i j * w j)
          + 2 * (w i / s) * (z i / t) * (v j * w j) := fun j => by ring
      simp only [e1, sum_add_distrib, sum_sub_distrib, ← mul_sum, orth]
      have a1 : ∑ j, A i j * v j = w i := rfl
      have a2 : ∑ j, A i j * w j = z i := rfl
      rw [a1, a2, ← hs, ← ht]
      field_simp
      ring
    have := sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (A i j - w i / s * v j - z i / t * w j)
    rw [e] at this; linarith
  have tot := sum_le_sum fun i (_ : i ∈ univ) => bessel i
  rw [h.sum_sq_entries, sum_add_distrib, ← sum_div, ← sum_div, ← ht] at tot
  -- Cauchy-Schwarz: `t² ≤ s |A w|²`
  have cs : t ^ 2 ≤ s * ∑ i, z i ^ 2 := by
    have e : ∑ i, v i * z i = -t := by
      simp only [hz, mul_sum]
      rw [sum_comm, ht, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : ∑ j, v j * (A j i * w i) = -(w i * ∑ j, A i j * v j) := by
        rw [mul_sum, ← sum_neg_distrib]
        exact sum_congr rfl fun j _ => by rw [h.skew i j]; ring
      rw [this]; show -(w i * w i) = _; ring
    have := sum_mul_sq_le_sq_mul_sq univ v z
    rw [e] at this; linarith [neg_sq t]
  have f : t / s ≤ (∑ i, z i ^ 2) / t := by
    rw [div_le_div_iff₀ s1 t1]; nlinarith
  have g : 2 * (t / s) ≤ ord V * (ord V - 1) := by linarith
  have : 2 * t = 2 * (t / s) * s := by field_simp
  rw [this]; exact mul_le_mul_of_nonneg_right g s0

/-- The squared entries of `A E`. -/
theorem F2_le : 2 * ∑ i, ∑ j, (A * dE A) i j ^ 2 ≤ ord V * (ord V - 1) * E2 A := by
  have e2 : E2 A = ∑ j, ∑ i, dE A i j ^ 2 := by unfold E2; exact sum_comm
  rw [sum_comm, e2, mul_sum, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simpa only [Matrix.mul_apply] using h.norm_bound fun i => dE A i j

theorem Tr3_eq : Tr3 A = ∑ i, ∑ j, (A * dE A) i j ^ 2 - ord V * E2 A := by
  have a : (A * dE A)ᵀ = -(dE A * A) := by
    have : (dE A)ᵀ = dE A := by ext i j; exact h.dE_symm i j
    rw [transpose_mul, this, h.tr, mul_neg]
  have b : ∑ i, ∑ j, (A * dE A) i j ^ 2 = -(dE A * A * (A * dE A)).trace := by
    rw [← trace_neg, ← neg_mul, ← a, trace_mul_sum, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [transpose_apply]; ring
  have c : dE A * (dE A * dE A) = -(dE A * A * (A * dE A)) - ord V • (dE A * dE A) := by
    have m : mM A * dE A = ord V • dE A + dE A * dE A := by
      have e : mM A * dE A = (ord V • 1 - mJ + dE A) * dE A := by rw [← h.M_dE]
      rw [e]; simp only [add_mul, sub_mul, smul_mul_assoc, one_mul, h.JdE, sub_zero]
    have m' : dE A * dE A = mM A * dE A - ord V • dE A := by rw [m]; module
    conv_lhs => rw [m']
    simp only [mM, mul_sub, mul_smul_comm, neg_mul, mul_neg, Matrix.mul_assoc]
  rw [Tr3, c, trace_sub, trace_neg, trace_smul, h.trace_dE2, b, smul_eq_mul]

theorem dE_lower (i j : V) (n3 : 3 ≤ ord V) : -(ord V - 3) ≤ dE A i j := by
  by_cases g : i = j
  · subst g; rw [h.dE_diag]; linarith
  · rw [h.dE_apply, ite_eq_right g, h.M_eq]
    have low : ∑ k, (-1 + (if i = k then 1 else 0) + (if j = k then 1 else 0) : ℚ) ≤
        ∑ k, A i k * A j k := by
      refine sum_le_sum fun k _ => ?_
      by_cases a : i = k
      · subst a; simp [h.diag, Ne.symm g]
      · by_cases b : j = k
        · subst b; simp [h.diag, a]
        · simp only [ite_eq_right a, ite_eq_right b]
          nlinarith [h.sq i k a, h.sq j k b, sq_nonneg (A i k + A j k)]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
      nsmul_eq_mul] at low
    simp only [ord] at *; linarith

theorem E3_ge (n3 : 3 ≤ ord V) : -(ord V - 3) * E2 A ≤ E3 A := by
  simp only [E2, E3, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith [mul_nonneg (sq_nonneg (dE A i j)) (by linarith [h.dE_lower i j n3] : 0 ≤ dE A i j + (ord V - 3))]

theorem A_sq_le (i j : V) : A i j ^ 2 ≤ 1 := by
  by_cases g : i = j
  · subst g; rw [h.diag]; norm_num
  · nlinarith [h.sq i j g]

theorem Ze_ge : -(12 * E2 A + (∑ i, ∑ j, (A * dE A) i j ^ 2) / 12) ≤ 2 * Ze A := by
  simp only [E2, Ze, mul_sum, sum_div, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (12 * dE A i j + A i j * (A * dE A) i j),
    mul_nonneg (sq_nonneg ((A * dE A) i j)) (sub_nonneg.mpr (h.A_sq_le i j))]

theorem E2_nonneg : 0 ≤ E2 A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

/-- The deficit is at least a positive multiple of the squared norm of `E`. -/
theorem deficit (n17 : 17 ≤ ord V) :
    9 * E2 A ≤ (ord V ^ 2 - 8 * ord V + 13) * E2 A + 2 * Ze A + E3 A - Tr3 A := by
  have a := h.F2_le
  have b := h.Tr3_eq
  have c := h.E3_ge (by linarith)
  have d := h.Ze_ge
  have e := h.E2_nonneg
  have q : 0 ≤ (ord V - 4) ^ 2 - 12 - 13 / 24 * (ord V * (ord V - 1)) - 9 := by nlinarith
  nlinarith [mul_nonneg q e]

theorem doublyRegular_of_E2 (e : E2 A = 0) (i j : V) (g : i ≠ j) : mM A i j = -1 := by
  have a := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg (dE A i j)).mp e i
    (mem_univ i)
  have b := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (dE A i j)).mp a j (mem_univ j)
  have c : dE A i j = 0 := by simpa using b
  rw [h.dE_apply, ite_eq_right g] at c; linarith

theorem E2_of_doublyRegular (dr : ∀ i j, i ≠ j → mM A i j = -1) : E2 A = 0 := by
  have := h.S4_dE
  rw [dr_S4 h dr] at this; linarith

end IsSign

open scoped Classical in
/-- The exact gap to the doubly regular value. -/
theorem seven_gap {V : Type*} [Fintype V] (T : Tournament V) (hT : T.Regular) :
    128 * ((ord V + 1) * ord V * (ord V - 1) * (ord V - 3) * (ord V - 5) *
      (ord V ^ 2 - 6 * ord V + 1) - 896 * (T.cycleCount 7 : ℚ)) =
    896 * ((ord V ^ 2 - 8 * ord V + 13) * E2 (sgn T) + 2 * Ze (sgn T) + E3 (sgn T) - Tr3 (sgn T)) := by
  have h := (isSign_iff T).mp hT
  rw [seven_cycles T hT, h.Th_dE, h.S4_dE, h.K3_dE, h.S6_dE]
  ring

end SavchenkoEight
