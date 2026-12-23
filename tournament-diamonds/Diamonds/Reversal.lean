module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The effect of reversing one arc on `tr S⁴`
-/

namespace TournamentDiamonds
open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem trace_fourth (S F : Matrix V V ℚ) :
    trace ((S + F) * (S + F) * ((S + F) * (S + F))) =
      trace (S * S * (S * S)) + 4 * trace (S * S * S * F) + 4 * trace (S * S * (F * F)) +
      2 * trace (S * F * (S * F)) + 4 * trace (S * (F * F * F)) + trace (F * F * (F * F)) := by
  have e : (S + F) * (S + F) * ((S + F) * (S + F)) =
      S * S * (S * S) + (S * S * S * F + S * S * (F * S) + S * (F * (S * S)) + F * (S * S * S)) +
      (S * S * (F * F) + S * (F * F * S) + F * F * (S * S) + F * (S * S * F)) +
      (S * F * (S * F) + F * (S * F * S)) +
      (S * (F * F * F) + F * (S * (F * F)) + F * F * (S * F) + F * F * F * S) +
      F * F * (F * F) := by noncomm_ring
  have a1 : trace (S * S * (F * S)) = trace (S * S * S * F) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]; congr 1; noncomm_ring
  have a2 : trace (S * (F * (S * S))) = trace (S * S * S * F) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]; congr 1; noncomm_ring
  have a3 : trace (F * (S * S * S)) = trace (S * S * S * F) := trace_mul_comm _ _
  have b1 : trace (S * (F * F * S)) = trace (S * S * (F * F)) := by
    rw [← Matrix.mul_assoc, trace_mul_comm]; congr 1; noncomm_ring
  have b2 : trace (F * F * (S * S)) = trace (S * S * (F * F)) := trace_mul_comm _ _
  have b3 : trace (F * (S * S * F)) = trace (S * S * (F * F)) := by
    rw [trace_mul_comm]; congr 1; noncomm_ring
  have c1 : trace (F * (S * F * S)) = trace (S * F * (S * F)) := by
    rw [trace_mul_comm]; congr 1; noncomm_ring
  have d1 : trace (F * (S * (F * F))) = trace (S * (F * F * F)) := by
    rw [trace_mul_comm]; congr 1; noncomm_ring
  have d2 : trace (F * F * (S * F)) = trace (S * (F * F * F)) := by
    rw [trace_mul_comm]; congr 1; noncomm_ring
  have d3 : trace (F * F * F * S) = trace (S * (F * F * F)) := trace_mul_comm _ _
  rw [e]; simp only [trace_add, a1, a2, a3, b1, b2, b3, c1, d1, d2, d3]; ring

/-- For distinct v and w, the skew matrix with 1 at (v,w), −1 at (w,v) and zeros elsewhere. For v = w it is zero. -/
def E (v w : V) : Matrix V V ℚ := Matrix.single v w 1 - Matrix.single w v 1

theorem trace_mul_E (X : Matrix V V ℚ) (v w : V) : trace (X * E v w) = X w v - X v w := by
  simp [E, Matrix.mul_sub, trace_sub, trace_mul_single]

theorem E_sq {v w : V} (h : v ≠ w) : E v w * E v w =
    -(Matrix.single v v 1 + Matrix.single w w 1) := by
  simp [E, Matrix.mul_sub, Matrix.sub_mul, h, h.symm]; abel

theorem E_cube {v w : V} (h : v ≠ w) : E v w * E v w * E v w = - E v w := by
  rw [E_sq h]; simp [E, Matrix.mul_sub, Matrix.add_mul, h, h.symm]; abel

theorem trace_mul_E_sq (X : Matrix V V ℚ) {v w : V} (h : v ≠ w) :
    trace (X * (E v w * E v w)) = -(X v v + X w w) := by
  rw [E_sq h]; simp [Matrix.mul_add, trace_mul_single]

theorem single_mid (S : Matrix V V ℚ) (v w a b : V) :
    (S * Matrix.single v w (1 : ℚ) * S) a b = S a v * S w b := by
  rw [Matrix.mul_apply, sum_eq_single w]
  · rw [mul_single_apply_same, mul_one]
  · intro j _ h; rw [mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]
  · simp

theorem trace_SESE (S : Matrix V V ℚ) (hS : ∀ i j, S j i = - S i j) (v w : V) :
    trace (S * E v w * (S * E v w)) = 2 * S v w ^ 2 := by
  have d : ∀ i, S i i = 0 := fun i => by linarith [hS i i]
  have e : ∀ a b, (S * E v w * S) a b = S a v * S w b - S a w * S v b := by
    intro a b
    rw [← single_mid S v w a b, ← single_mid S w v a b, ← Matrix.sub_apply, E, Matrix.mul_sub,
      Matrix.sub_mul]
  rw [← Matrix.mul_assoc, trace_mul_E, e, e, d, d, hS v w]; ring

omit [DecidableEq V] in
theorem cube_skew (S : Matrix V V ℚ) (hS : ∀ i j, S j i = - S i j) (v w : V) :
    (S * S * S) w v = - (S * S * S) v w := by
  have h : Sᵀ = -S := by ext i j; exact hS i j
  have : (S * S * S)ᵀ = - (S * S * S) := by
    simp only [transpose_mul, h]; noncomm_ring
  exact congrFun (congrFun this v) w

/-- Reversing the arc `v → w`. -/
theorem reversal (S : Matrix V V ℚ) (hS : ∀ i j, S j i = - S i j) {v w : V} (h : v ≠ w)
    (hs : S v w = 1) (d : ℚ) (hv : (S * S) v v = -d) (hw : (S * S) w w = -d) :
    trace ((S + (-2 : ℚ) • E v w) * (S + (-2 : ℚ) • E v w) *
        ((S + (-2 : ℚ) • E v w) * (S + (-2 : ℚ) • E v w))) =
      trace (S * S * (S * S)) + 16 * (S * S * S) v w + 32 * d - 16 := by
  rw [trace_fourth]
  simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_smul, smul_eq_mul]
  rw [trace_mul_E_sq _ h, trace_mul_E_sq _ h, trace_SESE S hS, E_cube h, Matrix.mul_neg,
    trace_neg, trace_mul_E, trace_mul_E, cube_skew S hS, hv, hw, hS v w, hs, E_sq h]
  simp [h, h.symm]
  ring

end TournamentDiamonds
