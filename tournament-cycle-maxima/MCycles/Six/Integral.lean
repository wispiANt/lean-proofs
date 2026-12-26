module

public import MCycles.Six.Bound6

@[expose] public section

/-!
# The identity in integers
-/

namespace SixGap
open Finset Matrix

namespace Tournament

variable {V : Type*}

open scoped Classical in
/-- The sign matrix: `1` along an arc, `-1` against it, `0` on the diagonal. -/
noncomputable def signMatrix (T : Tournament V) : Matrix V V ℤ :=
  fun v w => if T.arc v w then 1 else if T.arc w v then -1 else 0

/-- Out-degree minus in-degree, as a row sum of the sign matrix. -/
noncomputable def excess [Fintype V] (T : Tournament V) (v : V) : ℤ := ∑ w, T.signMatrix v w

/-- The Gram matrix `A Aᵀ` of the sign matrix. -/
noncomputable def gram [Fintype V] (T : Tournament V) : Matrix V V ℤ :=
  T.signMatrix * T.signMatrix.transpose

end Tournament

section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem trace_two {A : Matrix V V ℚ} (h : IsSkew A) : (mM A ^ 2).trace = S4 A := by
  simp only [pow_two, Matrix.trace, Matrix.diag, Matrix.mul_apply, S4]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h.M_symm a b]

theorem trace_three {A : Matrix V V ℚ} (h : IsSkew A) : (mM A ^ 3).trace = S6 A := by
  have e : mM A ^ 3 = -(mN A * mN A) := by
    rw [pow_succ, pow_two]; simp [mN, mM, Matrix.mul_assoc]
  rw [e]
  simp only [Matrix.trace, Matrix.diag, Matrix.neg_apply, Matrix.mul_apply, S6, ← sum_neg_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [h.N_skew a b]; ring

end

variable {V : Type*} [Fintype V]

omit [Fintype V] in
open scoped Classical in
theorem sign_cast (T : Tournament V) (i j : V) : ((T.signMatrix i j : ℤ) : ℚ) = sgn T i j := by
  simp only [Tournament.signMatrix, sgn]; split_ifs <;> norm_num

open scoped Classical in
theorem excess_cast (T : Tournament V) (i : V) : ((T.excess i : ℤ) : ℚ) = rs (sgn T) i := by
  simp only [Tournament.excess, rs, Int.cast_sum, sign_cast]

open scoped Classical in
theorem gram_cast (T : Tournament V) (i j : V) : ((T.gram i j : ℤ) : ℚ) = mM (sgn T) i j := by
  rw [(sgn_isSkew T).M_eq]
  simp only [Tournament.gram, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul,
    sign_cast]

open scoped Classical in
theorem gram_trace (T : Tournament V) (k : ℕ) :
    (((T.gram ^ k).trace : ℤ) : ℚ) = (mM (sgn T) ^ k).trace := by
  have e : (Int.castRingHom ℚ).mapMatrix T.gram = mM (sgn T) := by
    ext i j; exact gram_cast T i j
  rw [← e, ← map_pow]
  simp only [Matrix.trace, Matrix.diag, Int.cast_sum]; rfl

/-- The identity with integer quantities. -/
theorem six_identity [DecidableEq V] (T : Tournament V) (n : ℤ) (hn : n = Fintype.card V) :
    384 * (T.cycleCount 6 : ℤ) =
      n ^ 6 - 9 * n ^ 5 + 21 * n ^ 4 - 22 * n ^ 3 + 9 * n
        - (6 * n ^ 3 - 48 * n ^ 2 + 84 * n - 66) * ∑ i, T.excess i ^ 2
        + 21 * (T.gram ^ 2).trace
        - 3 * ∑ i, T.excess i ^ 4
        + 12 * ∑ i, T.excess i ^ 2 * ∑ j, T.signMatrix i j * T.excess j
        + (6 * n - 42) * ∑ i, (∑ j, T.signMatrix i j * T.excess j) ^ 2
        + 3 * (∑ i, T.excess i ^ 2) ^ 2
        - (T.gram ^ 3).trace := by
  obtain rfl : ‹DecidableEq V› = Classical.decEq V := Subsingleton.elim _ _
  have e := six_cycles T
  have h := sgn_isSkew T
  have t2 := gram_trace T 2
  have t3 := gram_trace T 3
  have x2 := @trace_two V _ (Classical.decEq V) _ h
  have x3 := @trace_three V _ (Classical.decEq V) _ h
  rw [← x2, ← x3, ← t2, ← t3] at e
  simp only [sg, quart, mix, tau, rt, ← excess_cast, ← sign_cast] at e
  subst hn
  simp only [ord] at e
  exact_mod_cast e

end SixGap
