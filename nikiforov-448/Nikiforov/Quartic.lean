module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Tactic.Linarith

public section
open Matrix
namespace Nikiforov.Completion
variable {ι : Type*} [Fintype ι]
local notation "M" => Matrix ι ι ℝ

private theorem tr_four_nonneg {A B C D : M}
    (a : ∀ i j, 0 ≤ A i j) (b : ∀ i j, 0 ≤ B i j)
    (c : ∀ i j, 0 ≤ C i j) (d : ∀ i j, 0 ≤ D i j) :
    0 ≤ trace (A*B*C*D) := by
  have prod {X Y : M} (x : ∀ i j, 0 ≤ X i j) (y : ∀ i j, 0 ≤ Y i j) :
      ∀ i j, 0 ≤ (X*Y) i j := fun i j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (x i k) (y k j)
  exact Finset.sum_nonneg fun i _ => prod (prod (prod a b) c) d i i

private theorem norm_sq_nonneg (X : M) : 0 ≤ trace (Xᵀ*X) :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X j i)

private theorem rotate (A B C D : M) :
    trace (A*B*C*D) = trace (D*A*B*C) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

variable [DecidableEq ι]
set_option maxHeartbeats 1000000 in
/-- A sum-of-squares proof of the quartic trace remainder. The slack is
‖TD-DT‖²_F + tr((T-D)D³) + 3 tr(D(T-D)T(T-D)). -/
theorem trace_remainder (T D : M) (ht : T.IsSymm) (hd : D.IsSymm)
    (hd₀ : ∀ i j, 0 ≤ D i j) (hle : ∀ i j, D i j ≤ T i j) :
    trace ((T-D)^4) - trace (T^4) + 4*trace (T^3*D) ≤ 3*trace (T^3*D) := by
  have ha : ∀ i j, 0 ≤ (T-D) i j := fun i j => sub_nonneg.mpr (hle i j)
  have h₁ := tr_four_nonneg ha hd₀ hd₀ hd₀
  have h₂ := tr_four_nonneg hd₀ ha (show ∀ i j, 0 ≤ T i j from
    fun i j => (hd₀ i j).trans (hle i j)) ha
  have h₃ := norm_sq_nonneg (T*D-D*T)
  rw [transpose_sub, transpose_mul, transpose_mul, ht.eq, hd.eq] at h₃
  simp only [show (4:ℕ) = 3+1 by rfl, pow_succ, pow_zero, one_mul, Matrix.mul_sub,
    Matrix.sub_mul, ← Matrix.mul_assoc, trace_sub] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,
    rotate T T T D, rotate D T T T, rotate T D T T,
    rotate T D D D, rotate D T D D, rotate D D T D,
    rotate T T D D, rotate D T T D, rotate D D T T, rotate T D T D]

end Nikiforov.Completion
