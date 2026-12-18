module

public import Nikiforov.Majorant
public import Nikiforov.CloneSupport

@[expose] public section
noncomputable section
open Matrix Finset
open Nikiforov.Cloning
namespace Nikiforov.Completion
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

def lift {T : M} (h : T.IsHermitian) (f : ℝ → ℝ) :=
  basis h * diagonal (f ∘ h.eigenvalues) * (basis h)ᵀ

theorem lift_trace {T : M} (h : T.IsHermitian) (f : ℝ → ℝ) (D : M) :
    trace (lift h f * D) =
      ∑ i, f (h.eigenvalues i) * ((basis h)ᵀ * D * basis h) i i := by
  rw [lift, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basis h)ᵀ]
  simp [trace, diagonal_mul]

theorem lift_id {T : M} (h : T.IsHermitian) : lift h id = T := by
  rw [lift,Function.id_comp,← Cloning.diag h,← Matrix.mul_assoc,← Matrix.mul_assoc,
    (orth h).1,Matrix.one_mul,Matrix.mul_assoc,(orth h).1,Matrix.mul_one]

theorem lift_pow {T : M} (h : T.IsHermitian) (k : ℕ) :
    lift h (fun x => x ^ k) = T^k := by
  have he (m : ℕ) : (basis h)ᵀ * T^m * basis h = diagonal h.eigenvalues ^ m := by
    induction m with
    | zero => simp [(orth h).2]
    | succ m ih =>
      rw [pow_succ,pow_succ,← ih,← Cloning.diag h, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc _ (basis h) (basis h)ᵀ, (orth h).1,Matrix.mul_one,
        Matrix.mul_assoc _ (T^m)]
  rw [lift, show diagonal ((fun x : ℝ => x ^ k) ∘ h.eigenvalues) =
    diagonal h.eigenvalues ^ k by rw [diagonal_pow]; rfl, ← he,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, (orth h).1, Matrix.one_mul, Matrix.mul_assoc,
    (orth h).1, Matrix.mul_one]

theorem tr_pow {T : M} (h : T.IsHermitian) (k : ℕ) :
    trace (T^k) = ∑ i, h.eigenvalues i ^ k := by
  rw [← lift_pow h,lift,trace_mul_cycle,(orth h).2,Matrix.one_mul]
  simp

theorem trace_support {T A : M} (ht : T.IsHermitian) (ha : A.IsHermitian)
    (f d : ℝ → ℝ) (hf : ∀ x y, f x+d x*(y-x) ≤ f y) :
    (∑ i, f (ht.eigenvalues i)) - trace (lift ht d * (T-A)) ≤
      ∑ j, f (ha.eigenvalues j) := by
  let P := basis ht
  let Q := basis ha
  let R := Pᵀ*Q
  have h₁ : R * Rᵀ = 1 := by
    unfold R
    rw [transpose_mul,transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Pᵀ,
      show Q*Qᵀ = 1 from (orth ha).1, Matrix.mul_one]
    exact (orth ht).2
  have h₂ : Rᵀ * R = 1 := by
    unfold R
    rw [transpose_mul,transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc Qᵀ,
      show P*Pᵀ = 1 from (orth ht).1, Matrix.mul_one]
    exact (orth ha).2
  have hm (i : ι) : ∑ j, R i j^2 = 1 := by
    simpa [Matrix.mul_apply,sq] using congrArg (fun U : M => U i i) h₁
  have hn (j : ι) : ∑ i, R i j^2 = 1 := by
    simpa [Matrix.mul_apply,sq] using congrArg (fun U : M => U j j) h₂
  have he (i : ι) : (Pᵀ*A*P) i i = ∑ j, R i j^2 * ha.eigenvalues j := by
    have h : Pᵀ*A*P = R*diagonal ha.eigenvalues*Rᵀ := by
      conv_lhs => enter [1,2]; rw [← lift_id ha,lift,Function.id_comp]
      unfold R P Q
      rw [transpose_mul,transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [h, Matrix.mul_apply]
    exact sum_congr rfl fun j _ => by rw [mul_diagonal,transpose_apply]; ring
  rw [lift_trace, Matrix.mul_sub, Matrix.sub_mul, Cloning.diag ht, ← sum_sub_distrib]
  calc
    _ ≤ ∑ i, ∑ j, R i j^2*f (ha.eigenvalues j) := by
      apply sum_le_sum
      intro i _
      refine le_trans (le_of_eq ?_) (sum_le_sum (s := univ) fun j _ =>
        mul_le_mul_of_nonneg_left (hf (ht.eigenvalues i) (ha.eigenvalues j)) (sq_nonneg (R i j)))
      rw [Matrix.sub_apply, diagonal_apply_eq, he]
      simp_rw [mul_add,mul_left_comm (R i _ ^ 2) (d _),mul_sub]
      rw [sum_add_distrib,← sum_mul,hm,one_mul,sum_sub_distrib,← mul_sum,← mul_sum,← sum_mul,hm]
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [← sum_mul,hn,one_mul]

end Nikiforov.Completion
