module
public import FiskMinors.Shift
public import FiskMinors.Polar

@[expose] public noncomputable section
open Polynomial
namespace Fisk

private def M (P : ℂ[X]) (d : ℕ) : ℂ := aeval shift P seed d

private theorem M_add (P Q : ℂ[X]) (d : ℕ) : M (P+Q) d = M P d + M Q d := by
  simp [M]

private theorem M_X (P : ℂ[X]) (d : ℕ) :
    M (X*P) d = M P (d+1) + M P (if d=0 then 1 else d-1) := by
  simp [M, shift]

private theorem M_C (a : ℂ) (d : ℕ) : M (C a) d = a * seed d := by
  simp [M, Algebra.algebraMap_eq_smul_one]

private theorem M_deriv (P : ℂ[X]) (d : ℕ) :
    M P.derivative d - M P.derivative (d+2) = ((d:ℂ)+1) * M P (d+1) := by
  induction P using Polynomial.induction_on generalizing d with
  | C a => simp [M_C, seed, show ∀ k, M 0 k = 0 by simp [M]]
  | add P Q hp hq =>
    simp only [derivative_add, M_add]
    linear_combination hp d + hq d
  | monomial n a ih =>
    rw [show C a * X^(n+1) = X * (C a * X^n) by ring,
      derivative_mul, derivative_X, one_mul]
    simp only [M_add, M_X, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
      Nat.add_sub_cancel, Nat.reduceEqDiff]
    cases d with
    | zero =>
      have h := ih 1
      norm_num at h ⊢
      linear_combination h
    | succ d =>
      have h := ih (d+2)
      have h2 := ih d
      simp at h h2 ⊢
      linear_combination h + h2

def catMoment := moment (delta (fun j => if j=0 then 1 else 0)) 1

theorem catMoment_apply (P : ℂ[X]) :
    catMoment P = aeval shift P seed 0 - aeval shift P seed 2 := by
  simp [catMoment, moment_apply, Finset.sum_range_succ, delta, sub_eq_add_neg]

theorem catMoment_one : catMoment 1 = 1 := by simp [catMoment_apply, seed]

private theorem M_four_sub (P : ℂ[X]) (d : ℕ) :
    M ((4-X^2)*P) d = 4*M P d - M (X*(X*P)) d := by
  rw [sub_mul, sq, mul_assoc X X, show (4 : ℂ[X]) = C 4 by rw [map_ofNat], C_mul']
  simp [M]

theorem catMoment_deriv (P : ℂ[X]) :
    3 * catMoment (X*P) = catMoment ((4-X^2)*derivative P) := by
  rw [catMoment_apply, catMoment_apply]
  change 3 * (M (X*P) 0 - M (X*P) 2) =
    M ((4-X^2)*derivative P) 0 - M ((4-X^2)*derivative P) 2
  have h := M_deriv P 0
  have h' := M_deriv P 2
  norm_num [M_four_sub, M_X] at h h' ⊢
  linear_combination h' - 3*h

theorem catMoment_nonzero (n : ℕ) (y : ℂ) (hy : 0 < y.re) :
    catMoment ((X+C y)^n) ≠ 0 :=
  catalan_diag _ catMoment_deriv catMoment_one n y hy

theorem moment_delta_eq_catMoment (N : ℕ) (hN : 0 < N) :
    moment (delta (fun j => if j=0 then 1 else 0)) N = catMoment := by
  induction N with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m =>
      rw [← ih (Nat.succ_pos m)]
      unfold moment
      rw [Finset.sum_range_succ _ (m+2)]
      simp [delta]

end Fisk
