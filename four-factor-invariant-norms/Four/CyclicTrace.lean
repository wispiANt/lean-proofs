module

public import Four.Sandwich
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace UI4
noncomputable section
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 260000
set_option linter.unusedSectionVars false
local notation "M" => Mat (Fin n × d) ℂ
local notation "E" => coord d ℂ (n := n)

def cycle (A B C D : M) : ℝ := tr (A * multiplier E B C D)

lemma cycle_rot (A B C D : M) : cycle A B C D = cycle B C D A := by
  simp only [cycle,multiplier,Matrix.mul_smul,tr_smul,Matrix.mul_sum,tr_sum]
  apply congrArg (fun z : ℝ => (rate n)⁻¹ * z)
  conv_rhs =>
    arg 2; ext k
    rw [sum_comm]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext j
    arg 2; ext k
    rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  split_ifs <;> try contradiction
  all_goals try solve | simp only [Matrix.mul_zero]
  all_goals try solve | exfalso; grind only
  simp only [Matrix.mul_assoc]
  rw [rot A,rot (E i)]
  simp only [Matrix.mul_assoc]

lemma multiplier_adj {B C D : M} (b : Bᴴ = B) (c : Cᴴ = C) (d' : Dᴴ = D) :
    (multiplier E B C D)ᴴ = multiplier E D C B := by
  have e (i : Fin n) : (E i)ᴴ = E i := by simp [coord,diagonal_conjTranspose]
  simp only [multiplier,conjTranspose_smul,star_trivial,conjTranspose_sum]
  apply congrArg (fun z : M => (rate n)⁻¹ • z)
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
  split_ifs
  · simp only [conjTranspose_mul,b,c,d',e,Matrix.mul_assoc]
  · exfalso; grind only
  · exfalso; grind only
  · simp

lemma reverse_cycle {A B C D : M} (a : Aᴴ = A) (b : Bᴴ = B) (c : Cᴴ = C) (d' : Dᴴ = D) :
    cycle A B C D = cycle A D C B := by
  rw [cycle,← tr_star,conjTranspose_mul,a,multiplier_adj b c d',cyc]; rfl

end
end UI4
