module

public import Four.Dilation
public import Four.Inversion

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} [NeZero n] {d : Type*} [Fintype d] [DecidableEq d]

/-- Mask on consecutive differences. The six sums are the six pairwise differences. -/
def mask (x : Triple n) : ℂ :=
  if x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0 ∧ x.1+x.2.1 ≠ 0 ∧
      x.2.1+x.2.2 ≠ 0 ∧ x.1+x.2.1+x.2.2 ≠ 0 then 1 else 0

lemma edge_mask (i j k l : Fin n) :
    mask (i-j,j-k,k-l) =
      if k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i then 1 else 0 := by
  simp only [mask,sub_add_sub_cancel,ne_eq,sub_eq_zero]
  split_ifs <;> grind

namespace Cyclic
variable (p : Cyclic n)
local notation "M" => Mat (Fin n × d) ℂ
local notation "E" => coord d ℂ (n := n)

def twist (a : Fin n) (X : M) : M :=
  Matrix.of fun i j => p.w a (i.1-j.1) * X i j

lemma block (a i j : Fin n) (X : M) :
    E i * p.twist a X * E j = p.w a (i-j) • (E i * X * E j) := by
  ext r s
  simp only [coord,mul_diagonal,diagonal_mul,twist,of_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs with h g <;> simp_all

omit [NeZero n] in
lemma resolve (X Y Z : M) :
    X * Y * Z = ∑ j, ∑ k, ∑ i, ∑ l, E i * X * E j * Y * E k * Z * E l := by
  simp only [← Matrix.mul_sum,← Matrix.sum_mul,coord_sum,Matrix.mul_one,Matrix.one_mul]

omit [NeZero n] in
lemma blocks (X Y Z : M) (i j k l : Fin n) :
    (E i * X * E j) * (E j * Y * E k) * (E k * Z * E l) =
      E i * X * E j * Y * E k * Z * E l := by
  have h (b : Fin n) (V : M) : E b * (E b * V) = E b * V := by
    rw [← Matrix.mul_assoc,coord_mul,ite_eq_left rfl]
  simp only [Matrix.mul_assoc,h]

lemma twisted_product (a : Triple n) (X Y Z : M) :
    p.twist a.1 X * p.twist a.2.1 Y * p.twist a.2.2 Z =
    ∑ j, ∑ k, ∑ i, ∑ l, p.wave a (i-j,j-k,k-l) •
      (E i * X * E j * Y * E k * Z * E l) := by
  rw [resolve]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [← blocks,block,block,block]
  simp only [Matrix.smul_mul,Matrix.mul_smul,blocks,smul_smul,wave]
  congr 1; ring

/-- Fourier expansion (3), with normalization included in the coefficients. -/
def weight (a : Triple n) : ℂ := ((rate n)⁻¹ : ℝ) • p.coeff mask a

theorem expansion (X Y Z : M) :
    multiplier E X Y Z = ∑ a : Triple n, p.weight a •
      (p.twist a.1 X * p.twist a.2.1 Y * p.twist a.2.2 Z) := by
  simp only [multiplier,twisted_product,Finset.smul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2; ext j
    rw [sum_comm]
    arg 2; ext k
    rw [sum_comm]
    arg 2; ext i
    rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  simp only [weight,smul_assoc,← Finset.smul_sum]
  simp only [smul_smul,← Finset.sum_smul,p.inverse,edge_mask]
  split <;> simp

end Cyclic
end
end UI4
