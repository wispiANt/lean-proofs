module

public import Four.SmallGoal

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Klein
noncomputable section
variable {d : Type*} [Fintype d] [DecidableEq d]
set_option maxHeartbeats 1400000
local notation "F" => Fin 4
local notation "M" => Mat (F × d) ℂ
local notation "E" => coord d ℂ (n := 4)

def w (a i : F) : ℤ := if a = 0 ∨ i = 0 ∨ a = i then 1 else -1
def xor (a b : F) := Small.shift a b
def four (f : F → ℤ) := f 0 + f 1 + f 2 + f 3

theorem w_mul : ∀ a i j, w a i * w a j = w a (xor i j) := by decide +kernel
theorem w_shift : ∀ a i j, w (Small.shift a i) j = w a j * w i j := by decide +kernel
theorem w_ortho : ∀ i j, four (fun a => w a i * w a j) = if i = j then 4 else 0 := by
  decide +kernel

def fw (a : Triple 4) (x y z : F) := w a.1 x * w a.2.1 y * w a.2.2 z
def num (a : Triple 4) := Gram.numerator 4 a.1.val a.2.1.val a.2.2.val true

def distinct (x y z : F) : Bool :=
  x != 0 && y != 0 && z != 0 && x != y && y != z && xor x y != z

theorem check_mask : ∀ i j k l : F, distinct (xor i j) (xor j k) (xor k l) =
    decide (k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i) := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem check_table : ∀ x y z, four (fun a => four (fun b => four (fun c =>
    num (a,b,c) * fw (a,b,c) x y z))) = if distinct x y z then 64 else 0 := by
  decide +kernel

lemma sum_four (f : F → ℤ) : ∑ i, f i = four f := by
  simp [Fin.sum_univ_succ,four,add_assoc]

lemma table (x y z : F) :
    ∑ a : Triple 4, Small.coeff a.1 a.2.1 a.2.2 * (fw a x y z : ℝ) =
      if distinct x y z then (rate 4)⁻¹ else 0 := by
  have e : ∑ a : Triple 4, num a * fw a x y z = if distinct x y z then 64 else 0 := by
    simp only [Fintype.sum_prod_type,sum_four]
    exact check_table x y z
  have g (a : Triple 4) :
      Small.coeff a.1 a.2.1 a.2.2 * (fw a x y z : ℝ) =
        ((num a * fw a x y z : ℤ) : ℝ) / denom 4 := by
    simp only [Small.coeff,num,Int.cast_mul,div_mul_eq_mul_div]
    rfl
  simp only [g,← sum_div,← Int.cast_sum,e]
  split <;> norm_num [denom,rate]

def U (a : F) : unitaryGroup (F × d) ℂ :=
  ⟨diagonal (fun i => (w a i.1 : ℂ)), by
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose,diagonal_conjTranspose,
      diagonal_mul_diagonal,← diagonal_one]
    congr 1; funext i
    simp only [Pi.star_apply,w]
    split <;> norm_num⟩

lemma U_zero : (U 0 (d := d)).val = 1 := by
  simp [U,w]

lemma U_shift (a b : F) : (U (Small.shift a b) (d := d)).val = (U a).val * (U b).val := by
  simp only [U,diagonal_mul_diagonal,w_shift,Int.cast_mul]

def rot (a : F) (X : M) := (U a).val * X * (U a).valᴴ

lemma block (a i j : F) (X : M) :
    E i * rot a X * E j = (w a (xor i j) : ℝ) • (E i * X * E j) := by
  ext r s
  simp only [coord,mul_diagonal,diagonal_mul,rot,U,diagonal_conjTranspose,Pi.star_apply,
    Matrix.smul_apply,Complex.real_smul,Complex.ofReal_intCast,star_intCast,← w_mul]
  split_ifs with h g <;> simp_all; ring

lemma product (a : Triple 4) (X : M) :
    rot a.1 X * rot a.2.1 X * rot a.2.2 X =
    ∑ j, ∑ k, ∑ i, ∑ l, (fw a (xor i j) (xor j k) (xor k l) : ℝ) •
      (E i * X * E j * X * E k * X * E l) := by
  rw [Cyclic.resolve]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [← Cyclic.blocks,block,block,block]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Cyclic.blocks,smul_smul,fw,Int.cast_mul]
  congr 1; ring

lemma expansion (X : M) :
    multiplier E X X X = ∑ a : Triple 4, Small.coeff a.1 a.2.1 a.2.2 •
      (rot a.1 X * rot a.2.1 X * rot a.2.2 X) := by
  simp only [multiplier,product,Finset.smul_sum]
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
  simp only [smul_smul,← Finset.sum_smul,table,check_mask,decide_eq_true_eq]
  split <;> simp

lemma rot_shift (a b : F) (X : M) : rot (Small.shift a b) X = rot a (rot b X) := by
  simp only [rot,U_shift,conjTranspose_mul,Matrix.mul_assoc]

lemma rot_mul (a : F) (X Y : M) : rot a (X * Y) = rot a X * rot a Y := by
  have e : (U a (d := d)).valᴴ * (U a).val = 1 := (U a).property.1
  simp only [rot,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U a).valᴴ (U a).val,e,Matrix.one_mul]

theorem translated (X : M) (i : F) :
    Small.T (fun j => (U j).val * X * (U j).valᴴ) i =
      (U i).val * multiplier E X X X * (U i).valᴴ := by
  change Small.T (fun j => rot j X) i = rot i (multiplier E X X X)
  rw [expansion]
  have r (f : Triple 4 → M) : rot i (∑ a, f a) = ∑ a, rot i (f a) := by
    simp only [rot,Matrix.mul_sum,Matrix.sum_mul]
  have s (x : ℝ) (Y : M) : rot i (x • Y) = x • rot i Y := by
    rw [rot,Matrix.mul_smul,Matrix.smul_mul]; rfl
  rw [r]
  simp only [Small.T,Fintype.sum_prod_type,s,rot_mul,rot_shift]

end
end UI4.Klein
