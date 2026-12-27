module

public import Four.Klein

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
variable {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ} [NeZero n]

def intNum (a b c : Fin n) : ℤ :=
  let N := (n : ℤ)
  let z := (if a = c then 1 else 0 : ℤ) + (if a+c = b then 1 else 0 : ℤ)
  if interior b a ∧ interior b c then
    N * (z + if b = 0 then 1 else 0) - 6
  else if interior b a ∨ interior b c then
    if b = 0 then -((N-2)*(N-3)) else 2*(N-3)
  else if b = 0 then (N-1)*(N-2)*(N-3) else -((N-2)*(N-3))

lemma cast_num (a b c : Fin n) : (intNum a b c : ℝ) = numerator a b c := by
  unfold intNum numerator pairs denom
  push_cast
  rfl

set_option maxHeartbeats 4000000 in
lemma table5 : ∀ a b c : Fin 5, Gram.numerator 5 a.val b.val c.val (5 == 4) = intNum a b c := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma table6 : ∀ a b c : Fin 6, Gram.numerator 6 a.val b.val c.val (6 == 4) = intNum a b c := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma table7 : ∀ a b c : Fin 7, Gram.numerator 7 a.val b.val c.val (7 == 4) = intNum a b c := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma table (hn : 5 ≤ n) (hu : n ≤ 7) :
    ∀ a b c : Fin n, Gram.numerator n a.val b.val c.val (n == 4) = intNum a b c := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 by omega) with h|h|h <;> subst n
  · exact table5
  · exact table6
  · exact table7

lemma agree (hn : 5 ≤ n) (hu : n ≤ 7) (a b c : Fin n) :
    coeff a b c = coefficient a b c := by
  rw [coeff,table hn hu,cast_num,factor (by omega),coefficient]

local notation "M" => Mat (Fin n × d) ℂ

def Translated (U : Fin n → unitaryGroup (Fin n × d) ℂ) :=
  ∀ (X : M) i, T (fun j => (U j).val * X * (U j).valᴴ) i =
    (U i).val * multiplier (coord d ℂ) X X X * (U i).valᴴ

theorem cyclic_translation (hn : 5 ≤ n) (hu : n ≤ 7) (p : Cyclic n) :
    Translated (d := d) p.unitaryPhase := by
  intro X i
  have h (a b : Fin n) : p.twist (shift a b) X = p.twist a (p.twist b X) := by
    ext r s
    simp only [shift,ite_eq_right (show n ≠ 4 by omega),Cyclic.twist,of_apply]
    rw [p.symm (a+b),p.add,p.symm _ a,p.symm _ b,mul_assoc]
  have g (A B : M) : p.twist i (A*B) = p.twist i A * p.twist i B := by
    have e : (p.unitaryPhase i (d := d)).valᴴ * (p.unitaryPhase i).val = 1 :=
      (p.unitaryPhase i).property.1
    simp only [p.twist_eq,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (p.unitaryPhase i).valᴴ (p.unitaryPhase i).val,e,Matrix.one_mul]
  have r (f : Fin n → M) : p.twist i (∑ a, f a) = ∑ a, p.twist i (f a) := by
    simp only [p.twist_eq,Matrix.mul_sum,Matrix.sum_mul]
  have s (x : ℝ) (Y : M) : p.twist i (x • Y) = x • p.twist i Y := by
    rw [p.twist_eq,Matrix.mul_smul,Matrix.smul_mul,p.twist_eq]
  simp only [← p.twist_eq,p.cubic_eq (show 4 ≤ n by omega),T,cubicForm,r,s,h,g,agree hn hu]
  rw [sum_comm]

theorem klein_translation : Translated (d := d) Klein.U := Klein.translated

end
end UI4.Small
