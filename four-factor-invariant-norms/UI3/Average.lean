module
public import UI3.Kernel
public import UI3.Slot

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {n : ℕ} {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]

def diff (X Y : Mat m ℂ) := (X-Y)*(X-Y)

lemma diff_symm (X Y : Mat m ℂ) : diff X Y = diff Y X := by
  simp only [diff,sub_mul,mul_sub]
  abel

lemma phi_sum (X : Fin n → Mat m ℂ) (a : Fin n) :
    off (fun i j l => Slot.phi₂ (X i) (X j) (X l)) a =
      (2:ℝ) • (((n:ℝ)^2) • (X a * X a) -
        (n:ℝ) • ((∑ i, X i)*X a) - (n:ℝ) • (X a*(∑ i, X i)) -
        (n:ℝ) • (∑ i, X i*X i) + (2:ℝ) • ((∑ i, X i)*(∑ i, X i))) := by
  have e (i j l : Fin n) : Slot.phi₂ (X i) (X j) (X l) =
      diff (X i) (X j) + diff (X i) (X l) - (diff (X j) (X l) + diff (X j) (X l)) := rfl
  have z (i) : diff (X i) (X i) = 0 := by simp [diff]
  rw [exclude]
  simp only [e,z,fun i => diff_symm (X i) (X a),sum_add_distrib,sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum]
  simp only [diff,sub_mul,mul_sub,sum_sub_distrib,
    ← Matrix.sum_mul,← Matrix.mul_sum,sum_const,card_univ,Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum]
  module

namespace Phases
variable (p : Phases n) (a : Fin n) {A : Fin n → Mat d ℂ}

def big (A : Fin n → Mat d ℂ) := p.column a A * (p.column a A)ᴴ

lemma diag (ha : ∀ i, 0 ≤ A i) : (p.column a A)ᴴ * p.column a A = S A :=
  (p.gram a a ha).trans (p.self a A)

lemma row (ha : ∀ i, 0 ≤ A i) (b : Fin n) :
    (p.column a A)ᴴ * (∑ i, p.big i A) * p.column b A =
    (n:ℝ) • p.kernel a b (fun i => A i * A i) := by
  rw [← p.conv,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [big,← Matrix.mul_assoc,Matrix.mul_assoc _ (p.column i A)ᴴ,p.gram _ _ ha,p.gram _ _ ha]

lemma mid (ha : ∀ i, 0 ≤ A i) :
    (p.column a A)ᴴ * (∑ i, p.big i A * p.big i A) * p.column a A =
    (n:ℝ) • (∑ i, A i * S A * A i) := by
  have e (i) : p.kernel a i (fun j => A j*S A) = p.kernel a i A * S A := by
    simp only [kernel,Matrix.sum_mul,Matrix.smul_mul]
  rw [← show p.kernel a a (fun j => A j * S A * A j) = ∑ j, A j * S A * A j from p.self a _,
    ← p.conv a a (fun j => A j * S A) A,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [e,← p.gram a i ha,← p.gram i a ha,← p.diag i ha,big]
  simp only [Matrix.mul_assoc]

lemma double (ha : ∀ i, 0 ≤ A i) :
    (p.column a A)ᴴ * (∑ i, p.big i A) * (∑ i, p.big i A) * p.column a A =
    ((n:ℝ)^2) • (∑ i, A i * A i * A i) := by
  rw [← show p.kernel a a (fun j => A j * A j * A j) = ∑ j, A j * A j * A j from p.self a _,
    pow_two,← smul_smul,← p.conv a a (fun j => A j * A j) A,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [big,← Matrix.mul_assoc,p.row a ha i,Matrix.mul_assoc _ (p.column i A)ᴴ,
    p.gram _ _ ha,Matrix.smul_mul]

lemma compressed (ha : ∀ i, 0 ≤ A i) :
    (p.column a A)ᴴ * off (fun i j l => Slot.phi₂ (p.big i A) (p.big j A) (p.big l A)) a *
      p.column a A = (2*(n:ℝ)^2) • F₃ A := by
  let C := p.column a A
  let Y := ∑ i, p.big i A
  have d := p.diag a ha
  have r := p.row a ha a
  rw [p.self] at r
  have f : Cᴴ * (p.big a A * p.big a A) * C = S A * S A * S A := by
    unfold big C
    rw [← d]
    simp only [Matrix.mul_assoc]
  have g : Cᴴ * (Y * p.big a A) * C = (Cᴴ * Y * C) * S A := by
    rw [← d,big]; simp only [C, Matrix.mul_assoc]
  have h : Cᴴ * (p.big a A * Y) * C = S A * (Cᴴ * Y * C) := by
    rw [← d,big]; simp only [C, Matrix.mul_assoc]
  have j := p.double a ha
  rw [Matrix.mul_assoc (p.column a A)ᴴ (∑ i, p.big i A) (∑ i, p.big i A)] at j
  unfold C at f g h
  unfold Y at g h
  rw [phi_sum,expand]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,f,g,h,j,p.mid a ha,r]
  unfold S
  module
