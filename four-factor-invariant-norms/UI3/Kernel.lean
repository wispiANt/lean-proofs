module
public import UI3.Fourier
public import UI3.Count
public import Norms.Pair

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three.Phases
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
variable {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
variable (p : Phases n) (a b c : Fin n) (A D : Fin n → Mat d ℂ)

def kernel := ∑ i, (star (p.w a i) * p.w b i) • A i

lemma self : p.kernel a a A = S A := by simp only [kernel,p.unit,one_smul,S]

lemma conv :
    ∑ b, p.kernel a b A * p.kernel b c D =
      (n : ℝ) • p.kernel a c (fun i => A i * D i) := by
  have e (i j : Fin n) :
      ∑ b, (star (p.w a i)*p.w b i)*(star (p.w b j)*p.w c j) =
      if i=j then (n:ℂ)*(star (p.w a i)*p.w c i) else 0 := by
    simp_rw [show ∀ b, (star (p.w a i)*p.w b i)*(star (p.w b j)*p.w c j) =
      (star (p.w a i)*p.w c j)*(p.w b i*star (p.w b j)) from fun b => by ring]
    rw [← mul_sum,p.ortho]
    split <;> simp_all [mul_comm]
  simp only [kernel,Matrix.sum_mul]
  simp only [Matrix.mul_sum]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_smul,smul_smul]
  rw [sum_comm,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [← Finset.sum_smul,e,ite_smul,zero_smul,sum_ite_eq,mem_univ,ite_true]
  rw [← smul_smul]
  rw [Nat.cast_smul_eq_nsmul ℂ,Nat.cast_smul_eq_nsmul ℝ]

def piece (i : Fin n) := coord d ℂ i * colMap A
def column := ∑ i, p.w a i • piece A i

variable {A}
lemma gram (ha : ∀ i, 0 ≤ A i) :
    (p.column a A)ᴴ * p.column b A = p.kernel a b A := by
  have e (i j : Fin n) : (piece A i)ᴴ * piece A j = if i=j then A i else 0 := by
    have h : (coord d ℂ i)ᴴ = coord d ℂ i := by simp [coord,diagonal_conjTranspose]
    rw [piece,piece,conjTranspose_mul,h,← Matrix.mul_assoc,Matrix.mul_assoc _ (coord d ℂ i),
      coord_mul]
    split
    · exact col_coord ha _
    · simp
  unfold column kernel
  rw [conjTranspose_sum,Matrix.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [conjTranspose_smul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,e,smul_ite,
    smul_zero,sum_ite_eq,mem_univ,ite_true,smul_smul]
  rw [mul_comm (p.w b i)]
