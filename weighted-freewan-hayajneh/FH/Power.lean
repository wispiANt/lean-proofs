module

public import FH.Strip

@[expose] public section

noncomputable section
namespace FH
open Matrix Complex
open scoped Matrix ComplexOrder ComplexConjugate
set_option maxHeartbeats 800000
variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
abbrev Sq (n : Type) := Matrix n n ℂ

structure PD (n : Type) [Fintype n] where
  val : Sq n
  pos : val.PosDef

namespace PD
variable (A : PD n)
def basis : Sq n := A.pos.1.eigenvectorUnitary
def ev : n → ℝ := A.pos.1.eigenvalues
lemma positive (i : n) : 0 < A.ev i := A.pos.eigenvalues_pos i
@[simp] lemma iso : A.basisᴴ * A.basis = 1 := A.pos.1.eigenvectorUnitary.property.1
@[simp] lemma coiso : A.basis * A.basisᴴ = 1 := A.pos.1.eigenvectorUnitary.property.2
lemma spectral : A.basis * diagonal (fun i => (A.ev i : ℂ)) * A.basisᴴ = A.val :=
  A.pos.1.spectral_theorem.symm

def flow (z : ℂ) : Sq n :=
  A.basis * diagonal (fun i => Complex.exp (Real.log (A.ev i) * z)) * A.basisᴴ

def pow (t : ℝ) : Sq n := A.flow t

lemma formula (t : ℝ) :
    A.pow t = A.basis * diagonal (fun i => ((A.ev i ^ t : ℝ) : ℂ)) * A.basisᴴ := by
  unfold pow flow
  congr 2
  apply congrArg diagonal
  funext i
  rw [Real.rpow_def_of_pos (A.positive i),ofReal_exp,ofReal_mul]

@[simp] lemma zero : A.flow 0 = 1 := by
  simp [flow,diagonal_one]
@[simp] lemma pow_zero : A.pow 0 = 1 := by simp [pow]
@[simp] lemma pow_one : A.pow 1 = A.val := by simpa [formula] using A.spectral

lemma add (z w : ℂ) : A.flow z * A.flow w = A.flow (z+w) := by
  unfold flow
  rw [Matrix.mul_assoc,← Matrix.mul_assoc A.basisᴴ,← Matrix.mul_assoc A.basisᴴ,
    iso,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc A.basis,diagonal_mul_diagonal]
  simp [mul_add,Complex.exp_add]

lemma plus (x y : ℝ) : A.pow x * A.pow y = A.pow (x+y) := by
  simp only [pow,add,ofReal_add]

lemma adj (z : ℂ) : (A.flow z)ᴴ = A.flow (conj z) := by
  unfold flow
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc]
  congr 2
  ext i j
  by_cases e : i = j
  · subst j; simp [← Complex.exp_conj]
  · simp [e,Ne.symm e]

@[simp] lemma herm (x : ℝ) : (A.pow x)ᴴ = A.pow x := by simp [pow,adj]
lemma unit (x : ℝ) : IsUnit (A.pow x) :=
  IsUnit.of_mul_eq_one_right (A.pow (-x)) (by rw [plus,neg_add_cancel,pow_zero])

lemma pd (x : ℝ) : (A.pow x).PosDef := by
  have h := PosDef.conjTranspose_mul_self (A.pow (x/2))
    (Matrix.mulVec_injective_of_isUnit (A.unit _))
  rwa [herm,plus,add_halves] at h

lemma regular (x : ℝ) : Regular (fun z => A.flow (x*z)) := by
  apply Regular.mul _ (Regular.const _)
  apply Regular.mul (Regular.const _)
  intro i j
  by_cases h : i = j
  · subst j
    simpa [ofReal_mul,mul_assoc] using Strip.exponential (Real.log (A.ev i)*x)
  · simp only [diagonal_apply_ne _ h]
    exact Strip.const _

lemma imaginary (z : ℂ) (hz : z.re = 0) : Iso (A.flow z) := by
  unfold Iso
  rw [adj,add,show conj z + z = 0 by apply Complex.ext <;> simp [hz],zero]

end PD

variable {k : ℕ} {a b : ℝ}
omit [DecidableEq m] in
lemma Bound.right {X : Matrix m n ℂ} {R : Sq n} (h : Bound k X a) (e : Iso R) :
    Bound k (X * R) a := by
  intro U V u v
  simpa [Matrix.mul_assoc] using h _ _ u (e.mul v)

/-- Two-sided interpolation with arbitrary real powers, including negative ones. -/
theorem Bound.sandwich (H : PD m) (L : PD n) (x y : ℝ) {X : Matrix m n ℂ}
    (h : Bound k X a) (g : Bound k (H.pow x * X * L.pow y) b)
    {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Bound k (H.pow (x*u) * X * L.pow (y*u)) (a ^ (1-u) * b ^ u) := by
  have reg := ((H.regular x).mul (Regular.const X)).mul (L.regular y)
  simp only [PD.pow,ofReal_mul]
  apply Bound.interpolate reg _ _ hu
  · intro z hz
    apply Bound.right
    · apply Bound.left h
      rw [PD.adj]
      exact H.imaginary _ (by simp [mul_re,hz])
    · exact L.imaginary _ (by simp [mul_re,hz])
  · intro z hz
    have e : (x:ℂ)*z = x*(z-1)+(x:ℂ) := by ring
    have f : (y:ℂ)*z = (y:ℂ)+y*(z-1) := by ring
    rw [e,f,← PD.add,← PD.add]
    have t := (g.left (R := H.flow (x*(z-1))) (by
      rw [PD.adj]; exact H.imaginary _ (by simp [mul_re,hz]))).right
        (L.imaginary (y*(z-1)) (by simp [mul_re,hz]))
    simpa only [Matrix.mul_assoc,PD.pow] using t
end FH
