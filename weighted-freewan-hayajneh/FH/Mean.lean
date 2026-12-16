module

public import FH.Blocks

@[expose] public section

noncomputable section
namespace FH
open Matrix Finset
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1200000
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PD
variable (A B : PD n) (s t : ℝ)

def sandwich (x y : ℝ) : PD n :=
  ⟨A.pow x * B.pow y * A.pow x, by
    simpa only [herm] using (B.pd y).conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (A.unit x))⟩

def innerFactor := A.sandwich B (-(s/2)) s
/-- The weighted geometric mean of the s-th powers. -/
def mean := A.sandwich (A.innerFactor B s) (s/2) t

def factor := A.pow (s/2) * (A.innerFactor B s).pow (t/2)

lemma square : A.factor B s t * (A.factor B s t)ᴴ = (A.mean B s t).val := by
  unfold factor
  rw [conjTranspose_mul,herm,herm,Matrix.mul_assoc,← Matrix.mul_assoc ((A.innerFactor B s).pow _),
    plus,add_halves,← Matrix.mul_assoc]
  rfl

lemma first : Iso (A.pow (-(s/2)) * A.factor B s t * (A.innerFactor B s).pow (-(t/2))) := by
  unfold factor
  rw [← Matrix.mul_assoc,plus,neg_add_cancel,pow_zero,Matrix.one_mul,plus,add_neg_cancel,pow_zero]
  simp [Iso]

lemma second : Iso (B.pow (-(s/2)) * A.factor B s t * (A.innerFactor B s).pow ((1-t)/2)) := by
  unfold factor
  rw [Matrix.mul_assoc,Matrix.mul_assoc,plus,show t/2+(1-t)/2 = 1/2 by ring,Iso,mul_eq_one_comm]
  let T := A.innerFactor B s
  have e : A.pow (s/2) * T.val * A.pow (s/2) = B.pow s := by
    change A.pow _ * (A.pow _ * B.pow s * A.pow _) * A.pow _ = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,plus,add_neg_cancel,pow_zero,Matrix.one_mul,
      Matrix.mul_assoc,plus,neg_add_cancel,pow_zero,Matrix.mul_one]
  rw [conjTranspose_mul,conjTranspose_mul,herm,herm,herm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (T.pow _),plus,add_halves,pow_one,← Matrix.mul_assoc T.val,
    ← Matrix.mul_assoc (A.pow _),← Matrix.mul_assoc (A.pow _),e,plus,plus,
    show -(s/2)+(s+ -(s/2)) = 0 by ring,pow_zero]
end PD

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (A B : ι → PD n) (s t : ℝ)
def C := fun i => (A i).mean (B i) s t
def T := fun i => (A i).innerFactor (B i) s
def Z := fun i => (A i).factor (B i) s t

omit [DecidableEq ι] in
lemma row_square : row (Z A B s t) * (row (Z A B s t))ᴴ = (total (C A B s t)).val := by
  rw [row_mul]; simp only [Z,PD.square,C,total]

omit [Nonempty ι] in
lemma block_square : blockDiagonal (Z A B s t) * (blockDiagonal (Z A B s t))ᴴ =
    blockDiagonal fun i => (C A B s t i).val := by
  simp only [blockDiagonal_conjTranspose,← blockDiagonal_mul,Z,PD.square,C]

lemma ends {k : ℕ} {a : ℝ} (hs : 1 ≤ s) (h : Bound k (blockDiagonal (Z A B s t)) a) :
    Bound k ((total A).pow (-(1/2)) * row (Z A B s t) * bp (T A B s) (-(t/2)*(1/s)))
      (a ^ (1-1/s)) ∧
    Bound k ((total B).pow (-(1/2)) * row (Z A B s t) * bp (T A B s) ((1-t)/2*(1/s)))
      (a ^ (1-1/s)) := by
  constructor
  · apply reduce _ _ _ hs h
    simp only [bp,← blockDiagonal_mul]
    exact block_iso fun i => (A i).first (B i) s t
  · apply reduce _ _ _ hs h
    simp only [bp,← blockDiagonal_mul]
    exact block_iso fun i => (A i).second (B i) s t
end FH
