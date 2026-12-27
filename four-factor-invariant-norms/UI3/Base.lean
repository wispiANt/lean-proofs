module
public import Norms.KyFan

@[expose] public section
open Matrix Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option linter.unusedSectionVars false
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]

def form (M A B : Mat d K) := tr (Aᴴ * M * B)

lemma square {M : Mat d K} (h : 0 ≤ M) (A : Mat d K) :
    0 ≤ form M A A ∧ (form M A A = 0 → M * A = 0) := by
  refine ⟨tr_nn (h.posSemidef.conjTranspose_mul_mul_same A).nonneg, fun e => ?_⟩
  have g : CFC.sqrt M * A = 0 := by
    apply gram_zero
    rw [conjTranspose_mul, herm (CFC.sqrt_nonneg M), Matrix.mul_assoc,
      ← Matrix.mul_assoc (CFC.sqrt M), CFC.sqrt_mul_sqrt_self _ h, ← Matrix.mul_assoc]
    exact e
  rw [← CFC.sqrt_mul_sqrt_self _ h, Matrix.mul_assoc, g, Matrix.mul_zero]

def Strict (_M : Mat d K) (x : ℝ) (P : Prop) := 0 ≤ x ∧ (x = 0 → P)

lemma combine {M : Mat d K} {x y : ℝ} {P Q : Prop}
    (a : Strict M x P) (b : Strict M y Q) : Strict M (x+y) (P ∧ Q) := by
  exact ⟨add_nonneg a.1 b.1, fun e =>
    ⟨a.2 (by linarith only [e,a.1,b.1]),b.2 (by linarith only [e,a.1,b.1])⟩⟩

lemma weighted {M : Mat d K} (h : 0 ≤ M) (A : Mat d K) {r : ℝ} (p : 0 < r) :
    Strict M (r * form M A A) (M * A = 0) :=
  ⟨mul_nonneg p.le (square h A).1, fun e => (square h A).2 ((mul_eq_zero.mp e).resolve_left p.ne')⟩

lemma Strict.transfer {M : Mat d K} {x y : ℝ} {P Q : Prop}
    (a : Strict M x P) (e : y = x) (f : P → Q) : Strict M y Q :=
  e.symm ▸ (show Strict M x Q from ⟨a.1, fun z => f (a.2 z)⟩)
