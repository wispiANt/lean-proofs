module
public import Cubic.Order

@[expose] public section
open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {M : Type*} [AddCommGroup M]

def distinct (a b c : Fin n) := a ≠ b ∧ b ≠ c ∧ c ≠ a
instance (a b c : Fin n) : Decidable (distinct a b c) := by unfold distinct; infer_instance

def off (f : Fin n → Fin n → Fin n → M) (a : Fin n) :=
  ∑ b, ∑ c, if distinct a b c then f a b c else 0

lemma exclude (f : Fin n → Fin n → Fin n → M) (a : Fin n) :
    off f a = (∑ b, ∑ c, f a b c) - (∑ c, f a a c) - (∑ b, f a b b) -
      (∑ b, f a b a) + (f a a a + f a a a) := by
  have e (b c : Fin n) :
      (if distinct a b c then f a b c else 0) =
      f a b c - (if a=b then f a b c else 0) - (if b=c then f a b c else 0) -
      (if a=c then f a b c else 0) +
      (if a=b then if a=c then f a b c + f a b c else 0 else 0) := by
    by_cases h : a=b <;> by_cases j : b=c <;> by_cases k : a=c <;>
      simp_all [distinct, Ne.symm]
  simp only [off,e,sum_add_distrib,sum_sub_distrib,← ite_sum_zero,sum_ite_eq,
    mem_univ,ite_true]

lemma expand (A : Fin n → Mat d K) :
    F₃ A = S A*S A*S A - (∑ i, A i*A i)*S A - S A*(∑ i, A i*A i) -
      (∑ i, A i*S A*A i) + ((∑ i, A i*A i*A i) + ∑ i, A i*A i*A i) := by
  rw [Recht.F₃, two_smul ℝ]
  unfold Recht.T Recht.U Recht.V
  abel

/-- Identify the shared cubic moment polynomial with the ordered sum. -/
theorem ordered₃ (A : Fin n → Mat d K) :
    F₃ A = ∑ a, off (fun i j l => A i * A j * A l) a := by
  rw [expand]
  simp only [exclude,sum_add_distrib,sum_sub_distrib,S ,← Matrix.sum_mul,← Matrix.mul_sum,
    ]
  simp only [Matrix.mul_assoc,← Matrix.mul_sum,← Matrix.sum_mul]

lemma herm₃ {A : Fin n → Mat d K} (ha : ∀ i, 0 ≤ A i) : (F₃ A)ᴴ = F₃ A := by
  simp only [expand,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,conjTranspose_sum,
    herm (ha _),sHerm ha,Matrix.mul_assoc]
  abel
