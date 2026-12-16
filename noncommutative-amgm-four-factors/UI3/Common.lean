module
public import UI3.Signed

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 2000000
variable {n k : ℕ} {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {A : Fin n → Mat d K} {P Q : Mat d K}

lemma common_score (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P)
    (h : ∀ i, A i * P = avg n • (S A * P)) :
    tr (P*T₃ A) = tr (P*S A^3) := by
  have l (i) : P * A i = avg n • (P * S A) := by
    simpa [p.adj,herm (ha i),sHerm ha] using congrArg conjTranspose (h i)
  let Y := fun i => (avg n • (P*S A)) * A i * (avg n • (S A*P))
  have e : P * F₃ A * P = ∑ i : Fin n, off (fun _ j _ => Y j) i := by
    simp only [ordered₃,off,Matrix.mul_sum,Matrix.sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    split
    · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.mul_assoc _ (A k),h]
    · simp
  have f : ∑ i, Y i = (avg n)^2 • (P * S A^3 * P) := by
    unfold Y
    rw [← Matrix.sum_mul,← Matrix.mul_sum]
    simp only [S,Matrix.mul_smul,Matrix.smul_mul,smul_smul,pow_succ,pow_zero,
      one_mul,Matrix.mul_assoc]
  have a : P * F₃ A * P = Cubic.coeff n • (P * S A^3 * P) := by
    rw [e]
    simp only [exclude,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,← Finset.smul_sum,f,Cubic.coeff,avg]
    module
  have z (M : Mat d K) : tr (P*M*P) = tr (P*M) := by rw [cyc,← Matrix.mul_assoc,p.sq]
  rw [← z,← z (S A^3),T₃,Matrix.mul_smul,Matrix.smul_mul,a,inv_smul_smul₀ (rate₃_pos hn).ne']

/-- Variational top space, allowing any choice inside a tied eigenspace. -/
def TopCommon₃ (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ P : Mat d K, Proj P ∧ tr P = k ∧
    tr (P*S A^3) = ky (cube_pos (Spos ha)).posSemidef.isHermitian k ∧
    ∀ i, A i * P = avg n • (S A * P)
