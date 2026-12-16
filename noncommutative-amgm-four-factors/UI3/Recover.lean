module
public import UI3.Sum

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]

lemma orthogonal (B C : Matrix m d ℂ) (h : B*Bᴴ*(C*Cᴴ) = 0) : Bᴴ*C = 0 := by
  apply gram_zero
  rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc B,
    ← Matrix.mul_assoc,Matrix.mul_assoc Cᴴ,cyc Cᴴ,Matrix.mul_assoc,h]
  simp [tr]

namespace Phases
variable (p : Phases n) {A : Fin n → Mat d ℂ} {P Q : Mat d ℂ}

lemma recover (hn : 3 ≤ n) (ha : ∀ i, 0 ≤ A i) (q : Proj Q) (r : Proj P)
    (h : ∀ a b c, distinct a b c →
      Two.liftM (p.column a A) Q = 0 ∧ p.big b A * Two.liftM (p.column a A) P = 0) :
    S A*Q = 0 ∧ ∀ i, A i * P = avg n • (S A * P) := by
  let a : Fin n := ⟨0,by omega⟩
  have z : p.column a A * Q = 0 := by
    apply self_mul_conjTranspose_eq_zero.mp
    rw [← lift_eq _ q]
    exact (h a ⟨1,by omega⟩ ⟨2,by omega⟩ (by simp [distinct,a,Fin.ext_iff])).1
  refine ⟨by rw [← p.diag a ha,Matrix.mul_assoc,z,Matrix.mul_zero],?_⟩
  have k (b : Fin n) (e : b ≠ a) : p.kernel b a A * P = 0 := by
    obtain ⟨c,g⟩ : ∃ c : Fin n, distinct a b c := by
      by_cases y : b.val = 1
      · exact ⟨⟨2,by omega⟩,by simp [distinct,a,Fin.ext_iff,y]⟩
      · exact ⟨⟨1,by omega⟩,⟨Ne.symm e,fun f => y (congrArg Fin.val f),by simp [a,Fin.ext_iff]⟩⟩
    have v := (h a b c g).2
    rw [lift_eq _ r] at v
    rw [← p.gram b a ha,Matrix.mul_assoc]
    exact orthogonal _ _ v
  have w := congrArg (· * P) (p.conv a a A A)
  rw [Matrix.sum_mul,sum_eq_single a,p.self,p.self,Matrix.smul_mul] at w
  · have t : (∑ i, Z A i * Z A i) * P = 0 := by
      rw [centered (by omega) A,sub_mul,smul_mul_assoc,B,w,avg,
        inv_smul_smul₀ (by exact_mod_cast (by omega : n ≠ 0)),S,sub_self]
    have l : ∑ i, tr ((Z A i * P)ᴴ * (Z A i * P)) = 0 := by
      have e (i) : (Z A i * P)ᴴ * (Z A i * P) = Pᴴ * (Z A i * Z A i * P) := by
        simp only [conjTranspose_mul,z_adj ha,Matrix.mul_assoc]
      simp only [e,← tr_sum,← Matrix.mul_sum,← Matrix.sum_mul,t,Matrix.mul_zero]
      simp [tr]
    intro i
    have f := gram_zero ((sum_eq_zero_iff_of_nonneg (fun j _ => gram_nn (Z A j * P))).mp l i
      (mem_univ i))
    rwa [Two.Z,sub_mul,smul_mul_assoc,sub_eq_zero] at f
  · intro b _ e; rw [Matrix.mul_assoc,k b e,Matrix.mul_zero]
  · simp
