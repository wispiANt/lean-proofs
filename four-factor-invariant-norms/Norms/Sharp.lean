module

public import Norms.Trace
public import Norms.Signed

@[expose] public section

open Matrix Finset Zhang
open scoped MatrixOrder ComplexOrder
namespace Recht.Two
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {d m K : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] [RCLike K]
variable {X Y P Q R : Mat d K} {k : ℕ}
variable {n : ℕ} {A : Fin n → Mat d K}

/-- Evaluate the trace test for k copies of the same extremal block. -/
lemma sharp_test (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (q : Proj Q) (t : tr Q = k) (s : S A = (2:ℝ) • (1 : Mat d K) - Q)
    (v : ∀ i, A i * A i = (2 - avg n) • A i) :
    negative (th hn ha) k = ky (bh ha) k / 4 ∧ ky (bh ha) k = 4 * k := by
  have sq : S A * Q = Q := by rw [s,sub_mul,smul_mul_assoc,Matrix.one_mul,q.sq,two_smul]; abel
  have y : B A * Q = Q := by rw [B,Matrix.mul_assoc,sq,sq]
  have e : T A * Q = -Q := by
    have a : ∑ i, A i * A i = (2 - avg n) • S A := by simp only [v,← smul_sum,S]
    rw [T,F₂_eq,a,smul_mul_assoc,sub_mul,y,smul_mul_assoc,sq]
    rw [show Q - (2 - avg n) • Q = rate₂ n • -Q by
      rw [rate₂,sub_smul,sub_smul,one_smul,two_smul,smul_neg]; abel,inv_smul_smul₀ (rate_pos hn).ne']
  have l := neg_bound (th hn ha) hk q.pos q.le t.le
  rw [cyc,e,show tr (-Q) = -tr Q by simp [tr],t,neg_neg] at l
  obtain ⟨P,p,u,w⟩ := positive_attain (b_pos ha) hk
  have b : B A = (4:ℝ) • (1 : Mat d K) - (3:ℝ) • Q := by
    rw [B,s,sub_mul,mul_sub,mul_sub,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,
      Matrix.one_mul,Matrix.one_mul,mul_smul_comm,Matrix.mul_one,q.sq]
    module
  have ub : ky (bh ha) k ≤ 4 * k := by
    rw [← w,b,mul_sub,mul_smul_comm,mul_smul_comm,Matrix.mul_one,tr_sub,tr_smul,tr_smul,u]
    linarith only [tr_prod p.pos q.pos]
  have g := negative_kyFan hn ha k
  constructor <;> linarith only [ub,l,g]

lemma example_of_projection (hn : 2 ≤ n) (hk : k ≤ Fintype.card d)
    (q : Proj Q) (t : tr Q = k) (E : Fin n → Mat d K)
    (p : ∀ i, Proj (E i)) (u : ∑ i, E i = 1) (v : ∀ i, E i * Q * E i = avg n • E i) :
    ∃ A : Fin n → Mat d K, ∃ ha : ∀ i, 0 ≤ A i,
      negative (th hn ha) k = ky (bh ha) k / 4 ∧ ky (bh ha) k = 4 * k := by
  let r := Real.sqrt 2
  let H := r • (1 : Mat d K) + (1-r) • Q
  have a : Hᴴ = H := by simp [H,q.adj]
  have b : H * H = (2:ℝ) • (1 : Mat d K) - Q := by
    have z : r*r = 2 := by rw [← sq]; exact Real.sq_sqrt (by norm_num)
    simp only [H,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,Matrix.one_mul,Matrix.mul_one,
      q.sq]
    match_scalars <;> nlinarith only [z]
  let A := fun i => H * E i * H
  have ha (i) : 0 ≤ A i := by
    simpa only [a] using ((p i).pos.posSemidef.conjTranspose_mul_mul_same H).nonneg
  refine ⟨A,ha,sharp_test hn ha hk q t ?_ ?_⟩
  · unfold S A
    rw [← sum_mul,← mul_sum,u,Matrix.mul_one,b]
  · intro i
    have e : E i * (H * H) * E i = (2 - avg n) • E i := by
      rw [b,mul_sub,mul_smul_comm,Matrix.mul_one,sub_mul,smul_mul_assoc,(p i).sq,v,sub_smul]
    unfold A
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ H H,Matrix.mul_assoc H (E i),
      Matrix.mul_assoc H _ (E i),e,mul_smul_comm,smul_mul_assoc]

def uniform (n k : ℕ) (K : Type*) [RCLike K] : Mat (Fin n × Fin k) K :=
  Matrix.of fun i j => if i.2 = j.2 then (avg n : K) else 0

/-- Sharpness, already in the least possible dimension, for every n and k. -/
theorem negative_sharp (K : Type*) [RCLike K] (hn : 2 ≤ n) (k : ℕ) :
    ∃ A : Fin n → Mat (Fin n × Fin k) K, ∃ ha : ∀ i, 0 ≤ A i,
      negative (th hn ha) k = ky (bh ha) k / 4 ∧ ky (bh ha) k = 4 * k := by
  have a : (n:ℝ) * avg n = 1 := mul_inv_cancel₀ (by exact_mod_cast (by omega : n ≠ 0))
  have b : (n:K) * (avg n : K) = 1 := by
    simpa using congrArg (RCLike.ofReal (K := K)) a
  apply example_of_projection hn _ (Q := uniform n k K) _ _ (coord (Fin k) K) _ coord_sum
  · intro i
    ext ⟨j,x⟩ ⟨l,y⟩
    rw [coord,mul_diagonal,diagonal_mul,Matrix.smul_apply,diagonal_apply]
    simp [uniform,RCLike.real_smul_eq_coe_mul]
    split_ifs <;> simp_all
  · simp only [Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_left k (by omega)
  · constructor
    · ext ⟨j,x⟩ ⟨l,y⟩; by_cases e : x = y <;> simp [uniform,e,Ne.symm]
    · ext ⟨j,x⟩ ⟨l,y⟩
      simp [mul_apply,uniform,Fintype.sum_prod_type,ite_mul,mul_ite]
      by_cases e : x = y <;> simp [e,← mul_assoc,b]
  · simp [tr,trace,uniform]
    rw [mul_right_comm,a,one_mul]
  · intro i
    exact ⟨by simp [coord,diagonal_conjTranspose],by rw [coord_mul,ite_eq_left rfl]⟩
