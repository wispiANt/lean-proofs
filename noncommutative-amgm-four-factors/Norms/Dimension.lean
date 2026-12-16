module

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

/-- Coordinates of the n copies of the negative space. The change from Xᵢ
to Vᵢ orthogonalizes them without choosing a basis of Q. -/
lemma Model.copies (m : Model A Q) (ha : ∀ i, 0 ≤ A i) {J : Mat d K}
    (j : S A * Q * J = Q) :
    ∃ V : Fin n → Mat d K, (∀ i, V i * Q = V i) ∧
      (∀ i l, (V i)ᴴ * V l = if i = l then (2 * avg n) • Q else 0) ∧
      ∀ i, V i = A i * Q * J * Q + ((Real.sqrt 2 - 1) * avg n) • Q := by
  let X := fun i => A i * Q * J * Q
  have q := m.proj
  have x (i) : Q * X i = avg n • Q := by
    have h := m.mean i
    rw [Z,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc,sub_eq_zero] at h
    unfold X
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,h,smul_mul_assoc,
      smul_mul_assoc,Matrix.mul_assoc Q,Matrix.mul_assoc Q,j,q.sq,q.sq]
  have y (i) : (X i)ᴴ * Q = avg n • Q := by
    simpa [q.adj] using congrArg conjTranspose (x i)
  have e (i l) : A i * X l = (2 * δ i l - avg n) • (A i * Q) := by
    have h := m.action i l
    rw [Z,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc,sub_eq_iff_eq_add,← add_smul,
      show 2 * (δ i l-avg n) + avg n = 2 * δ i l - avg n by ring] at h
    unfold X
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,h,smul_mul_assoc,
      smul_mul_assoc,Matrix.mul_assoc (A i),Matrix.mul_assoc (A i),j,Matrix.mul_assoc,q.sq]
  have g (i l) : (X i)ᴴ * X l = (2 * δ i l - avg n) • (avg n • Q) := by
    rw [← y i]
    have a : (X i)ᴴ = Q * Jᴴ * Q * A i := by
      simp [X,q.adj,herm (ha i),Matrix.mul_assoc]
    rw [a,Matrix.mul_assoc _ (A i),e,mul_smul_comm,Matrix.mul_assoc _ (A i)]
  let b := (Real.sqrt 2-1)*avg n
  have z : b * avg n + b * avg n + b*b = avg n * avg n := by
    unfold b
    linear_combination (avg n)^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨fun i => X i + b • Q,fun i => ?_,fun i l => ?_,fun i => rfl⟩
  · simp [X,add_mul,Matrix.mul_assoc,q.sq]
  · simp only [conjTranspose_add,conjTranspose_smul,star_trivial,q.adj,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,g,x,y,q.sq,smul_smul,← add_smul]
    split
    · subst l
      rw [δ,ite_eq_left rfl]
      congr 1
      linarith only [z]
    · rename_i ne
      rw [δ,ite_eq_right ne]
      rw [show (2 * (0:ℝ) - avg n) * avg n + b * avg n + (b * avg n + b*b) = 0 by
        linarith only [z],zero_smul]

lemma count_copies (V : Fin n → Mat d K) (a : ℝ) (p : 0 < a)
    (v : ∀ i, V i * Q = V i)
    (g : ∀ i j, (V i)ᴴ * V j = if i = j then a • Q else 0) :
    (n:ℝ) * tr Q ≤ Fintype.card d := by
  let P := fun i => a⁻¹ • (V i * (V i)ᴴ)
  have e (i j) : P i * P j = if i = j then P i else 0 := by
    unfold P
    rw [smul_mul_assoc,mul_smul_comm,← Matrix.mul_assoc,Matrix.mul_assoc _ (V i)ᴴ,g]
    split
    · subst j
      rw [mul_smul_comm,v,smul_mul_assoc,inv_smul_smul₀ p.ne']
    · simp
  have h : Proj (∑ i, P i) := by
    constructor
    · simp [P,conjTranspose_sum]
    · simp [sum_mul,mul_sum,e]
  have t (i) : tr (P i) = tr Q := by
    unfold P
    rw [tr_smul,cyc,g,ite_eq_left rfl,tr_smul,inv_mul_cancel_left₀ p.ne']
  have u := tr_mono h.le
  rw [tr_sum] at u
  simp only [t,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
  simpa [tr] using u

theorem negative_dimension (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (ne : S A ≠ 0)
    (hk : k ≤ Fintype.card d) (kp : 1 ≤ k)
    (eq : negative (th hn ha) k = ky (bh ha) k / 4) : n * k ≤ Fintype.card d := by
  obtain ⟨Q,m,t,⟨J,j⟩,_⟩ := (negative_eq_iff hn ha ne hk kp).mp eq
  obtain ⟨V,v,g,_⟩ := m.copies ha j
  have a : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h := count_copies V _ (mul_pos two_pos (inv_pos.mpr a)) v g
  rw [t] at h
  exact_mod_cast h
