module

public import Zhang.Numerals
public import Norms.KyFan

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

lemma neg_test (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (q : Proj Q) (t : tr Q ≤ k) :
    -tr (Q*T A) ≤ ky (bh ha) k / 4 ∧
    (-tr (Q*T A) = ky (bh ha) k / 4 → S A * Q = Q * S A ∧
      ∀ i, colMap A * Z A i * Q = (2:ℝ) • (shift d K i * colMap A * S A * Q)) := by
  have p : Proj (1 : Mat d K) := ⟨by simp,by simp⟩
  obtain ⟨C,a,b,u,l,e⟩ := (shifts hn).estimate _ (col_shift ha) (col_gram ha) q p
  have g := ky_bound (bh ha) hk a b (u.trans t)
  rw [loss hn,neg_sub]
  change cost _ _ _ _ - tr (Q * B A) ≤ tr (C * B A) / 4 at l
  refine ⟨by linarith only [l,g],fun eq => ?_⟩
  simpa only [Matrix.mul_one] using e (show cost _ _ _ _ - tr (Q * B A) = tr (C * B A) / 4 by
    linarith only [eq,l,g])

theorem negative_kyFan (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    negative (th hn ha) k ≤ ky (bh ha) k / 4 := by
  have hk := min_le_right k (Fintype.card d)
  obtain ⟨Q,q,t,e,_⟩ := select_neg (th hn ha) hk
  have g := (neg_test hn ha hk q t).1
  rw [← e] at g
  simpa only [negative,ky,fan,min_assoc,min_self] using g

def δ (j i : Fin n) : ℝ := if j = i then 1 else 0

/-- Simultaneous block equations in the unnormalized coordinates Q and Aᵢ Q.
On an eigenvector x in Q with Sx=αx the columns Aᵢ x span one block. -/
structure Model (A : Fin n → Mat d K) (Q : Mat d K) : Prop where
  proj : Proj Q
  reduce : S A * Q = Q * S A
  mean : ∀ i, Q * Z A i * Q = 0
  action : ∀ j i, A j * Z A i * Q = (2 * (δ j i - avg n)) • (A j * S A * Q)

lemma Model.endpoint (m : Model A Q) (hn : 2 ≤ n) : T A * Q = -(B A * Q) := by
  have e (i) : A i * A i * Q = (2 - avg n) • (A i * S A * Q) := by
    have h := m.action i i
    simp only [Z,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc,δ,ite_true,sub_eq_iff_eq_add] at h
    rw [h,← add_smul,show 2 * 1 - 2 * avg n + avg n = 2 - avg n by ring]
  have a : (∑ i, A i * A i) * Q = (2 - avg n) • (B A * Q) := by
    rw [sum_mul]; simp only [e,← smul_sum,← sum_mul]
    rfl
  rw [T,F₂_eq,smul_mul_assoc,sub_mul,a]
  rw [show B A * Q - (2 - avg n) • (B A * Q) = rate₂ n • -(B A * Q) by
    rw [rate₂,sub_smul,sub_smul,one_smul,two_smul,smul_neg]; abel]
  rw [inv_smul_smul₀ (rate_pos hn).ne']

lemma centered_orth (ha : ∀ i, 0 ≤ A i) (q : Proj Q) (s : S A * Q = Q * S A)
    (i : Fin n) (e : S A * Z A i * Q = (2:ℝ) • (Z A i * S A * Q)) :
    Q * Z A i * Q = 0 := by
  let J := Q * Z A i * Q
  have j : Jᴴ = J := by simp [J,q.adj,z_adj ha,Matrix.mul_assoc]
  have a : S A * J = (2:ℝ) • (J * S A) := by
    unfold J
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s,Matrix.mul_assoc,Matrix.mul_assoc Q,
      ← Matrix.mul_assoc (S A),e,mul_smul_comm]
    simp only [Matrix.mul_assoc,s]
  have b : J * S A = (2:ℝ) • (S A * J) := by
    simpa [j,sHerm ha] using congrArg conjTranspose a
  have z : S A * J = 0 := by
    rw [b,smul_smul,show (2:ℝ)*2 = 4 by norm_num] at a
    have h : (3:ℝ) • (S A * J) = 0 := by
      rw [show (3:ℝ) = 4-1 by norm_num,sub_smul,one_smul,← a,sub_self]
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have u : Q * J = J := by unfold J; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,q.sq]
  have v : Z A i * J = 0 := by rw [Z,sub_mul,smul_mul_assoc,z,kill ha z,smul_zero,sub_zero]
  change J = 0
  apply conjTranspose_mul_self_eq_zero.mp
  rw [j,show J * J = Q * Z A i * Q * J from rfl,Matrix.mul_assoc,u,Matrix.mul_assoc,v,
    Matrix.mul_zero]

lemma model_of_eq (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d)
    (q : Proj Q) (t : tr Q ≤ k) (eq : -tr (Q*T A) = ky (bh ha) k / 4) :
    Model A Q := by
  obtain ⟨s,e⟩ := (neg_test hn ha hk q t).2 eq
  refine ⟨q,s,fun i => centered_orth ha q s i ?_,fun j i => ?_⟩
  · have h := congrArg (fun M => (colMap A)ᴴ * M) (e i)
    simp only [← Matrix.mul_assoc,Matrix.mul_smul,col_gram ha,col_shift ha] at h
    exact h
  · have f : coord d K j * shift d K i = (δ j i - avg n) • coord d K j := by
      rw [shift,mul_sub,coord_mul,mul_smul_comm,Matrix.mul_one,sub_smul,δ]
      split <;> simp
    have h := congrArg (fun M => (colMap A)ᴴ * coord d K j * M) (e i)
    simp only [← Matrix.mul_assoc,Matrix.mul_smul,col_coord ha] at h
    rw [Matrix.mul_assoc _ (coord d K j) (shift d K i),f,Matrix.mul_smul,
      Matrix.smul_mul,col_coord ha,Matrix.smul_mul,Matrix.smul_mul,smul_smul] at h
    exact h

lemma ky_pos (ha : ∀ i, 0 ≤ A i) (ne : S A ≠ 0) (hk : k ≤ Fintype.card d) (kp : 1 ≤ k) :
    0 < ky (bh ha) k := by
  by_contra! h
  have l (i : d) : (bh ha).eigenvalues i ≤ 0 := by
    have a := cut_proj (bh ha) {i}
    have t := ky_bound (bh ha) hk a.pos a.le (by rw [cut_tr,card_singleton]; exact_mod_cast kp)
    rw [cut_score,sum_singleton] at t
    exact t.trans h
  have e : tr (B A) ≤ 0 := by
    conv_lhs => rw [spectral (bh ha),tr_spec]
    exact sum_nonpos fun i _ => l i
  apply ne
  apply gram_zero
  rw [sHerm ha]
  exact le_antisymm e (tr_nn (b_pos ha))

lemma Model.score (m : Model A Q) (hn : 2 ≤ n) :
    -tr (Q * T A) = tr (Q * B A) := by
  rw [cyc,m.endpoint hn,cyc Q (B A)]
  simp [tr]

lemma Model.full (m : Model A Q) (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (ne : S A ≠ 0)
    (hk : k ≤ Fintype.card d) (kp : 1 ≤ k) (t : tr Q ≤ k)
    (eq : -tr (Q*T A) = ky (bh ha) k / 4) : tr Q = k := by
  obtain ⟨C,a,b,u,l,_⟩ := (shifts hn).estimate _ (col_shift ha) (col_gram ha)
    m.proj m.proj.compl
  rw [split_cost] at l
  have z : cost (rate₂ n) (Z A) Q Q = 0 := by simp [cost,m.mean,tr]
  rw [z,sub_zero] at l
  have v : ky (bh ha) k ≤ tr (C * B A) := by
    rw [loss hn] at eq
    unfold B at eq ⊢
    linarith only [eq,l]
  apply le_antisymm t
  by_contra! h
  have tq := tr_nn m.proj.pos
  let r := min 1 (((k:ℝ) - tr Q)/(tr Q + 1))
  have rp : 0 < r := lt_min one_pos (div_pos (sub_pos.mpr h) (by linarith))
  have rl : r ≤ 1 := min_le_left _ _
  have rt : r * (tr Q + 1) ≤ (k:ℝ) - tr Q :=
    (le_div_iff₀ (by linarith : 0 < tr Q + 1)).mp (min_le_right _ _)
  have b' : C + r • Q ≤ 1 := by
    have w := scalePos (sub_nonneg.mpr rl) m.proj.pos
    rw [sub_smul,one_smul,sub_nonneg] at w
    exact (add_le_add le_rfl w).trans (le_sub_iff_add_le.mp b)
  have s := ky_bound (bh ha) hk (add_nonneg a (scalePos rp.le m.proj.pos)) b'
    (by rw [tr_add,tr_smul]; linarith only [u,rt,rp])
  rw [add_mul,smul_mul_assoc,tr_add,tr_smul] at s
  rw [m.score hn] at eq
  have y : 0 < tr (Q*B A) := eq.symm ▸ (by have := ky_pos ha ne hk kp; positivity)
  linarith only [s,v,mul_pos rp y]

open scoped AMGMNumerals in
/-- The spectral cutoff is expressed by the top sum, so no choice of order
among tied blocks is needed. J inverts S on Q. -/
def Blocks (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ Q : Mat d K, Model A Q ∧ tr Q = k ∧ (∃ J : Mat d K, S A * Q * J = Q) ∧
    4 * tr (Q * B A) = ky (bh ha) k

theorem negative_eq_iff (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (ne : S A ≠ 0)
    (hk : k ≤ Fintype.card d) (kp : 1 ≤ k) :
    negative (th hn ha) k = ky (bh ha) k / 4 ↔ Blocks ha k := by
  constructor
  · intro eq
    obtain ⟨Q,q,t,u,J,j⟩ := select_neg (th hn ha) hk
    rw [u] at eq
    have m := model_of_eq hn ha hk q t eq
    refine ⟨Q,m,m.full hn ha ne hk kp t eq,⟨-(S A * J),?_⟩,?_⟩
    · rw [m.endpoint hn,neg_mul,B,Matrix.mul_assoc (S A) (S A) Q,m.reduce] at j
      rw [Matrix.mul_neg,← Matrix.mul_assoc]
      simpa only [Matrix.mul_assoc] using j
    · rw [m.score hn] at eq
      linarith
  · rintro ⟨Q,m,t,_,u⟩
    have h := neg_bound (th hn ha) hk m.proj.pos m.proj.le t.le
    rw [m.score hn] at h
    exact le_antisymm (negative_kyFan hn ha k) (by linarith)
