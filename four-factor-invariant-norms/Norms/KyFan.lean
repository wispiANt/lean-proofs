module

public import Norms.Pair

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

lemma loss (hn : 2 ≤ n) (A : Fin n → Mat d K) (Q : Mat d K) :
    tr (Q*T A) = tr (Q*B A) - cost (rate₂ n) (Z A) Q 1 := by
  simp only [variance hn,mul_sub,tr_sub,mul_smul_comm,tr_smul,mul_sum,tr_sum,
    cost,Matrix.mul_one,Matrix.mul_assoc]

lemma split_cost (A : Fin n → Mat d K) (Q P : Mat d K) :
    cost (rate₂ n) (Z A) Q (1-P) =
    cost (rate₂ n) (Z A) Q 1 - cost (rate₂ n) (Z A) P Q := by
  have e (i) : tr (Q * Z A i * P * Z A i) = tr (P * Z A i * Q * Z A i) := by
    rw [Matrix.mul_assoc _ P,cyc,← Matrix.mul_assoc]
  simp only [cost,mul_sub,sub_mul,tr_sub,e,sum_sub_distrib]

lemma cost_nn (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P) (q : Proj Q) :
    0 ≤ cost (rate₂ n) (Z A) P Q := by
  refine mul_nonneg (inv_nonneg.mpr (rate_pos hn).le) (sum_nonneg fun i _ => ?_)
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (Z A i)]
  apply tr_prod p.pos
  simpa only [z_adj ha] using (q.pos.posSemidef.conjTranspose_mul_mul_same (Z A i)).nonneg

lemma common_iff (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P) :
    tr (P*T A) = tr (P*B A) ↔ ∀ i, A i * P = avg n • (S A * P) := by
  have e (i) : tr (P * Z A i * 1 * Z A i) = tr ((Z A i * P)ᴴ * (Z A i * P)) := by
    rw [Matrix.mul_one,conjTranspose_mul,p.adj,z_adj ha,← Matrix.mul_assoc,cyc _ P,
      ← Matrix.mul_assoc,← Matrix.mul_assoc,p.sq]
  rw [loss hn,sub_eq_self,cost,mul_eq_zero]
  simp only [e,inv_eq_zero,(rate_pos hn).ne',false_or]
  constructor
  · intro t i
    have f := gram_zero ((sum_eq_zero_iff_of_nonneg (fun j _ => gram_nn (Z A j * P))).mp t i
      (mem_univ i))
    rwa [Z,sub_mul,smul_mul_assoc,sub_eq_zero] at f
  · intro f
    simp [Z,sub_mul,f,tr]

lemma kill (ha : ∀ i, 0 ≤ A i) (h : S A * P = 0) (i) : A i * P = 0 := by
  have a := col_gram ha
  have e : colMap A * P = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (colMap A)ᴴ,a,h,Matrix.mul_zero]
  rw [← col_coord ha,Matrix.mul_assoc,e,Matrix.mul_zero]

lemma Proj.join (p : Proj P) (q : Proj Q) (e : P * Q = 0) : Proj (P+Q) := by
  have f : Q * P = 0 := by simpa [p.adj,q.adj] using congrArg conjTranspose e
  exact ⟨by simp [p.adj,q.adj],by simp [add_mul,mul_add,e,f,p.sq,q.sq]⟩

/-- The signed estimate with a trace test in the orthogonal complement. -/
theorem signed_test (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (p : Proj P) (q : Proj Q) :
    ∃ C : Mat d K, 0 ≤ C ∧ C ≤ 1-P ∧ tr C ≤ tr Q ∧
      tr (P*T A) - tr (Q*T A) ≤ tr (P*B A) + tr (C*B A) / 4 := by
  obtain ⟨C,a,b,t,l,_⟩ := (shifts hn).estimate _ (col_shift ha) (col_gram ha) q p.compl
  rw [split_cost] at l
  refine ⟨C,a,b,t,?_⟩
  rw [loss hn,loss hn]
  have h := cost_nn hn ha p q.compl
  rw [split_cost] at h
  have symm : cost (rate₂ n) (Z A) Q P = cost (rate₂ n) (Z A) P Q := by
    unfold cost; congr 1; refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc _ P,cyc,← Matrix.mul_assoc]
  rw [symm] at h
  unfold B
  linarith only [h,l]

/-- A maximizing rank-k trace test for S² on which all inputs have equal action.
This variational definition allows arbitrary choices inside a repeated eigenspace. -/
def TopCommon (ha : ∀ i, 0 ≤ A i) (k : ℕ) :=
  ∃ P : Mat d K, Proj P ∧ tr P = k ∧ tr (P*B A) = ky (bh ha) k ∧
    ∀ i, A i * P = avg n • (S A * P)

theorem comparison (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (hk : k ≤ Fintype.card d) :
    ky (th hn ha) k ≤ ky (bh ha) k ∧
    (ky (th hn ha) k = ky (bh ha) k ↔ TopCommon ha k) := by
  obtain ⟨P,Q,p,q,o,t,u,v⟩ := select (th hn ha) hk
  obtain ⟨C,a,b,r,l⟩ := signed_test hn ha p q
  have g := ky_bound (bh ha) hk (add_nonneg a p.pos)
    (le_sub_iff_add_le.mp b)
    (by rw [tr_add]; linarith only [t,r])
  rw [add_mul,tr_add] at g
  have j := tr_prod a (b_pos ha)
  refine ⟨by linarith only [g,j,l,u],fun eq => ?_,?_⟩
  · have h := ky_bound (bh ha) hk (p.join q o).pos (p.join q o).le (by rw [tr_add,t])
    rw [add_mul,tr_add] at h
    have e : tr (Q * B A) = 0 := by linarith only [g,l,j,u,eq,h,tr_prod q.pos (b_pos ha)]
    have y : S A * Q = 0 := by
      apply gram_zero
      rw [conjTranspose_mul,q.adj,sHerm ha,← Matrix.mul_assoc,cyc _ Q,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,q.sq,Matrix.mul_assoc]
      exact e
    have z := (common_iff hn ha q).mpr fun i => by rw [kill ha y,y,smul_zero]
    have w := v (by rw [z,e])
    refine ⟨P,p,by linarith only [t,w],by linarith only [g,l,j,u,eq],(common_iff hn ha p).mp ?_⟩
    linarith only [g,l,j,u,eq,e,z]
  · rintro ⟨M,m,mt,mb,mz⟩
    have h := ky_bound (th hn ha) hk m.pos m.le mt.le
    rw [(common_iff hn ha m).mpr mz,mb] at h
    linarith only [g,j,l,u,h]

theorem kyFan (hn : 2 ≤ n) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    ky (th hn ha) k ≤ ky (bh ha) k := by
  simpa only [ky,fan,min_assoc,min_self] using
    (comparison hn ha (min_le_right k (Fintype.card d))).1
