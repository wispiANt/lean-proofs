module

public import UI4.Comparison
public import Norms.Pair

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace UI4
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ} {d m K : Type*} [Fintype d] [DecidableEq d]
  [Fintype m] [DecidableEq m] [RCLike K]
variable {A : Fin n → Mat d K}

/-- Normalized distinct-label multiplier before the outer two square roots. -/
def multiplier (E : Fin n → Mat m K) (X Y Z : Mat m K) :=
  (rate n)⁻¹ • ∑ j, ∑ k, ∑ i, ∑ l,
    if k ≠ j ∧ i ≠ j ∧ i ≠ k ∧ l ≠ j ∧ l ≠ k ∧ l ≠ i then
      E i * X * E j * Y * E k * Z * E l else 0

omit [DecidableEq m] [DecidableEq d] in
theorem compress_multiplier (D : Matrix m d K) (E : Fin n → Mat m K)
    (e : ∀ i, Dᴴ * E i * D = A i) :
    Dᴴ * multiplier E (D*Dᴴ) (D*Dᴴ) (D*Dᴴ) * D = scaled A := by
  simp only [multiplier,scaled,F₄,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_sum,Matrix.sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  split
  · rw [← e i,← e j,← e k,← e l]
    simp only [Matrix.mul_assoc]
  · simp

omit [DecidableEq m] in
/-- A signed test in the original space is a pair of positive weights on
the dilation. Their sum is bounded by the dilated matrix, even at rank loss. -/
theorem lift_tests (D : Matrix m d K) {P Q : Mat d K}
    (p : Proj P) (q : Proj Q) (o : P * Q = 0) :
    0 ≤ Two.liftM D P ∧ 0 ≤ Two.liftM D Q ∧ Two.liftM D P + Two.liftM D Q ≤ D*Dᴴ := by
  refine ⟨(p.pos.posSemidef.mul_mul_conjTranspose_same D).nonneg,
    (q.pos.posSemidef.mul_mul_conjTranspose_same D).nonneg,?_⟩
  apply sub_nonneg.mp
  simpa only [Two.liftM,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_one] using ((p.join q o).compl.pos.posSemidef.mul_mul_conjTranspose_same D).nonneg

lemma trace_lift (D : Matrix m d K) (P : Mat d K) (Y : Mat m K) :
    tr (Two.liftM D P * Y) = tr (P * (Dᴴ * Y * D)) := by
  simp only [Two.liftM,Matrix.mul_assoc]
  rw [rot D]
  simp only [Matrix.mul_assoc]

/-- Rectangular formulation of the remaining analytic estimate. -/
def TraceGoal (n : ℕ) (d K : Type*) [Fintype d] [DecidableEq d] [RCLike K] :=
  ∀ (D : Matrix (Fin n × d) d K) (P Q : Mat d K) (k : ℕ),
    Proj P → Proj Q → P*Q = 0 → tr P + tr Q = k → k ≤ Fintype.card d →
    let X := D*Dᴴ
    tr ((Two.liftM D P - Two.liftM D Q) * multiplier (coord d K) X X X) ≤
      ky (show ((Dᴴ*D)^4).IsHermitian by
        change (((Dᴴ*D)^4)ᴴ) = _
        simp) k

theorem ky_of_trace (h : TraceGoal n d K) (ha : ∀ i, 0 ≤ A i) (k : ℕ) :
    ky (scaledHerm ha) k ≤ ky (fourthHerm ha) k := by
  suffices ∀ j, j ≤ Fintype.card d →
      ky (scaledHerm ha) j ≤ ky (fourthHerm ha) j by
    simpa only [ky,fan,min_assoc,min_self] using this _ (min_le_right k (Fintype.card d))
  intro j hj
  obtain ⟨P,Q,p,q,o,t,u,_⟩ := select (scaledHerm ha) hj
  have b := h (colMap A) P Q j p q o t hj
  dsimp only at b
  rw [Matrix.sub_mul,tr_sub,trace_lift,trace_lift,
    compress_multiplier _ _ (col_coord ha)] at b
  rw [u]
  simpa only [ky,col_gram ha] using b

theorem norm_of_trace (hn : 4 ≤ n) (h : TraceGoal n d K) (ha : ∀ i, 0 ≤ A i)
    (N : Seminorm K (Mat d K))
    (hN : ∀ U V : unitaryGroup d K, ∀ X, N (U.val * X * V.val) = N X) :
    N (withoutReplacement A) ≤ N (withReplacement A) :=
  norm_of_ky hn ha (ky_of_trace h ha) N hN

end
end UI4
