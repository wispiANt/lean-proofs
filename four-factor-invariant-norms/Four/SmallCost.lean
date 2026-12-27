module

public import Four.SmallSlot

@[expose] public section

open Matrix Finset Zhang Recht Recht.Two Recht.Three
open scoped MatrixOrder ComplexOrder
namespace UI4.Small
noncomputable section
set_option maxHeartbeats 1800000
variable {d m : Type*} [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
variable {P Q E X : Mat d ℂ}

lemma estimate (U : unitaryGroup d ℂ) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (p : Proj E) : ∃ c : Clip (spec U x) 1,
      cost (spec U x) E c.L c.H ≤ 20 * (tr E + ∑ i, max (x i ^ 4 - 1) 0) := by
  obtain ⟨c,l,h⟩ := make_clip U x hx (show (0:ℝ) ≤ 1 from zero_le_one)
  let w := fun j => RCLike.re ((U.valᴴ * E * U.val) j j)
  have wn (j) : 0 ≤ w j :=
    (RCLike.nonneg_iff.mp ((p.pos.posSemidef.conjTranspose_mul_mul_same U.val).diag_nonneg
      (i := j))).1
  have wu (j) : w j ≤ 1 := by
    have u : U.valᴴ * U.val = 1 := U.property.1
    have g := (RCLike.nonneg_iff.mp ((p.compl.pos.posSemidef.conjTranspose_mul_mul_same
      U.val).diag_nonneg (i := j))).1
    simpa [w,mul_sub,sub_mul,u] using g
  have sw : ∑ j, w j = tr E := by
    have e := tr_test E U (fun _ => 1)
    rw [spec_const,one_smul,Matrix.mul_one] at e
    simpa only [mul_one] using e.symm
  have b := sum_le_sum (s := univ) fun j _ => (weight_bound (hx j) (wn j) (wu j)).1
  rw [← mul_sum,sum_add_distrib,sw] at b
  refine ⟨c,le_trans (le_of_eq ?_) b⟩
  rw [l,h]
  simp only [cost,pow_succ,pow_zero,Matrix.one_mul,spec_mul,Matrix.mul_add,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.sub_mul,tr_sub,tr_add,tr_smul,tr_spec,tr_test]
  simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold weight w high low
  ring

lemma normalized (C : Matrix m d ℂ) (U : unitaryGroup d ℂ) (x : d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (e : Cᴴ*C = spec U x)
    (p : Proj P) (q : Proj Q) (o : P*Q = 0) :
    ∃ a : Slot m ℂ 1, a.X = C*Cᴴ ∧ a.u = Two.liftM C P ∧ a.v = Two.liftM C Q ∧
      bill a ≤ 20 * (tr (P+Q) + ∑ i, max (x i ^ 4 - 1) 0) := by
  obtain ⟨c,r⟩ := estimate U x hx (p.join q o)
  obtain ⟨a,XA,UA,VA,b⟩ := construct C e c p q o
  exact ⟨a,XA,UA,VA,b.trans r⟩

end
end UI4.Small
