module
public import UI3.Lift

@[expose] public section
open Matrix Finset Zhang Recht.Two
open scoped MatrixOrder ComplexOrder
namespace Recht.Three
noncomputable section
set_option maxHeartbeats 2500000
variable {d K : Type*} [Fintype d] [DecidableEq d] [RCLike K]
variable {X E : Mat d K} {k : ℕ}

lemma scalar (x w t : ℝ) (hw : 0 ≤ w) :
    w*(x*x*x) + 2*t*(w*(x*low t x)) + t*(w*(low t x*low t x)) +
    ((x*(high t x*high t x)-w*(x*(high t x*high t x))) +
    t*(x*high t x-w*(x*high t x)) + t*(high t x*high t x-w*(high t x*high t x)) +
    2*t^2*(high t x-w*high t x)) ≤
    t^3*w + max (x^3-t^3) 0 := by
  unfold high low
  rcases le_total x t with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    have a := mul_nonneg (mul_nonneg hw (sq_nonneg x)) (sub_nonneg.mpr h)
    linarith only [a,le_max_right (x^3-t^3) (0:ℝ)]
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    linarith only [le_max_left (x^3-t^3) (0:ℝ)]

lemma cutoff_spec (U : unitaryGroup d K) (x : d → ℝ) (hx : ∀ i, 0 ≤ x i)
    (p : Proj E) (et : tr E = k) (hk : k ≤ Fintype.card d) (kp : 0 < k) :
    ∃ (t : ℝ) (c : Clip (spec U x) t), 0 ≤ t ∧
      bill (spec U x) E c.L c.H t ≤ fan (fun i => x i ^ 3) k := by
  let y := fun i => x i ^ 3
  let I := tops y hk
  have sz : I.card = k := size y hk
  obtain ⟨i,hi,lo⟩ := exists_min_image I y (card_pos.mp (sz.symm ▸ kp))
  let t := x i
  have ht : 0 ≤ t := hx i
  obtain ⟨c,l,h⟩ := make_clip U x hx ht
  refine ⟨t,c,ht,?_⟩
  let w := fun j => RCLike.re ((U.valᴴ * E * U.val) j j)
  have wn (j) : 0 ≤ w j :=
    (RCLike.nonneg_iff.mp ((p.pos.posSemidef.conjTranspose_mul_mul_same U.val).diag_nonneg
      (i := j))).1
  have sw : ∑ j, w j = k := by
    have e := tr_test E U (fun _ => 1)
    rw [spec_const,one_smul,Matrix.mul_one,et] at e
    simpa only [mul_one] using e.symm
  have r : ∑ j, max (y j - t^3) 0 = (∑ j ∈ I, y j) - k*t^3 := by
    rw [← sum_subset (subset_univ I) (fun j _ hj => max_eq_right
      (sub_nonpos.mpr (best y hk i hi j hj)))]
    rw [sum_congr rfl (fun j hj => max_eq_left (sub_nonneg.mpr (lo j hj))),
      sum_sub_distrib,sum_const,sz,nsmul_eq_mul]
  have b := sum_le_sum (s := univ) fun j _ => scalar (x j) (w j) t (wn j)
  rw [sum_add_distrib (f := fun j => t^3*w j) (g := fun j => max (x j^3-t^3) 0)] at b
  rw [← mul_sum,sw] at b
  change _ ≤ t^3*(k:ℝ) + ∑ j, max (y j - t^3) 0 at b
  rw [r,show t^3*(k:ℝ) + ((∑ j ∈ I, y j) - k*t^3) = ∑ j ∈ I, y j by ring] at b
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at b
  rw [fan_eq _ hk,l,h]
  simp only [bill,pow_succ,pow_zero,Matrix.one_mul,spec_mul,sub_mul,tr_sub,tr_spec,tr_test]
  exact b
