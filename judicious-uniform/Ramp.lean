module

public import LargeDone
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

open Set Real Filter Topology TwoColours
noncomputable section
namespace AllColours.Bounded
open Large

/-- Physical endpoints d = a-bc/r and a+w = a+be/r. -/
structure Data (r : ℕ) (a b d w : ℝ) extends Large.Split a b where
  rank : 4 ≤ r
  dp : 0 < d
  da : d < a
  wp : 0 < w
  endpt : a+w < 1

variable {r : ℕ} {a b d w p : ℝ}

def ramp (a w p : ℝ) := a+w/2 + ((max 0 (p-a))^2-(max 0 (p-(a+w)))^2)/(2*w)
def slope (a w p : ℝ) := (max 0 (p-a)-max 0 (p-(a+w)))/w

private lemma square_der (x p : ℝ) :
    HasDerivAt (fun v => (max 0 (v-x))^2) (2*max 0 (p-x)) p := by
  have h (y : ℝ) (hy : y ≠ x) :
      HasDerivAt (fun v => (max 0 (v-x))^2) (2*max 0 (y-x)) y := by
    rcases hy.lt_or_gt with h|h
    · rw [max_eq_left (sub_nonpos.mpr h.le),mul_zero]
      refine (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h] with v hv
      simp [max_eq_left (sub_nonpos.mpr (le_of_lt hv))]
    · rw [max_eq_right (sub_nonneg.mpr h.le)]
      refine (((hasDerivAt_id' y).sub_const x).pow 2).congr_deriv
        (by simp) |>.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h] with v hv
      simp [max_eq_right (sub_nonneg.mpr (le_of_lt hv))]
  by_cases hp : p = x
  · subst p
    exact hasDerivAt_of_hasDerivAt_of_ne h (by fun_prop) (by fun_prop)
  exact h p hp

lemma ramp_der (a w p : ℝ) : HasDerivAt (ramp a w) (slope a w p) p := by
  refine ((((square_der a p).sub (square_der (a+w) p)).div_const (2*w)).const_add
    (a+w/2)).congr_deriv ?_
  unfold slope
  ring

namespace Data
variable (P : Data r a b d w)
include P

lemma left (h : p ≤ a) : ramp a w p = a+w/2 ∧ slope a w p = 0 := by
  have hw := P.wp
  simp [ramp,slope,max_eq_left (sub_nonpos.mpr h),
    max_eq_left (show p-(a+w) ≤ 0 by linarith)]

lemma middle (h : a ≤ p) (he : p ≤ a+w) :
    ramp a w p = p+(a+w-p)^2/(2*w) ∧ slope a w p = (p-a)/w := by
  have hw := P.wp
  simp only [ramp,slope,max_eq_right (sub_nonneg.mpr h),max_eq_left (sub_nonpos.mpr he),
    sub_zero,and_true]
  field_simp
  ring

lemma right (h : a+w ≤ p) : ramp a w p = p ∧ slope a w p = 1 := by
  have hw := P.wp
  simp only [ramp,slope,max_eq_right (sub_nonneg.mpr h),
    max_eq_right (show 0 ≤ p-a by linarith)]
  constructor <;> field_simp <;> ring

lemma sn (p : ℝ) : slope a w p ∈ Icc (0:ℝ) 1 := by
  rcases le_total p a with h|h
  · simp [(P.left h).2]
  rcases le_total (a+w) p with k|k
  · simp [(P.right k).2]
  rw [(P.middle h k).2]
  exact ⟨div_nonneg (sub_nonneg.mpr h) P.wp.le,(div_le_one P.wp).mpr (by linarith)⟩

lemma above (p : ℝ) : p ≤ ramp a w p := by
  have hw := P.wp
  rcases le_total p a with h|h
  · rw [(P.left h).1]; linarith
  rcases le_total (a+w) p with k|k
  · exact (P.right k).1.ge
  rw [(P.middle h k).1]
  exact le_add_of_nonneg_right (by positivity)

lemma rp (p : ℝ) : 0 < ramp a w p := by
  rcases le_total p a with h|h
  · rw [(P.left h).1]; linarith [P.wp,P.ha]
  exact P.ha.trans_le (h.trans (P.above p))

lemma hm : Monotone (ramp a w) := by
  apply monotone_of_deriv_nonneg (fun p => (ramp_der a w p).differentiableAt)
  intro p
  rw [(ramp_der a w p).deriv]
  exact (P.sn p).1

lemma shape (p : ℝ) : slope a w p * (1-p) ≤ 1-ramp a w p := by
  rcases le_total p a with h|h
  · rw [(P.left h).1,(P.left h).2]; linarith [P.wp,P.endpt]
  rcases le_total (a+w) p with k|k
  · rw [(P.right k).1,(P.right k).2,one_mul]
  rw [(P.middle h k).1,(P.middle h k).2]
  have := P.wp
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr P.endpt.le),
    sq_nonneg (a+w-p)]

end Data
end AllColours.Bounded
