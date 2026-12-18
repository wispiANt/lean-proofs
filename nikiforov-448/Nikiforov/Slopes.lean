module

public import Nikiforov.Majorant
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section
noncomputable section
open Set
namespace Nikiforov.Completion

def sec (q x y : ℝ) := if y = x then q*x^(q-1) else (y^q-x^q)/(y-x)
def U (q x y : ℝ) := x^q + y*sec q x y
def V (q x y : ℝ) := x*y*sec q x y

theorem sec_mul (q x y : ℝ) : (y-x)*sec q x y = y^q-x^q := by
  by_cases h : y=x
  · simp [h]
  rw [sec,ite_eq_right h,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

theorem sec_comm (q x y : ℝ) : sec q x y = sec q y x := by
  by_cases h : y=x
  · rw [h]
  rw [sec,sec,ite_eq_right h,ite_eq_right (Ne.symm h),← neg_div_neg_eq,neg_sub,neg_sub]

theorem U_comm (q x y : ℝ) : U q x y = U q y x := by
  rw [U,U,sec_comm q y x]
  linarith [sec_mul q x y]

theorem V_comm (q x y : ℝ) : V q x y = V q y x := by rw [V,V,sec_comm q x y,mul_comm x]

variable {q x y l : ℝ} (hq : 0 < q) (hu : q < 1)
include hq hu

theorem sec_anti (hx : 0 < x) (hy : 0 ≤ y) (hl : 0 ≤ l) (h : y ≤ l) :
    sec q x l ≤ sec q x y := by
  have hc := Real.concaveOn_rpow hq.le hu.le
  rcases h.eq_or_lt with h|h
  · rw [h]
  by_cases he : y=x
  · subst y
    rw [sec,sec,ite_eq_right h.ne',ite_eq_left rfl]
    simpa only [slope_def_field] using hc.slope_le_of_hasDerivAt hx.le hl h
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  by_cases he' : l=x
  · subst l
    rw [sec,sec,ite_eq_left rfl,ite_eq_right he,← neg_div_neg_eq,neg_sub,neg_sub]
    simpa only [slope_def_field] using hc.le_slope_of_hasDerivAt hy hx.le h
      (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))
  have hh := hc.neg.secant_mono hx.le hy hl he he' h.le
  simp only [Pi.neg_apply,neg_sub_neg] at hh
  rw [sec,sec,ite_eq_right he',ite_eq_right he]
  rw [← neg_le_neg_iff, ← neg_div, ← neg_div, neg_sub, neg_sub]
  exact hh

theorem sec_le (hl : 0 < l) (hx : 0 ≤ x) : sec q x l ≤ l^(q-1) := by
  rw [sec_comm]
  refine (sec_anti hq hu hl le_rfl hx hx).trans (le_of_eq ?_)
  rw [sec,ite_eq_right hl.ne, Real.zero_rpow hq.ne',zero_sub,zero_sub,neg_div_neg_eq,
    Real.rpow_sub_one hl.ne']

theorem weighted (hl : 0 < l) : l^(q-1) ≤ q + (1-q)/l := by
  have H := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ l⁻¹-1 by linarith [inv_pos.mpr hl])
    (sub_nonneg.mpr hu.le) (show 1-q ≤ 1 by linarith)
  rw [show 1+(l⁻¹-1) = l⁻¹ by ring, Real.inv_rpow hl.le, ← Real.rpow_neg hl.le,
    neg_sub] at H
  rw [div_eq_mul_inv]
  linarith

theorem power_tangent (hx : 0 ≤ x) : x^q ≤ 1-q+q*x := by
  have H := rpow_one_add_le_one_add_mul_self (show -1 ≤ x-1 by linarith) hq.le hu.le
  rw [show 1+(x-1) = x by ring] at H
  linarith

theorem U_min (hx : 0 < x) (hy : 0 < y) : (x+y)^q ≤ U q x y := by
  have hs := sec_anti hq hu hx hy.le (add_pos hx hy).le
    (show y ≤ x+y by linarith)
  unfold U
  linarith [mul_le_mul_of_nonneg_left hs hy.le, sec_mul q x (x+y)]

omit hq hu in
private theorem affine_bound {f d : ℝ → ℝ} {a b : ℝ} (h : x ≤ y)
    (hd : ∀ t ∈ Icc x y, HasDerivAt f (d t) t)
    (hb : ∀ t ∈ Icc x y, d t ≤ a+b*t) :
    f y - f x ≤ (y-x)*(a+b*((x+y)/2)) := by
  let F := fun t => a*t+b/2*t^2-f t
  have he (t : ℝ) (ht : t ∈ Icc x y) : HasDerivAt F (a+b*t-d t) t := by
    unfold F
    convert (((hasDerivAt_id' t).const_mul a).add
      (((hasDerivAt_id' t).pow 2).const_mul (b/2))).sub (hd t ht) using 1
    norm_num
    ring
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x y)
    (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    (fun t ht => (he t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(he t (interior_subset ht)).deriv]; exact sub_nonneg.mpr (hb _ (interior_subset ht)))
  have H := hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  unfold F at H
  linarith

theorem U_max (hx : 0 < x) (hy : 0 < y) :
    U q x y ≤ (1+q)*(1-q+q*((x+y)/2)) := by
  wlog h : x ≤ y generalizing x y
  · rw [U_comm,add_comm x y]
    exact this hy hx (le_of_not_ge h)
  rcases h.eq_or_lt with h|h
  · subst y
    rw [U,sec,ite_eq_left rfl, Real.rpow_sub_one hx.ne',
      show x*(q*(x^q/x)) = q*x^q by field_simp]
    nlinarith [power_tangent hq hu hx.le]
  have H := affine_bound (a := (1+q)*(1-q)) (b := (1+q)*q) h.le
    (f := fun t => t*t^q) (d := fun t => (1+q)*t^q)
    (fun t ht => by
      have ht' := hx.trans_le ht.1
      convert (hasDerivAt_id' t).mul (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht'.ne')) using 1
      rw [Real.rpow_sub_one ht'.ne']
      field_simp)
    (fun t ht => by
      linarith only [mul_le_mul_of_nonneg_left (power_tangent hq hu (hx.le.trans ht.1))
        (show 0 ≤ 1+q by positivity)])
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  unfold U
  linarith only [H,congrArg (y * ·) (sec_mul q x y)]

theorem V_max (hx : 0 < x) (hy : 0 < y) :
    V q x y ≤ q*((1-q)*((x+y)/2)+q*(x*y)) := by
  wlog h : x ≤ y generalizing x y
  · rw [V_comm,add_comm x y,mul_comm x y]
    exact this hy hx (le_of_not_ge h)
  rcases h.eq_or_lt with h|h
  · subst y
    rw [V,sec,ite_eq_left rfl]
    have H := mul_le_mul_of_nonneg_left (weighted hq hu hx)
      (show 0 ≤ x*x*q by positivity)
    rw [mul_add,← mul_div_assoc, show x*x*q*(1-q)/x = x*q*(1-q) by field_simp] at H
    linarith
  have H := affine_bound (a := q*(q*(x*y)+(1-q)*(x+y))) (b := -q*(1-q)) h.le
    (f := fun t => x*y*t^q) (d := fun t => x*y*(q*t^(q-1)))
    (fun t ht => (Real.hasDerivAt_rpow_const (Or.inl (hx.trans_le ht.1).ne')).const_mul _)
    (fun t ht => by
      have ht' := hx.trans_le ht.1
      have H : x*y*((1-q)/t) ≤ (1-q)*(x+y-t) := by
        rw [← mul_div_assoc, div_le_iff₀ ht']
        linarith only [mul_nonneg (sub_nonneg.mpr hu.le)
          (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))]
      linarith only [mul_le_mul_of_nonneg_left (weighted hq hu ht') (show 0 ≤ x*y*q by positivity),
        mul_le_mul_of_nonneg_left H hq.le])
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  unfold V
  linarith only [H,congrArg (x*y * ·) (sec_mul q x y)]

end Nikiforov.Completion
