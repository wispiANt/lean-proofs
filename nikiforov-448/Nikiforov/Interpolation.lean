module

public import Nikiforov.Slopes

public section
namespace Nikiforov.Completion

variable {q x y l w c : ℝ}

/-- Concavity of t^q bounds the second divided difference of t^(1+q).
The eigenvector equation is used in multiplied form, also at a pole. -/
theorem negative (hq : 0 < q) (hu : q < 1) (hx : 0 < x) (hy : 0 < y) (hl : 0 < l)
    (he : (x-l)*(y-l)*w = c^2) :
    (U q x y * (-l)+V q x y)*w - c^2*(q+(1-q)/l) ≤ g q (-l)*w := by
  have hs := (sec_le hq hu hl hx.le).trans (weighted hq hu hl)
  have hsign : 0 ≤ (x-l)*w*(sec q x l-sec q x y) := by
    rcases lt_trichotomy l y with h|h|h
    · apply mul_nonneg _ (sub_nonneg.mpr (sec_anti hq hu hx hl.le hy.le h.le))
      apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
      linarith [sq_nonneg c]
    · rw [h,sub_self,mul_zero]
    apply mul_nonneg_of_nonpos_of_nonpos _ (sub_nonpos.mpr (sec_anti hq hu hx hy.le hl.le h.le))
    apply nonpos_of_mul_nonpos_right _ (sub_pos.mpr h)
    linarith [sq_nonneg c]
  have hid : g q (-l)*w - (U q x y * (-l)+V q x y)*w =
      -c^2*sec q x l + y*((x-l)*w*(sec q x l-sec q x y)) := by
    rw [g,abs_neg,abs_of_pos hl,U,V,← he]
    linarith only [congrArg (fun t => l*w*t) (sec_mul q x l)]
  linarith only [hid,mul_le_mul_of_nonneg_left hs (sq_nonneg c),mul_nonneg hy.le hsign]

theorem U_large (hq : 0 < q) (hu : q < 1) (hx : 0 < x) (hy : 0 < y)
    (h : 1 ≤ x+y) (ht : x+y ≤ 2) : 1+q*(x+y-1)/2 ≤ U q x y := by
  have hs := add_pos hx hy
  have hr := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv] at hr
  have hlog : (x+y-1)/2 ≤ Real.log (x+y) := by
    have he : (x+y)⁻¹ ≤ 1 - (x+y-1)/2 := by
      rw [← one_div,div_le_iff₀ hs]
      nlinarith
    linarith
  refine le_trans ?_ (U_min hq hu hx hy)
  rw [Real.rpow_def_of_pos hs]
  linarith [mul_le_mul_of_nonneg_left hlog hq.le, Real.add_one_le_exp (Real.log (x+y)*q)]

end Nikiforov.Completion
