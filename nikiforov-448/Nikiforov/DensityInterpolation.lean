module

public import Nikiforov.Density
public import Nikiforov.Completion

@[expose] public section
noncomputable section
namespace Nikiforov.Density

variable {j q w x y : ℝ}

theorem affine (hj : 0 ≤ j) (hw : 0 ≤ w) (hw' : w ≤ 1/(j+4)^2) (m : ℕ)
    (hl : 0 < gap j m 0) (hr : 0 < gap j m (1/(j+4)^2)) :
    0 < gap j m w := by
  let u := 1/(j+4)^2
  have hu : 0 < u := by unfold u; positivity
  apply pos_of_mul_pos_right _ hu.le
  have he : u * gap j m w = (u-w)*gap j m 0+w*gap j m u := by unfold gap; ring
  rw [he]
  rcases hw.eq_or_lt with h|h
  · subst w; simpa using mul_pos hu hl
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw') hl.le) (mul_pos h hr)

def mix (q x y : ℝ) := x^(1-q)*y^q

theorem mix_le (hq : 0 < q) (hu : q < 1) (hx : 0 < x) (hy : 0 < y) :
    mix q x y ≤ (1-q)*x+q*y := by
  have H := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ y/x-1 by linarith [div_pos hy hx]) hq.le hu.le
  rw [show 1+(y/x-1) = y/x by ring,Real.div_rpow hy.le hx.le] at H
  rw [mix,Real.rpow_sub hx,Real.rpow_one,div_mul_eq_mul_div,
    mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left H hx.le)
  exact le_of_eq (by field_simp; ring)

theorem mix_prod {a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b) :
    mix q (x*a) (y*b) = mix q x y * mix q a b := by
  rw [mix,mix,mix,Real.mul_rpow hx.le ha.le,Real.mul_rpow hy.le hb.le]
  ring

theorem mix_pow (hx : 0 < x) (m : ℕ) :
    mix q (x^m) (x^(m+1)) = x^((m:ℝ)+q) := by
  rw [pow_succ,mix,Real.mul_rpow (by positivity) hx.le,← mul_assoc,
    ← Real.rpow_add (by positivity),sub_add_cancel,Real.rpow_one,
    Real.rpow_add hx,Real.rpow_natCast]

theorem interpolate {b c d X Y A B : ℝ} (hq : 0 < q) (hu : q < 1)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < X) (hy : 0 < Y) (ha : 0 < A) (hb' : 0 < B)
    (h₀ : c^1*d < b^2*X*A) (h₁ : c^2*d < b^3*Y*B) :
    c^(1+q)*d < b^(2+q)*((1-q)*X+q*Y)*((1-q)*A+q*B) := by
  have H : mix q (c^1*d) (c^2*d) < mix q (b^2*X*A) (b^3*Y*B) :=
    mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (Real.rpow_le_rpow (by positivity) h₀.le (by linarith))
      (Real.rpow_lt_rpow (by positivity) h₁ hq) (by positivity) (by positivity)
  rw [mix_prod (by positivity) (by positivity) hd hd,mix_pow hc,
    show mix q d d = d by rw [mix, ← Real.rpow_add hd,sub_add_cancel,Real.rpow_one],
    mix_prod (by positivity) (by positivity) ha hb',mix_prod (by positivity) (by positivity) hx hy,
    mix_pow hb,Nat.cast_one,Nat.cast_ofNat] at H
  apply H.trans_le
  exact mul_le_mul (mul_le_mul_of_nonneg_left (mix_le hq hu hx hy) (by positivity))
    (mix_le hq hu ha hb') (by unfold mix; positivity) (by have : 0 < 1-q := sub_pos.mpr hu; positivity)

theorem constants {b c : ℝ} (hj : 0 ≤ j) (hw : 0 ≤ w) (hw' : w ≤ 1/(j+4)^2)
    (hb : b = (j+2)/(j+3)) (hc : c = 5*(j+2)/(6*j+17)) :
    0 < b ∧ 0 < c ∧ 0 < 1-2*w/c ∧ 0 < 1-3*(j+3)*w/(4*b) := by
  have hb' : 1/2 < b := by rw [hb,lt_div_iff₀ (by positivity)]; linarith
  have hc' : 1/2 < c := by rw [hc,lt_div_iff₀ (by positivity)]; linarith
  have hb₀ : 0 < b := by linarith
  have hc₀ : 0 < c := by linarith
  have hl : (j+4)*w ≤ 1/4 := by
    apply le_trans (mul_le_mul_of_nonneg_left hw' (by positivity))
    field_simp
    nlinarith
  refine ⟨hb₀,hc₀,sub_pos.mpr ((div_lt_iff₀ hc₀).mpr ?_),
    sub_pos.mpr ((div_lt_iff₀ (by positivity : 0 < 4*b)).mpr ?_)⟩
  · nlinarith
  linarith

set_option maxHeartbeats 1000000 in
theorem real_gap {b c : ℝ} (hj : 0 ≤ j) (hw : 0 ≤ w) (hw' : w ≤ 1/(j+4)^2)
    (hb : b = (j+2)/(j+3)) (hc : c = 5*(j+2)/(6*j+17)) (hq : 0 < q) (hu : q < 1) :
    c^(1+q)*(1-2*w/c) <
      b^(2+q)*(1-(2+q)*(j+3)*w/(4*b))*(1+(1+(1-q)*2*(j+1)/(j+3))/(j+2)^2) := by
  obtain ⟨hb₀,hc₀,hd,hy⟩ := constants hj hw hw' hb hc
  have hx : 0 < 1-2*(j+3)*w/(4*b) := by
    have : 0 ≤ (j+3)*w/(4*b) := by positivity
    simp only [div_eq_mul_inv] at this hy ⊢
    linarith
  have ha : 0 < 1+(1+2*(j+1)/(j+3))/(j+2)^2 := by positivity
  have ht : 0 < 1+1/(j+2)^2 := by positivity
  have hl := affine hj hw hw' 0 (zero_left hj) (zero_right hj)
  have hr := affine hj hw hw' 1 (one_left hj) (one_right hj)
  unfold gap at hl hr
  dsimp only at hl hr
  rw [← hb,← hc] at hl hr
  norm_num at hl hr
  have H := interpolate hq hu hb₀ hc₀ hd hx hy ha ht (by norm_num; linarith only [hl])
    (by simpa using hr)
  refine H.trans_eq ?_
  ring

end Nikiforov.Density
