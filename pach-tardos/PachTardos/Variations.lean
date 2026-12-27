module

public import PachTardos.Price

@[expose] public section

/-! Scalar consequences of the two opposite perturbations in informal-proof.md, Section 5. -/
namespace PT.Rank

lemma active_probability {p x y : ℝ} (hx : p < x) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (ha : x*(1-y) ≤ p*(1-p)) (hb : (1-x)*y ≤ p*(1-p)) : 1-p ≤ x := by
  by_contra! h
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left hb h0, mul_pos (sub_pos.mpr hx) (sub_pos.mpr h)]

lemma eliminate {a c C E : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (ha : (1+C*a)*(1-c) ≤ 1) (hb : (1-a)*(1+E*c) ≤ 1) :
    C*E ≤ 1 + E*(C+1)*c := by
  have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1+E*c by positivity)
  have h2 := mul_le_mul_of_nonneg_right hb (mul_nonneg hC (sub_nonneg.mpr hc1))
  apply le_of_mul_le_mul_right _ hc
  linarith only [h1,h2]

lemma terminal_fraction {B r s : ℝ} (hB : 1 < B) (hr : 0 < r) (hr1 : r ≤ 1)
    (ha : (1+B*r)*(1-s) ≤ 1) (hb : (1-r)*(1+B*s) ≤ 1) :
    1 - 1/B ≤ r := by
  have h0 : 0 < B := by linarith
  rw [mul_comm] at ha hb
  have h := eliminate hr hr1 h0.le h0.le hb ha
  rw [sub_le_comm,le_div_iff₀ h0]
  apply le_of_mul_le_mul_left _ (show 0 < B+1 by positivity)
  linarith only [h]

lemma core_price {A a c U V : ℝ} (hA : 1 ≤ A) (hU : 0 < U) (hV : 0 < V)
    (hc : 0 < c) (hc' : (1+A)*c < 1)
    (ha : (1+U/A*a)*(1-c) ≤ 1) (hb : (1-a)*(1+V/A*c) ≤ 1) :
    (U-1)*V < A*(A+1) := by
  have h0 : 0 < A := by linarith
  have hc1 : c ≤ 1 := by nlinarith
  have h := eliminate hc hc1 (div_pos hU h0).le (div_pos hV h0).le ha hb
  field_simp at h
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ 1+A by positivity)
  have h2 := mul_lt_mul_of_pos_right hc' (show 0 < V*(U+A) by positivity)
  apply lt_of_mul_lt_mul_left _ h0.le
  linarith only [h1,h2]

lemma terminal_ratio {B r d e f z : ℝ} (hB : 1 < B) (hr : 1-1/B ≤ r)
    (hd : 0 < d) (hz : 0 < z) (hp : r*z = d*e)
    (hm : d*e + (1+B)*(d*f) ≤ z) : (B^2-1)*f ≤ e := by
  have h0 : 0 < B := by linarith
  have h1 := mul_le_mul_of_nonneg_right hr hz.le
  field_simp at h1
  have h2 := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hB.le)
  apply le_of_mul_le_mul_left _ hd
  linarith only [mul_le_mul_of_nonneg_right h1 hz.le,h2,congrArg (fun x => B*x) hp]
end PT.Rank
