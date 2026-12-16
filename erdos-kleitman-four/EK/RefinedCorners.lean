module

public import EK.Refined

@[expose] public section


namespace EK.Refined
noncomputable section

theorem segment {a b c lo hi z : ℝ} (ha : 0 ≤ a)
    (hl : lo ≤ z) (hu : z ≤ hi) (hlo : a*lo^2+b*lo+c < 0)
    (hhi : a*hi^2+b*hi+c < 0) : a*z^2+b*z+c < 0 := by
  rcases hl.eq_or_lt with rfl|h
  · exact hlo
  apply neg_of_mul_neg_left _ (by linarith : 0 ≤ hi-lo)
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hlo.le,
    mul_neg_of_pos_of_neg (sub_pos.mpr h) hhi,
    mul_nonneg (mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hu))
      (sub_nonneg.mpr hl)) (by linarith : 0 ≤ hi-lo)]

/-- At fixed a,b,t the upper bound is a quadratic in w, affine in m and
affine in x. The term xw is allowed. -/
structure Form where
  base : ℝ
  m : ℝ
  w : ℝ
  q : ℝ
  x : ℝ
  xw : ℝ

def Form.eval (f : Form) (m w x : ℝ) :=
  f.base + f.m*m + f.w*w + f.q*w^2 + f.x*x + f.xw*x*w

variable {f : Form} {lo hi m w x : ℝ}

/-- First interpolate m on a line w = p m + r. -/
theorem line (hq : 0 ≤ f.q) (hl : lo ≤ m) (hu : m ≤ hi) (p r x : ℝ)
    (hlo : f.eval lo (p*lo+r) x < 0) (hhi : f.eval hi (p*hi+r) x < 0) :
    f.eval m (p*m+r) x < 0 := by
  have e (z : ℝ) : f.eval z (p*z+r) x = f.q*p^2*z^2 +
      (f.m + f.w*p + 2*f.q*p*r + f.xw*x*p)*z + f.eval 0 r x := by
    unfold Form.eval
    ring
  rw [e] at hlo hhi ⊢
  exact segment (by positivity) hl hu hlo hhi

theorem eight_corners {p r s t : ℝ} (hq : 0 ≤ f.q) (hl : lo ≤ m) (hu : m ≤ hi)
    (hw : p*m+r ≤ w) (hw' : w ≤ s*m+t) (hx : 0 ≤ x) (hx' : x ≤ 1/4)
    (corner : ∀ a ∈ [lo,hi], ∀ b ∈ [p*a+r,s*a+t], ∀ c ∈ [0,1/4], f.eval a b c < 0) :
    f.eval m w x < 0 := by
  have points (a : ℝ) (ha : a ∈ [lo,hi]) (b : ℝ) (hb : b ∈ [p*a+r,s*a+t]) :
      f.eval a b x < 0 := by
    have e (z : ℝ) : f.eval a b z = 0*z^2+(f.x+f.xw*b)*z+f.eval a b 0 := by
      unfold Form.eval
      ring
    rw [e]
    refine segment le_rfl hx hx' ?_ ?_
    · rw [← e]; exact corner a ha b hb _ (by simp)
    · rw [← e]; exact corner a ha b hb _ (by simp)
  have l := line hq hl hu p r x (points lo (by simp) _ (by simp))
    (points hi (by simp) _ (by simp))
  have u := line hq hl hu s t x (points lo (by simp) _ (by simp))
    (points hi (by simp) _ (by simp))
  have e (z : ℝ) : f.eval m z x = f.q*z^2+(f.w+f.xw*x)*z+f.eval m 0 x := by
    unfold Form.eval
    ring
  rw [e] at l u ⊢
  exact segment hq hw hw' l u

end
end EK.Refined
