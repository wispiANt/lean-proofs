module

public import EvenHulls.Common

@[expose] public section
noncomputable section
namespace EvenHulls

open Real

namespace Triangle

theorem dot_nonnegative (x : Point) : 0 ≤ dot x x := by
  unfold dot
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- The cross term is a projection of a rotated spoke. -/
theorem cross_bound {x y : Point} {a b : ℝ}
    (hx : dot x x = a^2) (hy : dot y y = b^2) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -dot x y + √3 * det x y ≤ 2*a*b := by
  have h : dot x y ^ 2 + det x y ^ 2 = a^2 * b^2 := by
    rw [← hx, ← hy]
    unfold dot det
    ring
  have he : (-dot x y + √3 * det x y)^2 + (√3 * dot x y + det x y)^2 =
      (2*a*b)^2 := by
    have ht := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    linarith only [h, congrArg (fun t : ℝ => t * (dot x y ^ 2 + det x y ^ 2)) ht]
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [he, sq_nonneg (√3 * dot x y + det x y)]

theorem weitzenbock (u v : Point) :
    4 * √3 * (det u v / 2) ≤ dot u u + dot v v + dot (u+v) (u+v) := by
  have h := cross_bound (x := u) (y := v) (sq_sqrt (dot_nonnegative u)).symm
    (sq_sqrt (dot_nonnegative v)).symm (sqrt_nonneg _) (sqrt_nonneg _)
  have he : dot (u+v) (u+v) = dot u u + dot v v + 2*dot u v := by
    simp [dot]
    ring
  linarith only [he, h, sq_nonneg (√(dot u u) - √(dot v v)),
    sq_sqrt (dot_nonnegative u), sq_sqrt (dot_nonnegative v)]

theorem scalar_bound {P D Q R s : ℝ} (hs : 0 < s) (hr : 0 ≤ R)
    (hP : P^2 ≤ 3*Q) (hD : 4*√3*D ≤ Q) (hQ : Q + 4*√3*D ≤ 2*s^2)
    (h : 6*R ≤ s ∨ Q ≤ s^2) :
    D + R*P ≤ √3*(s^2/12 + R*s) := by
  have ht := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hd : D ≤ √3 * s^2 / 12 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < √3 by positivity)
    linarith only [hD, hQ, congrArg (fun t : ℝ => t*s^2) ht]
  rcases h with h | h
  · have hp : s*(P-√3*s) ≤ 6*(√3*s^2/12-D) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < √3 by positivity)
      linarith only [sq_nonneg (P-√3*s), hP, hQ, congrArg (fun t : ℝ => t*s^2) ht]
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_le_mul_of_nonneg_left hp hr,
      mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hd)]
  · have hp : P ≤ √3*s := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, ht]
      linarith
    linarith only [hd, mul_le_mul_of_nonneg_left hp hr]

/-- Upper bound for three spokes, including the exceptional three unit spokes. -/
theorem continuous_bound {x y z : Point} {a b c R : ℝ} {f : Point → ℝ}
    (hx : dot x x = a^2) (hy : dot y y = b^2) (hz : dot z z = c^2)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hr : 0 ≤ R) (hf : ∀ u, f u ≤ R * √(dot u u))
    (h : 6*R ≤ a+b+c ∨ a=b ∧ b=c) :
    det (x-y) (y-z) / 2 + f (x-y) + f (y-z) + f (z-x) ≤
      √3*((a+b+c)^2/12 + R*(a+b+c)) := by
  let Q := dot (x-y) (x-y) + dot (y-z) (y-z) + dot (z-x) (z-x)
  let L := fun u => √(dot u u)
  have hp : (L (x-y) + L (y-z) + L (z-x))^2 ≤ 3*Q := by
    unfold Q
    have hL (u : Point) : L u ^ 2 = dot u u := sq_sqrt (dot_nonnegative _)
    linarith only [sq_nonneg (L (x-y) - L (y-z)), sq_nonneg (L (y-z) - L (z-x)),
      sq_nonneg (L (z-x) - L (x-y)), hL (x-y), hL (y-z), hL (z-x)]
  have hd : 4*√3*(det (x-y) (y-z) / 2) ≤ Q := by
    have he : dot (x-y+(y-z)) (x-y+(y-z)) = dot (z-x) (z-x) := by
      simp [dot]
      ring
    unfold Q
    rw [← he]
    exact weitzenbock _ _
  have hq : Q + 4*√3*(det (x-y) (y-z) / 2) ≤ 2*(a+b+c)^2 := by
    have h₁ := cross_bound hx hy ha.le hb.le
    have h₂ := cross_bound hy hz hb.le hc.le
    have h₃ := cross_bound hz hx hc.le ha.le
    simp only [Q, dot, det, Prod.fst_sub, Prod.snd_sub] at hx hy hz h₁ h₂ h₃ ⊢
    linarith only [hx, hy, hz, h₁, h₂, h₃]
  have hs : 6*R ≤ a+b+c ∨ Q ≤ (a+b+c)^2 := by
    rcases h with h | ⟨rfl,rfl⟩
    · exact .inl h
    right
    have hn := dot_nonnegative (x+y+z)
    simp only [Q, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hx hy hz hn ⊢
    linarith only [hx, hy, hz, hn]
  have H := scalar_bound (by positivity) hr hp hd hq hs
  unfold L at H
  linarith only [H, hf (x-y), hf (y-z), hf (z-x)]

end Triangle
end EvenHulls
