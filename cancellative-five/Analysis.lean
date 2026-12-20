module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Continuous rules for the integer certificates. -/
namespace CancellativeFive.Replay

theorem rootBound {x u : ℝ} (hu : 0 ≤ u) (h : x ≤ u^2) : Real.sqrt x ≤ u :=
  (Real.sqrt_le_iff).2 ⟨hu, h⟩

theorem cubicStrict {a b c d e M t : ℝ} (ht : 0 ≤ t) (hu : t < 1)
    (h₀ : a*c < M) (h₁ : 2*a*d+b*c ≤ 3*M)
    (h₂ : a*e+2*b*d ≤ 3*M) (h₃ : b*e ≤ M) :
    ((1-t)*a+t*b)*((1-t)^2*c+2*(1-t)*t*d+t^2*e) < M := by
  have hp := sub_pos.mpr hu
  have h := add_pos_of_pos_of_nonneg (mul_pos (pow_pos hp 3) (sub_pos.mpr h₀))
    (add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (1-t)) ht) (sub_nonneg.mpr h₁))
      (add_nonneg (mul_nonneg (mul_nonneg hp.le (sq_nonneg t)) (sub_nonneg.mpr h₂))
        (mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr h₃))))
  linarith only [h]

theorem chord {a b t q l c : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hq : q ≤ 2/25) :
    let f := fun x : ℝ => q*x^2+l*x+c
    (1-t)*f a + t*f b ≤ f ((1-t)*a+t*b) + (b-a)^2/50 := by
  dsimp
  have h := mul_le_mul_of_nonneg_right hq
    (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg (b-a)))
  linarith only [h, mul_nonneg (sq_nonneg (2*t-1)) (sq_nonneg (b-a))]

/-- Tangent inequalities imply the closed chord inequality, including zero shifts. -/
theorem chordOfTangent (f m : ℝ → ℝ)
    (h : ∀ x z : ℝ, 0 ≤ x → 0 ≤ z → m z * (x-z) ≤ f x - f z)
    {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hu : t ≤ 1) :
    f ((1-t)*x+t*y) ≤ (1-t)*f x+t*f y := by
  have h₁ := sub_nonneg.mpr hu
  have hz := add_nonneg (mul_nonneg h₁ hx) (mul_nonneg ht hy)
  linarith only [mul_le_mul_of_nonneg_left (h x _ hx hz) h₁,
    mul_le_mul_of_nonneg_left (h y _ hy hz) ht]

theorem tangentThree (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (3*Real.sqrt z/2)*(x-z) ≤ x*Real.sqrt x - z*Real.sqrt z := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (3*b/2)*(a^2-b^2) ≤ a^2*a-b^2*b := by
    linarith only [mul_nonneg (sq_nonneg (a-b)) (add_nonneg (mul_nonneg
      (show (0:ℝ) ≤ 2 by exact zero_le_two) ha) hb)]
  simpa only [Real.sq_sqrt hx,Real.sq_sqrt hz] using
    aux _ _ (Real.sqrt_nonneg x) (Real.sqrt_nonneg z)

theorem tangentFive (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    (5*Real.sqrt z^3/2)*(x-z) ≤ x^2*Real.sqrt x - z^2*Real.sqrt z := by
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (5*b^3/2)*(a^2-b^2) ≤ (a^2)^2*a-(b^2)^2*b := by
    have h : 0 ≤ 2*a^3+4*a^2*b+6*a*b^2+3*b^3 := by positivity
    linarith only [mul_nonneg (sq_nonneg (a-b)) h]
  simpa only [Real.sq_sqrt hx,Real.sq_sqrt hz] using
    aux _ _ (Real.sqrt_nonneg x) (Real.sqrt_nonneg z)

end CancellativeFive.Replay
