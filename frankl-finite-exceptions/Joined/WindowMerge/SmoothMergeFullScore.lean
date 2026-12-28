module

public import Joined.WindowMerge.SmoothMergeKernel

@[expose] public section

namespace WindowMerge

/-- The smooth merge kernel can use the full child scores in its derivative
product. Replacing both excluded scores by their full scores retains the
quadratic total error budget after summing over marked triples. -/
theorem smooth_triple_kernel_restore (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (M L τ κ a b x y z u w : ℝ) (hM : ∀ t, |deriv g t| ≤ M)
    (hL : ∀ a b, |deriv g a-deriv g b| ≤ L*|a-b|)
    (hM₀ : 0 ≤ M) (hL₀ : 0 ≤ L) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hx : |x| ≤ τ) (hy : |y| ≤ τ) (hz : |z| ≤ τ) (hu : |u| ≤ τ) (hw : |w| ≤ τ) :
    |κ*max (x-y) 0*(g (a+x)-g (a+y))*(g (b+y)-g (b+z)) -
      κ*(max (x-y) 0)^2*(y-z)*deriv g (a+u)*deriv g (b+w)| ≤
      16*κ*L*M*τ^2*(x^2+y^2) := by
  have hbase := smooth_triple_kernel_remainder g hg M L τ κ a b x y z hM hL hM₀ hL₀ hτ hκ hx hy hz
  let D := deriv g a*deriv g b
  let E := deriv g (a+u)*deriv g (b+w)
  let C := κ*(max (x-y) 0)^2*(y-z)
  have hfirst : |deriv g a-deriv g (a+u)| ≤ L*τ := by
    have h := hL a (a+u)
    rw [show a-(a+u) = -u by ring, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hu hL₀)
  have hsecond : |deriv g b-deriv g (b+w)| ≤ L*τ := by
    have h := hL b (b+w)
    rw [show b-(b+w) = -w by ring, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left hw hL₀)
  have hderiv : |D-E| ≤ 2*L*M*τ := by
    have he : D-E = (deriv g a-deriv g (a+u))*deriv g b+
          deriv g (a+u)*(deriv g b-deriv g (b+w)) := by dsimp [D,E]; ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    exact (add_le_add
      (mul_le_mul hfirst (hM b) (abs_nonneg _) (by positivity))
      (mul_le_mul (hM (a+u)) hsecond (abs_nonneg _) hM₀)).trans_eq (by ring)
  have hC : |C| ≤ 4*κ*τ*(x^2+y^2) := by
    have hg₁ : (max (x-y) 0)^2 ≤ 2*(x^2+y^2) := by
      refine (pow_le_pow_left₀ (le_max_right _ _) (max_le (le_abs_self _) (abs_nonneg _)) 2).trans ?_
      rw [sq_abs]
      nlinarith only [sq_nonneg (x+y)]
    have hg₂ : |y-z| ≤ 2*τ := (abs_sub _ _).trans (by linarith only [hy,hz])
    dsimp [C]
    rw [abs_mul, abs_of_nonneg (mul_nonneg hκ (sq_nonneg _))]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hg₁ hκ) hg₂ (abs_nonneg _) (by positivity)
    exact h.trans_eq (by ring)
  have herr : |C*D-C*E| ≤ 8*κ*L*M*τ^2*(x^2+y^2) := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hC hderiv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  let J := κ*max (x-y) 0*(g (a+x)-g (a+y))*(g (b+y)-g (b+z))
  rw [show κ*(max (x-y) 0)^2*(y-z)*deriv g (a+u)*deriv g (b+w) = C*E by dsimp [C,E]; ring]
  rw [show κ*(max (x-y) 0)^2*(y-z)*deriv g a*deriv g b = C*D by dsimp [C,D]; ring] at hbase
  change |J-C*E| ≤ _
  change |J-C*D| ≤ _ at hbase
  rw [show J-C*E = (J-C*D)+(C*D-C*E) by ring]
  exact ((abs_add_le _ _).trans (add_le_add hbase herr)).trans_eq (by ring)

theorem smooth_triple_kernel_full_score (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (M L τ κ a b x y z : ℝ) (hM : ∀ t, |deriv g t| ≤ M)
    (hL : ∀ a b, |deriv g a-deriv g b| ≤ L*|a-b|)
    (hM₀ : 0 ≤ M) (hL₀ : 0 ≤ L) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hx : |x| ≤ τ) (hy : |y| ≤ τ) (hz : |z| ≤ τ) :
    |κ*max (x-y) 0*(g (a+x)-g (a+y))*(g (b+y)-g (b+z)) -
      κ*(max (x-y) 0)^2*(y-z)*deriv g (a+x)*deriv g (b+y)| ≤
      16*κ*L*M*τ^2*(x^2+y^2) := by
  exact smooth_triple_kernel_restore g hg M L τ κ a b x y z x y hM hL hM₀ hL₀ hτ hκ hx hy hz hx hy

end WindowMerge
