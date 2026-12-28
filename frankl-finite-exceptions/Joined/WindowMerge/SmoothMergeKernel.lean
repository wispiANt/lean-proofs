module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Set

namespace WindowMerge

noncomputable section

private theorem smooth_step_secant (g : ℝ → ℝ) (hg : Differentiable ℝ g) (u x y : ℝ) :
    ∃ c ∈ Icc (min (u+x) (u+y)) (max (u+x) (u+y)),
      g (u+x)-g (u+y) = deriv g c*(x-y) := by
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope g (show u+x < u+y by linarith)
      hg.continuous.continuousOn hg.differentiableOn
    have hden : u+y-(u+x) ≠ 0 := by linarith
    have hm := (eq_div_iff hden).1 he
    refine ⟨c,?_,?_⟩
    · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
      exact ⟨hc.1.le,hc.2.le⟩
    · linarith only [hm,show deriv g c*(u+y-(u+x)) = -(deriv g c*(x-y)) by ring]
  · subst y
    refine ⟨u+x,by simp,by simp⟩
  · obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope g (show u+y < u+x by linarith)
      hg.continuous.continuousOn hg.differentiableOn
    have hden : u+x-(u+y) ≠ 0 := by linarith
    have hm := (eq_div_iff hden).1 he
    refine ⟨c,?_,?_⟩
    · rw [min_eq_right (by linarith),max_eq_left (by linarith)]
      exact ⟨hc.1.le,hc.2.le⟩
    · simpa only [add_sub_add_left_eq_sub] using hm.symm

theorem smooth_step_difference_bounds (g : ℝ → ℝ) (hg : Differentiable ℝ g) (M L τ u x y : ℝ)
    (hM : ∀ t, |deriv g t| ≤ M)
    (hL : ∀ a b, |deriv g a-deriv g b| ≤ L*|a-b|)
    (hL₀ : 0 ≤ L) (hx : |x| ≤ τ) (hy : |y| ≤ τ) :
    |g (u+x)-g (u+y)| ≤ M*|x-y| ∧
    |(g (u+x)-g (u+y))-deriv g u*(x-y)| ≤ L*τ*|x-y| := by
  obtain ⟨c,hc,he⟩ := smooth_step_secant g hg u x y
  have hb : |c-u| ≤ τ := by
    have hcx : u-τ ≤ u+x := by linarith only [neg_le_abs x,hx]
    have hcy : u-τ ≤ u+y := by linarith only [neg_le_abs y,hy]
    have hux : u+x ≤ u+τ := by linarith only [le_abs_self x,hx]
    have huy : u+y ≤ u+τ := by linarith only [le_abs_self y,hy]
    exact abs_le.mpr ⟨by linarith only [(le_min hcx hcy).trans hc.1],
      by linarith only [hc.2.trans (max_le hux huy)]⟩
  constructor
  · rw [he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hM c) (abs_nonneg _)
  · rw [he,← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right ((hL c u).trans (mul_le_mul_of_nonneg_left hb hL₀)) (abs_nonneg _)

/-- The fourth-order remainder in the smooth replacement of the
single-triple merge kernel is bounded by τ² times the squared scores. -/
theorem smooth_triple_kernel_remainder (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (M L τ κ a b x y z : ℝ) (hM : ∀ t, |deriv g t| ≤ M)
    (hL : ∀ a b, |deriv g a-deriv g b| ≤ L*|a-b|)
    (hM₀ : 0 ≤ M) (hL₀ : 0 ≤ L) (hτ : 0 ≤ τ) (hκ : 0 ≤ κ)
    (hx : |x| ≤ τ) (hy : |y| ≤ τ) (hz : |z| ≤ τ) :
    |κ*max (x-y) 0*(g (a+x)-g (a+y))*(g (b+y)-g (b+z)) -
      κ*(max (x-y) 0)^2*(y-z)*deriv g a*deriv g b| ≤
      8*κ*L*M*τ^2*(x^2+y^2) := by
  let F := g (a+x)-g (a+y)
  let G := g (b+y)-g (b+z)
  let U := deriv g a*(x-y)
  let V := deriv g b*(y-z)
  let C := max (x-y) 0
  have hC : 0 ≤ C := le_max_right _ _
  obtain ⟨_,hF⟩ := smooth_step_difference_bounds g hg M L τ a x y hM hL hL₀ hx hy
  obtain ⟨hG,hV⟩ := smooth_step_difference_bounds g hg M L τ b y z hM hL hL₀ hy hz
  change |F-U| ≤ _ at hF
  change |G| ≤ _ at hG
  change |G-V| ≤ _ at hV
  have hU : |U| ≤ M*|x-y| := by
    rw [show U=deriv g a*(x-y) from rfl,abs_mul]
    exact mul_le_mul_of_nonneg_right (hM a) (abs_nonneg _)
  have hprod : |F*G-U*V| ≤ 2*L*M*τ*|x-y| * |y-z| := by
    have he : F*G-U*V = (F-U)*G+U*(G-V) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have h₁ := mul_le_mul hF hG (abs_nonneg _) (by positivity : 0 ≤ L*τ*|x-y|)
    have h₂ := mul_le_mul hU hV (abs_nonneg _) (by positivity : 0 ≤ M*|x-y|)
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have hCmul : C*(x-y) = C^2 := by
    dsimp only [C]
    by_cases h : 0 ≤ x-y
    · rw [max_eq_left h,pow_two]
    · rw [max_eq_right (le_of_not_ge h),zero_mul,zero_pow two_ne_zero]
  have heq : κ*max (x-y) 0*F*G-κ*(max (x-y) 0)^2*(y-z)*deriv g a*deriv g b =
      (κ*C)*(F*G-U*V) := by
    change κ*C*F*G-κ*C^2*(y-z)*deriv g a*deriv g b = _
    rw [← hCmul]
    dsimp only [U,V]
    ring
  change |κ*max (x-y) 0*F*G-κ*(max (x-y) 0)^2*(y-z)*deriv g a*deriv g b| ≤ _
  rw [heq,abs_mul,abs_of_nonneg (mul_nonneg hκ hC)]
  have hCbound : C ≤ |x-y| := max_le (le_abs_self _) (abs_nonneg _)
  have hzB : |y-z| ≤ 2*τ := by
    have hh := abs_add_le y (-z)
    rw [← sub_eq_add_neg,abs_neg] at hh
    linarith only [hh,hy,hz]
  have hsq : |x-y|^2 ≤ 2*(x^2+y^2) := by
    rw [sq_abs]
    nlinarith only [sq_nonneg (x+y)]
  refine (mul_le_mul_of_nonneg_left hprod (mul_nonneg hκ hC)).trans ?_
  have hbase : C*|x-y| * |y-z| ≤ 4*τ*(x^2+y^2) := by
    have h := mul_le_mul_of_nonneg_right hCbound (abs_nonneg (x-y))
    have hh := mul_le_mul (h.trans_eq (pow_two _).symm) hzB (abs_nonneg _) (sq_nonneg _)
    exact hh.trans ((mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 2*τ)).trans_eq (by ring))
  have h := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 2*κ*L*M*τ)
  nlinarith only [h]

end
end WindowMerge
