module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Joined.Tree.CurvaturePairCutoffRemoval

@[expose] public section

open Filter
open scoped Topology

namespace WindowTree

/-- A fixed smooth bump and its first two derivatives have one
uniform bound. This is the bump rescaled at M/P in §24.6(a). -/
theorem curvature_narrow_bump :
    ∃ (χ χ₁ χ₂ : ℝ → ℝ) (C : ℝ), 1 ≤ C ∧
      ContDiff ℝ 6 χ ∧ HasCompactSupport χ ∧
      (∀ x, HasDerivAt χ (χ₁ x) x) ∧ (∀ x, HasDerivAt χ₁ (χ₂ x) x) ∧
      (∀ x, χ x ∈ Set.Icc 0 1) ∧ (∀ x, |x| ≤ 4 → χ x = 1) ∧
      (∀ x, 6 ≤ |x| → χ x = 0) ∧
      (∀ x, |χ₁ x| ≤ C) ∧ (∀ x, |χ₂ x| ≤ C) ∧
      (∀ x, 6 < |x| → χ₁ x = 0 ∧ χ₂ x = 0) := by
  let b : ContDiffBump (0 : ℝ) := ⟨4,6,by norm_num,by norm_num⟩
  let χ (x : ℝ) := b x
  let χ₁ := deriv χ
  let χ₂ := deriv χ₁
  have hd₁ : ContDiff ℝ 2 χ := b.contDiff
  have hd₂ : ContDiff ℝ 1 χ₁ := by
    exact (contDiff_succ_iff_deriv.mp hd₁).2.2
  have hχ₁ : HasCompactSupport χ₁ := b.hasCompactSupport.deriv
  have hχ₂ : HasCompactSupport χ₂ := hχ₁.deriv
  obtain ⟨C₁,hC₁⟩ := hd₂.continuous.bounded_above_of_compact_support hχ₁
  obtain ⟨C₂,hC₂⟩ := hd₂.continuous_deriv (by norm_num) |>.bounded_above_of_compact_support hχ₂
  let C := max 1 (max C₁ C₂)
  refine ⟨χ,χ₁,χ₂,C,le_max_left ..,b.contDiff,b.hasCompactSupport,
    fun x => (hd₁.differentiable (by norm_num) x).hasDerivAt,
    fun x => (hd₂.differentiable (by norm_num) x).hasDerivAt,
    fun x => ⟨b.nonneg,b.le_one⟩,?_,?_,?_,?_,?_⟩
  · intro x hx
    exact b.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero,b] using hx)
  · intro x hx
    exact b.zero_of_le_dist (by simpa only [Real.dist_eq,sub_zero,b] using hx)
  · exact fun x => (hC₁ x).trans ((le_max_left ..).trans (le_max_right ..))
  · exact fun x => (hC₂ x).trans ((le_max_right ..).trans (le_max_right ..))
  · intro x hx
    have h0 : x ∉ tsupport χ := by
      change x ∉ tsupport (b : ℝ → ℝ)
      rw [b.tsupport_eq,Metric.mem_closedBall,Real.dist_eq,sub_zero]
      exact not_le.mpr hx
    have h1 : x ∉ tsupport χ₁ := fun he => h0 (tsupport_deriv_subset he)
    have h2 : x ∉ tsupport χ₂ := fun he => h1 (tsupport_deriv_subset he)
    exact ⟨image_eq_zero_of_notMem_tsupport h1,image_eq_zero_of_notMem_tsupport h2⟩

private theorem curvature_narrow_derivative_bound (f f' : ℝ → ℝ) (A : ℝ)
    (hf : ∀ z, HasDerivAt f (f' z) z) (hA : ∀ z, |f' z| ≤ A) (x y : ℝ) :
    |f y-f x| ≤ A*|y-x| := by
  have H := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun z _ => (hf z).differentiableAt) (fun z _ => by rw [(hf z).deriv,Real.norm_eq_abs]; exact hA z)
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using H

/-- A test localized at the short score scale has amplitude of
order t, bounded slope, and a second-order Taylor constant of
order 1/t. The statement applies to the smooth inverse after
subtracting its value at zero. -/
theorem curvature_narrow_smooth_weight :
    ∃ C : ℝ, 0 < C ∧ ∀ (g g₁ g₂ : ℝ → ℝ) (t A : ℝ), 0 < t → t ≤ 1 → 0 ≤ A →
      (∀ x, HasDerivAt g (g₁ x) x) → (∀ x, HasDerivAt g₁ (g₂ x) x) →
      (∀ x, |g₁ x| ≤ A) → (∀ x, |g₂ x| ≤ A) →
      ∃ w w₁ : ℝ → ℝ,
      (∀ x, |x| ≤ 4*t → w x = g x-g 0) ∧
      (∀ x, 6*t ≤ |x| → w x = 0) ∧
      (∀ x, |w x| ≤ C*A*t) ∧ (∀ x, |w₁ x| ≤ C*A) ∧
      (∀ x y, |w (x+y)-w x-w₁ x*y| ≤ (C*A/t)*y^2) ∧
      (∀ x y, |w (x+y)-w x| ≤ C*A*|y|) := by
  obtain ⟨χ,χ₁,χ₂,C,hC,_,_,hχ₁,hχ₂,hχ,h4,h6,h1,h2,hderiv0⟩ := curvature_narrow_bump
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨9*C+1,by positivity,?_⟩
  intro g g₁ g₂ t A ht ht' hA hg hg₁ hb₁ hb₂
  let f (x : ℝ) := g x-g 0
  let w (x : ℝ) := χ (x/t)*f x
  let w₁ (x : ℝ) := (χ₁ (x/t)/t)*f x+χ (x/t)*g₁ x
  let w₂ (x : ℝ) := (χ₂ (x/t)/t^2)*f x+2*(χ₁ (x/t)/t)*g₁ x+χ (x/t)*g₂ x
  have hdiv (x : ℝ) : HasDerivAt (fun z => z/t) (1/t) x := by simpa using (hasDerivAt_id x).div_const t
  have hf (x : ℝ) : HasDerivAt f (g₁ x) x := (hg x).sub_const (g 0)
  have hw₁ (x : ℝ) : HasDerivAt w (w₁ x) x := by
    have h := ((hχ₁ (x/t)).comp x (hdiv x)).mul (hf x)
    convert h using 1
    · funext z
      rfl
    · simp only [w₁,Function.comp_apply,div_eq_mul_inv,one_mul]
  have hw₂ (x : ℝ) : HasDerivAt w₁ (w₂ x) x := by
    have h := (((hχ₂ (x/t)).comp x (hdiv x)).div_const t).mul (hf x)
    have h' := ((hχ₁ (x/t)).comp x (hdiv x)).mul (hg₁ x)
    convert h.add h' using 1
    all_goals first | rfl | (simp only [w₂,Function.comp_apply,div_eq_mul_inv,one_mul]; ring)
  have hχBound (x : ℝ) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hfBound (x : ℝ) : |f x| ≤ A*|x| := by
    simpa only [f,sub_zero] using curvature_narrow_derivative_bound g g₁ A hg hb₁ 0 x
  have hφ (x : ℝ) (hx : |x/t| ≤ 6) : |f x| ≤ 6*A*t := by
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht] at hx
    exact (hfBound x).trans ((mul_le_mul_of_nonneg_left hx hA).trans_eq (by ring))
  have hW (x : ℝ) : |w x| ≤ (9*C+1)*A*t := by
    by_cases hx : |x/t| ≤ 6
    · rw [show w x = _ from rfl,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχBound _)).trans
        ((hφ x hx).trans (by nlinarith only [mul_nonneg (show 0 ≤ 9*C+1-6 by linarith) (mul_nonneg hA ht.le)]))
    · simp only [w,h6 _ (le_of_not_ge hx),zero_mul,abs_zero]
      positivity
  have hW₁ (x : ℝ) : |w₁ x| ≤ (9*C+1)*A := by
    by_cases hx : |x/t| ≤ 6
    · have ha : |χ₁ (x/t)/t| *|f x| ≤ 6*C*A := by
        rw [abs_div,abs_of_pos ht]
        refine (mul_le_mul (div_le_div_of_nonneg_right (h1 _) ht.le) (hφ x hx)
          (abs_nonneg _) (by positivity)).trans_eq ?_
        field_simp
        <;> ring
      have hb : |χ (x/t)| *|g₁ x| ≤ A := (mul_le_of_le_one_left (abs_nonneg _) (hχBound _)).trans (hb₁ _)
      exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul]; nlinarith only [ha,hb,mul_nonneg hC' hA])
    · simp only [w₁,h6 _ (le_of_not_ge hx),(hderiv0 _ (lt_of_not_ge hx)).1,zero_div,zero_mul,add_zero,abs_zero]
      positivity
  have hW₂ (x : ℝ) : |w₂ x| ≤ (9*C+1)*A/t := by
    by_cases hx : |x/t| ≤ 6
    · have ha : |χ₂ (x/t)/t^2| *|f x| ≤ 6*C*A/t := by
        rw [abs_div,abs_of_pos (sq_pos_of_pos ht)]
        refine (mul_le_mul (div_le_div_of_nonneg_right (h2 _) (sq_nonneg _)) (hφ x hx)
          (abs_nonneg _) (by positivity)).trans_eq ?_
        field_simp
        <;> ring
      have hb : 2*|χ₁ (x/t)/t| *|g₁ x| ≤ 2*C*A/t := by
        rw [abs_div,abs_of_pos ht]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h1 _) ht.le)
          (by norm_num)) (hb₁ _) (abs_nonneg _) (by positivity)).trans_eq ?_
        ring
      have hct : |χ (x/t)| *|g₂ x| ≤ A/t :=
        ((mul_le_of_le_one_left (abs_nonneg _) (hχBound _)).trans (hb₂ _)).trans
          ((le_div_iff₀ ht).mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht' hA]))
      have hE : 6*C*A/t+2*C*A/t+A/t ≤ (9*C+1)*A/t := by
        rw [← add_div,← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith only [mul_nonneg hC' hA]) ht.le
      refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
      simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (add_le_add (add_le_add ha hb) hct).trans hE
    · simp only [w₂,h6 _ (le_of_not_ge hx),(hderiv0 _ (lt_of_not_ge hx)).1,
        (hderiv0 _ (lt_of_not_ge hx)).2,zero_div,zero_mul,mul_zero,add_zero,abs_zero]
      positivity
  refine ⟨w,w₁,?_,?_,hW,hW₁,?_,?_⟩
  · intro x hx
    have he : |x/t| ≤ 4 := by rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    simp only [w,h4 _ he,one_mul,f]
  · intro x hx
    have he : 6 ≤ |x/t| := by rwa [abs_div,abs_of_pos ht,le_div_iff₀ ht]
    simp only [w,h6 _ he,zero_mul]
  · intro x y
    let q (z : ℝ) := w z-w x-w₁ x*(z-x)
    have hq (z : ℝ) : HasDerivAt q (w₁ z-w₁ x) z := by
      have h := (((hw₁ z).sub_const (w x)).sub
        (((hasDerivAt_id z).sub_const x).const_mul (w₁ x)))
      convert h using 1
      · funext u
        rfl
      · simp
    let S := Set.Icc (min x (x+y)) (max x (x+y))
    have hs (z : ℝ) (hz : z ∈ S) : |z-x| ≤ |y| := by
      have h := Set.mem_Icc.mp hz
      rcases le_total x (x+y) with hb | hb
      · rw [min_eq_left hb,max_eq_right hb] at h
        rw [abs_of_nonneg (by linarith : 0 ≤ y),abs_of_nonneg (by linarith [h.1] : 0 ≤ z-x)]
        linarith [h.2]
      · rw [min_eq_right hb,max_eq_left hb] at h
        rw [abs_of_nonpos (by linarith : y ≤ 0),abs_of_nonpos (by linarith [h.2] : z-x ≤ 0)]
        linarith [h.1]
    have hb (z : ℝ) (hz : z ∈ S) : ‖deriv q z‖ ≤ ((9*C+1)*A/t)*|y| := by
      rw [(hq z).deriv,Real.norm_eq_abs]
      exact (curvature_narrow_derivative_bound w₁ w₂ _ hw₂ hW₂ x z).trans
        (mul_le_mul_of_nonneg_left (hs z hz) (by positivity))
    have he := (convex_Icc (min x (x+y)) (max x (x+y))).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (hq z).differentiableAt) hb
      (Set.mem_Icc.mpr ⟨min_le_left ..,le_max_left ..⟩)
      (Set.mem_Icc.mpr ⟨min_le_right ..,le_max_right ..⟩)
    have hq0 : q x = 0 := by simp [q]
    have hq1 : q (x+y) = w (x+y)-w x-w₁ x*y := by dsimp [q]; ring
    simpa only [hq0,hq1,sub_zero,add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← pow_two,sq_abs] using he
  · intro x y
    simpa only [add_sub_cancel_left] using curvature_narrow_derivative_bound w w₁ _ hw₁ hW₁ x (x+y)

end WindowTree
