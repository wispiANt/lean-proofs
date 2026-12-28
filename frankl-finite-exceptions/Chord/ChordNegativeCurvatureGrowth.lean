module

public import Chord.ChordNegativeCurvature
public import Chord.ChordKernelRatioBounds

@[expose] public section

/-! Polynomial growth bounds for the negative-half factors in the
second curvature integration-by-parts identity. -/

namespace Chord.AnalyticKernel

theorem negativeRatio_range {m a : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    0 < negativeRatio m a ∧ negativeRatio m a ≤ a := by
  have hg := g_pos m (neg_ne_zero.mpr ha.ne')
  have hi : integrand m (-a) < 0 := by
    unfold integrand
    exact mul_neg_of_pos_of_neg (Real.exp_pos _)
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)))
  have hp : 0 < negativeRatio m a := neg_pos.mpr (div_neg_of_pos_of_neg hg hi)
  have hb := (kernelRatio_halfLine_bounds false hm ha).1
  have he : |kernelRatio m (-a)| = negativeRatio m a :=
    abs_of_neg (neg_pos.mp hp)
  simp only [Bool.false_eq_true,ite_false] at hb
  rw [he] at hb
  exact ⟨hp,hb⟩

theorem negativeKernelQuotient_range {m a : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    0 < negativeKernelQuotient m a ∧ negativeKernelQuotient m a ≤ 1+a := by
  let Y := 1-Real.exp (-a)
  have hY : 0 < Y := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  obtain ⟨hP,hR⟩ := negativeRatio_range hm ha
  unfold negativeKernelQuotient
  change 0 < negativeRatio m a/Y ∧ negativeRatio m a/Y ≤ 1+a
  refine ⟨div_pos hP hY, (div_le_iff₀ hY).mpr (hR.trans ?_)⟩
  have he := Real.add_one_le_exp a
  have hInv : (1+a)/Real.exp a ≤ 1 := (div_le_one (Real.exp_pos a)).mpr (by linarith only [he])
  rw [div_eq_mul_inv,← Real.exp_neg] at hInv
  unfold Y
  linarith only [hInv]

theorem negativeRatio_derivative_bound {m a : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (ha : 0 < a) :
    |1+(1-m)*negativeRatio m a-negativeKernelQuotient m a| ≤ 2+2*a := by
  obtain ⟨hR₀,hR₁⟩ := negativeRatio_range hm ha
  obtain ⟨hQ₀,hQ₁⟩ := negativeKernelQuotient_range hm ha
  have hS := mul_le_mul_of_nonneg_right (show 1-m ≤ 1 from sub_le_self _ hm.1.le) hR₀.le
  have hS₀ := mul_nonneg (sub_nonneg.mpr hm.2.le) hR₀.le
  rw [one_mul] at hS
  exact abs_le.mpr ⟨by linarith only [hS₀,hQ₁,ha],by linarith only [hS,hR₁,hQ₀,ha]⟩

end Chord.AnalyticKernel
