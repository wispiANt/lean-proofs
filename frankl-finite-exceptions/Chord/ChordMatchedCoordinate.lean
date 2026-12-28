module

public import Chord.MatchedKernelConcavity
public import Chord.ChordNegativeKernelGrowth

@[expose] public section

open Set

namespace Chord

theorem measurable_halfKernelInverse {m : ℝ} (hm : 0 < m) :
    Measurable (halfKernelInverse hm) := by
  apply Monotone.measurable
  intro a b hab
  by_cases ha : 0 < a
  · exact (halfKernelInverse_strictMonoOn hm).monotoneOn ha (ha.trans_le hab) hab
  · rw [halfKernelInverse,dite_eq_right ha]
    by_cases hb : 0 < b
    · exact (halfKernelInverse_spec hm hb).1.le
    · rw [halfKernelInverse,dite_eq_right hb]

theorem matchedPositiveEndpoint_strictMonoOn {m : ℝ} (hm : m < 1) :
    StrictMonoOn (matchedPositiveEndpoint hm) (Ioi 0) :=
  (halfKernelInverse_strictMonoOn (sub_pos.mpr hm)).comp
    ((halfKernel_strictMonoOn m).mono Ioi_subset_Ici_self)
    (fun _ ha => halfKernel_pos m ha)

theorem matchedPositiveEndpoint_pos_le {m a : ℝ} (hm : m < 1) (hhalf : m ≤ 1/2)
    (ha : 0 < a) :
    0 < matchedPositiveEndpoint hm a ∧ matchedPositiveEndpoint hm a ≤ a := by
  obtain ⟨hP,h⟩ := halfKernelInverse_spec (sub_pos.mpr hm) (halfKernel_pos m ha)
  refine ⟨hP,?_⟩
  apply (halfKernel_strictMonoOn (1-m)).le_iff_le hP.le ha.le |>.mp
  change halfKernel (1-m) (matchedPositiveEndpoint hm a) ≤ halfKernel (1-m) a
  rw [show halfKernel (1-m) (matchedPositiveEndpoint hm a) = halfKernel m a from h]
  unfold halfKernel
  refine intervalIntegral.integral_mono_on ha.le
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  intro r hr
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hhalf]) hr.1))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr.1)))

namespace AnalyticKernel

theorem NegativeMomentGrowth.matchedPositiveEndpoint {m : ℝ} (hm : m < 1)
    (hhalf : m ≤ 1/2) : NegativeMomentGrowth (matchedPositiveEndpoint hm) := by
  have hm₁ : Continuous (halfKernel m) :=
    continuous_iff_continuousAt.mpr fun a => (hasDerivAt_halfKernelSlope_input m a).continuousAt
  refine ⟨(measurable_halfKernelInverse (sub_pos.mpr hm)).comp hm₁.measurable,
    1,1,zero_le_one,?_⟩
  intro a ha
  obtain ⟨hpos,hle⟩ := matchedPositiveEndpoint_pos_le hm hhalf ha
  simpa only [abs_of_pos hpos,one_mul,pow_one] using hle.trans (le_add_of_nonneg_left zero_le_one)

theorem negativeVarianceCoordinate_strictMonoOn {d : ℕ} (m : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    StrictMonoOn (fun a => curveTau d m V (-a)) (Ioi 0) := by
  intro a ha b hb hab
  let v := V/(d : ℝ)
  have hv : 0 ≤ v := div_nonneg hV (Nat.cast_nonneg _)
  have h : halfKernel m a < halfKernel m b :=
    (halfKernel_strictMonoOn m) (mem_Ioi.mp ha).le (mem_Ioi.mp hb).le hab
  change g m (-a)/(1+v*g m (-a)) < g m (-b)/(1+v*g m (-b))
  rw [← halfKernel_eq_g_neg m a,← halfKernel_eq_g_neg m b]
  rw [div_lt_div_iff₀ (by have := halfKernel_pos m ha; positivity)
    (by have := halfKernel_pos m hb; positivity)]
  nlinarith only [h]

theorem negativeVarianceCoordinate_range {d : ℕ} (hd : 0 < d) (m : ℝ) {V a : ℝ}
    (hV : 0 < V) (ha : 0 < a) :
    curveTau d m V (-a) ∈ Ioo 0 (1/(V/(d : ℝ))) := by
  let v := V/(d : ℝ)
  have hv : 0 < v := div_pos hV (Nat.cast_pos.mpr hd)
  have hg := g_pos m (neg_ne_zero.mpr ha.ne')
  have hn : 0 < 1+v*g m (-a) := by positivity
  change 0 < g m (-a)/(1+v*g m (-a)) ∧ g m (-a)/(1+v*g m (-a)) < 1/v
  refine ⟨div_pos hg hn,(div_lt_div_iff₀ hn hv).mpr ?_⟩
  ring_nf
  linarith

theorem varianceInverse_strictMonoOn {v : ℝ} (hv : 0 < v) :
    StrictMonoOn (fun t => t/(1-v*t)) (Ioo 0 (1/v)) := by
  intro a ha b hb hab
  have ha' : 0 < 1-v*a := by
    have h := (lt_div_iff₀ hv).mp ha.2
    nlinarith only [h]
  have hb' : 0 < 1-v*b := by
    have h := (lt_div_iff₀ hv).mp hb.2
    nlinarith only [h]
  exact (div_lt_div_iff₀ ha' hb').mpr (by nlinarith only [hab])

theorem varianceInverse_pos {v t : ℝ} (hv : 0 < v) (ht : t ∈ Ioo 0 (1/v)) :
    0 < t/(1-v*t) := by
  have h := (lt_div_iff₀ hv).mp ht.2
  exact div_pos ht.1 (by nlinarith only [h])

theorem varianceInverse_tau {d : ℕ} {m V a : ℝ} (hV : 0 ≤ V) :
    let v := V/(d : ℝ)
    let τ := curveTau d m V (-a)
    τ/(1-v*τ) = halfKernel m a := by
  intro v τ
  have hD := curveDenominator_pos d m (-a) hV
  let g₀ := g m (-a)
  change 0 < 1+v*g₀ at hD
  change (g₀/(1+v*g₀))/(1-v*(g₀/(1+v*g₀))) = halfKernel m a
  rw [halfKernel_eq_g_neg]
  have he : 1-v*(g₀/(1+v*g₀)) = 1/(1+v*g₀) := by
    field_simp [hD.ne']
    ring
  rw [he,one_div,div_inv_eq_mul,div_mul_cancel₀ _ hD.ne']

end AnalyticKernel
end Chord
