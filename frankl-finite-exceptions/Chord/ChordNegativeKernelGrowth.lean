module

public import Chord.ChordNegativeMomentGrowth
public import Chord.ChordCurveIntegrationBounds
public import Chord.ChordTauArgumentDerivative

@[expose] public section

/-! Polynomial growth of the elementary coefficients used by the
negative curvature identities. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel.NegativeMomentGrowth

theorem ratio {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    NegativeMomentGrowth (negativeRatio m) := by
  have hM := measurable_kernelRatio m
  refine ⟨by unfold negativeRatio; fun_prop,1,1,zero_le_one,?_⟩
  intro a ha
  obtain ⟨h₀,h₁⟩ := negativeRatio_range hm ha
  rw [abs_of_pos h₀,one_mul,pow_one]
  exact h₁.trans (le_add_of_nonneg_left zero_le_one)

theorem quotient {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) :
    NegativeMomentGrowth (negativeKernelQuotient m) := by
  have hM := (ratio hm).1
  refine ⟨by unfold negativeKernelQuotient; fun_prop,1,1,zero_le_one,?_⟩
  intro a ha
  obtain ⟨h₀,h₁⟩ := negativeKernelQuotient_range hm ha
  simpa only [abs_of_pos h₀,one_mul,pow_one] using h₁

theorem j {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (δ : ℝ) :
    NegativeMomentGrowth (fun a => curveJ m δ (-a)) := by
  have hM := measurable_kernelRatio m
  refine ⟨by unfold curveJ; fun_prop,1+|δ|,1,by positivity,?_⟩
  intro a ha
  have h := curveJ_abs_le_linear false (δ := δ) hm ha
  simp only [Bool.false_eq_true,ite_false] at h
  rw [pow_one]
  nlinarith only [h,abs_nonneg δ]

theorem tau {d : ℕ} (hd : 0 < d) (m : ℝ) {V : ℝ} (hV : 0 < V) :
    NegativeMomentGrowth (fun a => curveTau d m V (-a)) := by
  have hg : Continuous (g m) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g m s).continuousAt
  have hN : Continuous (curveDenominator d m V) := by unfold curveDenominator; fun_prop
  have hτ : Continuous (curveTau d m V) :=
    hg.div hN (fun a => (curveDenominator_pos d m a hV.le).ne')
  refine ⟨hτ.measurable.comp measurable_neg,(d : ℝ)/V,0,by positivity,?_⟩
  intro a _
  obtain ⟨ha,hb,_⟩ := curveTau_range_bounds hd m (-a) hV
  simpa only [abs_of_nonneg ha,pow_zero,mul_one] using hb

theorem w {d : ℕ} (hd : 0 < d) (m : ℝ) {V : ℝ} (hV : 0 < V) :
    NegativeMomentGrowth (fun a => curveW d m V (-a)) :=
  (constant ((1+1/(d : ℝ))*V)).mul (tau hd m hV)

theorem y : NegativeMomentGrowth (fun a => 1-Real.exp (-a)) := by
  refine ⟨by fun_prop,1,0,zero_le_one,?_⟩
  intro a ha
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)
  rw [abs_of_nonneg (sub_nonneg.mpr h),pow_zero,mul_one]
  exact sub_le_self _ (Real.exp_pos _).le

theorem ratio_mul_jDerivative {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (δ : ℝ) :
    NegativeMomentGrowth (fun a => negativeRatio m a*negativeJDerivative m δ a) := by
  have hR := (ratio hm).1
  have hQ := (quotient hm).1
  have hJ : Measurable (negativeJDerivative m δ) := by unfold negativeJDerivative; fun_prop
  exact ⟨hR.mul hJ,5+6*|δ|,2,by positivity,fun a ha => negativeRatio_mul_negativeJDerivative_bound hm ha⟩

end Chord.AnalyticKernel.NegativeMomentGrowth
