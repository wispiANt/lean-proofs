module

public import Chord.TiltKernelComparison
public import Chord.AnalyticKernel

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Chord

noncomputable def tiltPrimitive (μ ρ : Measure ℝ) (b m L s : ℝ) : ℝ :=
  1+∫ t in 0..s, (1-Real.exp (-t))*mgf (crossingCoordinate b m) (crossingMeasure μ ρ b) t/L

theorem tiltPrimitive_zero (μ ρ : Measure ℝ) (b m L : ℝ) :
    tiltPrimitive μ ρ b m L 0 = 1 := by simp [tiltPrimitive]

theorem hasDerivAt_tiltPrimitive (μ ρ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) (b m L s : ℝ) :
    HasDerivAt (tiltPrimitive μ ρ b m L)
      ((1-Real.exp (-s))*mgf (crossingCoordinate b m) (crossingMeasure μ ρ b) s/L) s := by
  let C := mgf (crossingCoordinate b m) (crossingMeasure μ ρ b)
  have hC : Continuous C := by
    have ha := ae_crossingCoordinate_mem μ ρ hμ b m
    have hb : ∀ᵐ q ∂crossingMeasure μ ρ b, |crossingCoordinate b m q| ≤ 1+|m| := by
      filter_upwards [ha] with q hq
      exact abs_le.mpr ⟨by linarith only [hq.1, le_abs_self m],
        by linarith only [hq.2, neg_abs_le m]⟩
    exact continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_mgf_of_ae_bounded (measurable_crossingCoordinate b m).aemeasurable hb s).continuousAt
  have hi : Continuous (fun s : ℝ => (1-Real.exp (-s))*C s/L) :=
    ((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).mul hC).div_const L
  exact (intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 s)
    hi.aestronglyMeasurable.stronglyMeasurableAtFilter hi.continuousAt).const_add 1

theorem tiltPrimitive_ge_one (μ ρ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ρ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {b m L : ℝ} (hL : 0 < L) (s : ℝ) :
    1 ≤ tiltPrimitive μ ρ b m L s := by
  let M := tiltPrimitive μ ρ b m L
  have hderiv (t : ℝ) := hasDerivAt_tiltPrimitive μ ρ hμ b m L t
  have dM : Differentiable ℝ M := fun t => (hderiv t).differentiableAt
  have h₀ : M 0 = 1 := tiltPrimitive_zero μ ρ b m L
  by_cases hs : 0 ≤ s
  · have hmono : MonotoneOn M (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _) dM.continuous.continuousOn
        dM.differentiableOn
      intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (show 0 < t from ht).le))) mgf_nonneg) hL.le
    simpa only [h₀] using hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  · have hanti : AntitoneOn M (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic _) dM.continuous.continuousOn
        dM.differentiableOn
      intro t ht
      rw [interior_Iic] at ht
      rw [(hderiv t).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (neg_nonneg.mpr (show t < 0 from ht).le)))
        mgf_nonneg) hL.le
    have h : s ≤ 0 := le_of_lt (lt_of_not_ge hs)
    simpa only [h₀] using hanti (Set.mem_Iic.mpr h) (Set.mem_Iic.mpr le_rfl) h

theorem tiltPrimitive_compare {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {b m p L : ℝ}
    (hm : (∫ y, y ∂μ) = m)
    (hc : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = p-L*(y-m)) (hL : 0 < L) :
    let ρ := iidSumLaw n μ
    let M := mgf (fun y => y-m) μ
    let K := tiltPrimitive μ ρ b m L
    let U (s : ℝ) := 1+(∫ y, (y-m)^2 ∂μ)*AnalyticKernel.g m s
    (∀ s ≥ 0, K s ≤ M s ∧ K s ≤ U s) ∧
    (∀ s ≤ 0, M s ≤ K s ∧ U s ≤ K s) := by
  let ρ := iidSumLaw n μ
  let M := mgf (fun y => y-m) μ
  let K := tiltPrimitive μ ρ b m L
  let v := ∫ y, (y-m)^2 ∂μ
  let U (s : ℝ) := 1+v*AnalyticKernel.g m s
  have hK (s : ℝ) := hasDerivAt_tiltPrimitive μ ρ hμ b m L s
  have hU (s : ℝ) : HasDerivAt U (v*((1-Real.exp (-s))*Real.exp ((1-m)*s))) s := by
    have h := ((AnalyticKernel.hasDerivAt_g m s).const_mul v).const_add 1
    have he : AnalyticKernel.integrand m s = (1-Real.exp (-s))*Real.exp ((1-m)*s) := by
      rw [AnalyticKernel.integrand, mul_sub, sub_mul, one_mul, mul_one, ← Real.exp_add, ← Real.exp_add]
      rw [show -m*s+s = (1-m)*s by ring, show -s+(1-m)*s = -m*s by ring]
    rwa [he] at h
  have hM (s : ℝ) := hasDerivAt_centered_mgf_ordered μ hμ hm s
  have h0M : M 0 - K 0 = 0 := by simp [M, K, tiltPrimitive_zero]
  have h0U : U 0 - K 0 = 0 := by simp [U, K, tiltPrimitive_zero, AnalyticKernel.g]
  have hmonoM : Monotone (M-K) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((hM s).sub (hK s)).differentiableAt
    · intro s
      rw [((hM s).sub (hK s)).deriv, ← (hM s).deriv]
      rw [sub_nonneg, div_le_iff₀ hL, mul_comm _ L]
      exact (crossing_mgf_derivative_comparisons μ hμ hm hc s).1
  have hmonoU : Monotone (U-K) := by
    apply monotone_of_deriv_nonneg
    · exact fun s => ((hU s).sub (hK s)).differentiableAt
    · intro s
      rw [((hU s).sub (hK s)).deriv, sub_nonneg, div_le_iff₀ hL]
      have he := crossing_mgf_bernoulli_le μ hμ hm hc s
      simpa only [v, mul_assoc, mul_left_comm, mul_comm] using he
  constructor
  · intro s hs
    have h₁ := hmonoM hs
    have h₂ := hmonoU hs
    change M 0-K 0 ≤ M s-K s at h₁
    change U 0-K 0 ≤ U s-K s at h₂
    exact ⟨sub_nonneg.mp (h0M ▸ h₁), sub_nonneg.mp (h0U ▸ h₂)⟩
  · intro s hs
    have h₁ := hmonoM hs
    have h₂ := hmonoU hs
    change M s-K s ≤ M 0-K 0 at h₁
    change U s-K s ≤ U 0-K 0 at h₂
    exact ⟨sub_nonpos.mp (h0M ▸ h₁), sub_nonpos.mp (h0U ▸ h₂)⟩

theorem tiltPrimitive_compare_strict {n : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, y ∈ Set.Icc (0 : ℝ) 1) {b m p L : ℝ}
    (hm : (∫ y, y ∂μ) = m)
    (hc : ∀ᵐ y ∂μ, iidLowerTail n μ (b-y) = p-L*(y-m)) (hL : 0 < L)
    (hnon : ¬ ∀ᵐ y ∂μ, y = m)
    (hnBern : ¬ ∀ᵐ y ∂μ, y ∈ ({0,1} : Set ℝ)) :
    let M := mgf (fun y => y-m) μ
    let K := tiltPrimitive μ (iidSumLaw n μ) b m L
    (∀ s > 0, K s < M s) ∧ (∀ s < 0, M s < K s) := by
  let ρ := iidSumLaw n μ
  let M := mgf (fun y => y-m) μ
  let K := tiltPrimitive μ ρ b m L
  have hD (s : ℝ) : HasDerivAt (M-K)
      (deriv M s - (1-Real.exp (-s))*mgf (crossingCoordinate b m) (crossingMeasure μ ρ b) s/L) s :=
    ((hasDerivAt_centered_mgf_ordered μ hμ hm s).congr_deriv
      (hasDerivAt_centered_mgf_ordered μ hμ hm s).deriv.symm).sub
        (hasDerivAt_tiltPrimitive μ ρ hμ b m L s)
  have hzero : M 0-K 0 = 0 := by simp [M, K, tiltPrimitive_zero]
  have hdp (s : ℝ) (hs : s ≠ 0) : 0 < deriv (M-K) s := by
    rw [(hD s).deriv, sub_pos, div_lt_iff₀ hL, mul_comm _ L]
    exact (crossing_mgf_derivative_comparisons μ hμ hm hc s).2 hs hL hnon hnBern
  have hmonoPos : StrictMonoOn (M-K) (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun s _ => (hD s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact hdp s (show 0 < s from hs).ne'
  have hmonoNeg : StrictMonoOn (M-K) (Set.Iic 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic _)
    · exact fun s _ => (hD s).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Iic] at hs
      exact hdp s (show s < 0 from hs).ne
  constructor
  · intro s hs
    have h := hmonoPos (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs
    change M 0-K 0 < M s-K s at h
    exact sub_pos.mp (hzero ▸ h)
  · intro s hs
    have h := hmonoNeg (Set.mem_Iic.mpr hs.le) (Set.mem_Iic.mpr le_rfl) hs
    change M s-K s < M 0-K 0 at h
    exact sub_neg.mp (hzero ▸ h)

end Chord
