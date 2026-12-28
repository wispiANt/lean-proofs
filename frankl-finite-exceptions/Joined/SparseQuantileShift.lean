module

public import Joined.SparseQuantileInvert
public import Joined.SplitQuantileInterface

@[expose] public section

/-! Turning the two tail comparisons into one quantile bracket. -/

open Set MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

theorem split_normal_lower_tail_reflection (x : ℝ) :
    (gaussianReal 0 1).real (Iic x) = (gaussianReal 0 1).real (Ioi (-x)) := by
  have hmap : (gaussianReal 0 1).map (fun t : ℝ => -t) = (gaussianReal 0 1) := by
    simpa using (gaussianReal_map_neg (μ := (0:ℝ)) (v := 1))
  have hpre : (fun t : ℝ => -t) ⁻¹' Ici (-x) = Iic x := by
    ext t
    simp
  have he : (gaussianReal 0 1) (Ici (-x)) = (gaussianReal 0 1) (Iic x) := by
    nth_rw 1 [← hmap]
    rw [Measure.map_apply (by fun_prop) measurableSet_Ici,hpre]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h'' : (gaussianReal 0 1) (Ici (-x)) = (gaussianReal 0 1) (Ioi (-x)) := (measure_congr Ioi_ae_eq_Ici).symm
  rw [measureReal_def,measureReal_def,← he,h'']

private theorem normalTail_kernel (a : ℝ) :
    (gaussianReal 0 1).real (Ioi a) = (1/Real.sqrt (2*Real.pi))*splitGaussianTail a := by
  have hc (x : ℝ) :
      gaussianPDFReal 0 1 x = (1/Real.sqrt (2*Real.pi))*splitGaussianKernel x := by
    simp [gaussianPDFReal_def,splitGaussianKernel,neg_div]
  rw [measureReal_def,gaussianReal_apply_eq_integral _ one_ne_zero,ENNReal.toReal_ofReal]
  · simp_rw [hc]
    exact integral_const_mul _ _
  · exact integral_nonneg (gaussianPDFReal_nonneg _ _)

private theorem normalTail_pos (a : ℝ) : 0 < (gaussianReal 0 1).real (Ioi a) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  simp [Real.volume_Ioi] at hv

/-- A small shift absorbs the exponential error in a Gaussian-tail
comparison, including when the lower endpoint crosses zero. -/
theorem split_normal_shift_buffer :
    ∃ c : ℝ, 0 < c ∧ ∀ (a t e : ℝ), 0 ≤ a → 0 ≤ t → t ≤ (1+a)/2 →
      e < c*(1+a)*t/2 →
      (gaussianReal 0 1).real (Ioi (a+t)) < Real.exp (-e)*(gaussianReal 0 1).real (Ioi a) ∧
        Real.exp e*(gaussianReal 0 1).real (Ioi a) < (gaussianReal 0 1).real (Ioi (a-t)) := by
  obtain ⟨c,hc,hcontract⟩ := splitGaussian_tail_contract_signed
  refine ⟨c,hc,?_⟩
  intro a t e ha ht ht' he
  have hshift (x t : ℝ) (hx : -1 ≤ x) (ht : 0 ≤ t) :
      (gaussianReal 0 1).real (Ioi (x+t)) ≤ Real.exp (-(c*(1+max x 0)*t))*(gaussianReal 0 1).real (Ioi x) := by
    simp_rw [normalTail_kernel]
    have h := mul_le_mul_of_nonneg_left (hcontract x t hx ht)
      (show 0 ≤ 1/Real.sqrt (2*Real.pi) by positivity)
    convert h using 1
    ring
  have hA : 0 ≤ c*(1+a)*t := by positivity
  have hu : (gaussianReal 0 1).real (Ioi (a+t)) < Real.exp (-e)*(gaussianReal 0 1).real (Ioi a) := by
    refine (hshift a t (by linarith) ht).trans_lt ?_
    rw [max_eq_left ha]
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by linarith)) (normalTail_pos a)
  have ha' : -1 ≤ a-t := by linarith
  have hr : (1+a)/2 ≤ 1+max (a-t) 0 := by linarith [le_max_left (a-t) 0]
  have hl := hshift (a-t) t ha' ht
  rw [sub_add_cancel] at hl
  have hdom : e < c*(1+max (a-t) 0)*t := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hc.le) ht
    linarith
  have hl' : Real.exp e * (gaussianReal 0 1).real (Ioi a) ≤
      Real.exp (e-(c*(1+max (a-t) 0)*t))*(gaussianReal 0 1).real (Ioi (a-t)) := by
    rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)
  exact ⟨hu,hl'.trans_lt (by
    have h := mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (sub_neg.mpr hdom)) (normalTail_pos (a-t))
    rwa [Real.exp_zero,one_mul] at h)⟩

private theorem quantile_right_implications (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (z : ℝ) (k : ℕ) :
    (ν.real (Ici k) < (gaussianReal 0 1).real (Ioi z) → gaussianNatQuantile ν z ≤ k) ∧
      ((gaussianReal 0 1).real (Ioi z) < ν.real (Ici k) → k ≤ gaussianNatQuantile ν z) := by
  cases k with
  | zero =>
    have hzero : Ici (0 : ℕ) = univ := Set.eq_univ_of_forall fun n => Nat.zero_le n
    rw [hzero]
    have hle : (gaussianReal 0 1).real (Ioi z) ≤ ν.real univ := by
      simpa [measureReal_def] using (measureReal_mono (μ := (gaussianReal 0 1)) (subset_univ (Ioi z)))
    exact ⟨fun h => False.elim ((not_lt_of_ge hle) h),fun _ => Nat.zero_le _⟩
  | succ k =>
    have he : Ici (k+1) = Ioi k := by ext n; simp
    rw [he]
    exact ⟨fun h => ((gaussianNatQuantile_le_iff_tail ν z k).mpr h.le).trans k.le_succ,
      fun h => Nat.succ_le_of_lt (lt_of_not_ge fun hh =>
        not_le_of_gt h ((gaussianNatQuantile_le_iff_tail ν z k).mp hh))⟩

/-- If the appropriate count tail lies between the shifted Gaussian
tails, the count quantile cannot cross the corresponding lattice point. -/
theorem split_quantile_from_shifted_tails (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (z x t : ℝ) (k : ℕ)
    (hupper : 0 ≤ x → (gaussianReal 0 1).real (Ioi (x+t)) < ν.real (Ici k) ∧
      ν.real (Ici k) < (gaussianReal 0 1).real (Ioi (x-t)))
    (hlower : x ≤ 0 → (gaussianReal 0 1).real (Iic (x-t)) < ν.real (Iic k) ∧
      ν.real (Iic k) < (gaussianReal 0 1).real (Iic (x+t))) :
    (z < x-t → gaussianNatQuantile ν z ≤ k) ∧
      (x+t < z → k ≤ gaussianNatQuantile ν z) := by
  rcases le_total 0 x with hx|hx
  · have ⟨hl,hu⟩ := hupper hx
    have hc := quantile_right_implications ν z k
    exact ⟨fun hz => hc.1 (hu.trans_le (measureReal_mono (Ioi_subset_Ioi hz.le))),
      fun hz => hc.2 ((measureReal_mono (Ioi_subset_Ioi hz.le)).trans_lt hl)⟩
  · have ⟨hl,hu⟩ := hlower hx
    constructor
    · intro hz
      apply (gaussianNatQuantile_le ν z k).mpr
      rw [cdf_eq_real]
      exact (measureReal_mono (Iic_subset_Iic.mpr hz.le)).trans hl.le
    · intro hz
      apply (lt_of_not_ge ?_).le
      intro hh
      have hk := (gaussianNatQuantile_le ν z k).mp hh
      rw [cdf_eq_real] at hk
      exact not_le_of_gt (hu.trans_le (measureReal_mono (Iic_subset_Iic.mpr hz.le))) hk

end Diffuse
