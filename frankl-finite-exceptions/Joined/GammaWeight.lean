module

public import Joined.GammaPair

@[expose] public section

/-! A strictly decreasing gamma weight reweights the single crossing. -/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Diffuse

private theorem gamma_positive_integral {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ x > 0, 0 ≤ f x) {x : ℝ} (hx : 0 < x) (hp : 0 < f x) :
    0 < ∫ t in Ioi 0, f t := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ hi).mpr
  · have ho := hc.isOpen_inter_preimage isOpen_Ioi (isOpen_Ioi (a := (0 : ℝ)))
    exact (ho.measure_pos volume ⟨x, hx, hp⟩).trans_le
      (measure_mono (fun z hz => ⟨ne_of_gt hz.2, hz.1⟩))
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact hn t ht

private theorem gammaCrosses (b : ℝ) (hb : b = Real.log 2) :
    ∃ c > 0, gammaLogRatio b c = 0 := by
  have hp : ∃ x > 0, 0 < gammaLogRatio b x := by
    by_contra! hn
    have hseg := gammaLogRatio_segment b (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    have hf : gammaLogRatio b 1 < 0 := hseg.trans_le
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hn 2 (by norm_num)))
    have hh := gamma_positive_integral (gammaDifference_continuous b).neg
      (gammaDifference_integrable b (hb ▸ Real.log_pos (by norm_num))).neg
      (fun t ht => neg_nonneg.mpr (le_of_not_gt (fun h => not_lt_of_ge (hn t ht)
        ((gammaDifference_sign b ht).1.mp h))))
      (by norm_num : (0 : ℝ) < 1)
      (neg_pos.mpr ((gammaDifference_sign b (by norm_num : (0 : ℝ) < 1)).2.mpr hf))
    change 0 < ∫ t in Ioi (0 : ℝ), -gammaDifference b t at hh
    rw [integral_neg, hb, gammaDifference_integral_zero, neg_zero] at hh
    exact (lt_irrefl _ hh)
  have hn : ∃ x > 0, gammaLogRatio b x < 0 := by
    by_contra! hp
    have hseg := gammaLogRatio_segment b (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
    have hf : 0 < gammaLogRatio b 2 := by linarith [hp 1 (by norm_num)]
    have hh := gamma_positive_integral (gammaDifference_continuous b)
      (gammaDifference_integrable b (hb ▸ Real.log_pos (by norm_num)))
      (fun t ht => le_of_not_gt (fun h => not_lt_of_ge (hp t ht)
        ((gammaDifference_sign b ht).2.mp h)))
      (by norm_num : (0 : ℝ) < 2)
      ((gammaDifference_sign b (by norm_num : (0 : ℝ) < 2)).1.mpr hf)
    rw [hb, gammaDifference_integral_zero] at hh
    exact (lt_irrefl _ hh)
  obtain ⟨u, hu, huf⟩ := hn
  obtain ⟨v, hv, hvf⟩ := hp
  have huv : u < v := by
    rcases lt_trichotomy u v with h | rfl | h
    · exact h
    · linarith
    · have hh := gammaLogRatio_segment b hv h
      have hneg := mul_neg_of_pos_of_neg (div_pos hv hu) huf
      linarith
  have hc : ContinuousOn (gammaLogRatio b) (Icc u v) :=
    fun x hx => (gammaLogRatio_cont_at_pos (hu.trans_le hx.1)).continuousWithinAt
  obtain ⟨c, hc, hf⟩ := intermediate_value_Icc huv.le hc (show 0 ∈ Icc _ _ from ⟨huf.le, hvf.le⟩)
  exact ⟨c, hu.trans_le hc.1, hf⟩

def gammaWeight (ρ x : ℝ) := Real.exp (-ρ * gammaPhase (gammaUpper x))

private theorem gammaWeight_pos (ρ x : ℝ) : 0 < gammaWeight ρ x := Real.exp_pos _

private theorem gammaWeight_le_one {ρ : ℝ} (hρ : 0 ≤ ρ) {x : ℝ} (hx : 0 < x) :
    gammaWeight ρ x ≤ 1 := by
  unfold gammaWeight
  apply Real.exp_le_one_iff.mpr
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ)
  unfold gammaPhase
  have h := Real.log_le_sub_one_of_pos (zero_lt_one.trans (gammaUpper_gt_one hx))
  linarith

private theorem gammaWeight_continuous (ρ : ℝ) : ContinuousOn (gammaWeight ρ) (Ioi 0) := by
  intro x hx
  have hu := (gammaUpper_hasDeriv hx).continuousAt
  have hf : ContinuousAt (fun y => gammaPhase (gammaUpper y)) x := by
    unfold gammaPhase
    exact (hu.sub continuousAt_const).sub
      ((Real.continuousAt_log (zero_lt_one.trans (gammaUpper_gt_one hx)).ne').comp hu)
  exact (Real.continuous_exp.continuousAt.comp (hf.const_mul (-ρ))).continuousWithinAt

private theorem gammaWeight_strictAnti {ρ : ℝ} (hρ : 0 < ρ) : StrictAntiOn (gammaWeight ρ) (Ioi 0) := by
  intro x hx y hy hxy
  have hU := gammaUpper_strictMono (Ioi_subset_Ici_self hx) (Ioi_subset_Ici_self hy) hxy
  exact Real.exp_lt_exp.mpr (mul_lt_mul_of_neg_left
    (gammaPhase_strictMono (gammaUpper_gt_one hx) (gammaUpper_gt_one hy) hU) (neg_lt_zero.mpr hρ))

theorem gammaWeight_mul_integrable {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IntegrableOn (fun x => gammaWeight ρ x * gammaDifference (Real.log 2) x) (Ioi 0) := by
  have hD := gammaDifference_integrable (Real.log 2) (Real.log_pos (by norm_num))
  refine hD.norm.mono' ((gammaWeight_continuous ρ).mul (gammaDifference_continuous _)
    |>.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
  rw [norm_mul, Real.norm_of_nonneg (gammaWeight_pos ρ t).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (gammaWeight_le_one hρ ht)

theorem gammaWeight_single_crossing {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ x in Ioi 0, gammaWeight ρ x * gammaDifference (Real.log 2) x) < 0 := by
  let b := Real.log 2
  let D := gammaDifference b
  let W := gammaWeight ρ
  obtain ⟨c, hc, hcf⟩ := gammaCrosses b rfl
  have hsignL (t : ℝ) (ht : 0 < t) (htc : t < c) : D t < 0 := by
    have h := gammaLogRatio_segment b ht htc
    rw [hcf, mul_zero] at h
    exact (gammaDifference_sign b ht).2.mpr h
  have hsignR (t : ℝ) (hct : c < t) : 0 < D t := by
    have ht := hc.trans hct
    have h := gammaLogRatio_segment b hc hct
    rw [hcf] at h
    exact (gammaDifference_sign b ht).1.mpr (pos_of_mul_pos_right h (div_nonneg hc.le ht.le))
  have hcont : ContinuousOn (fun t => (W c - W t) * D t) (Ioi 0) :=
    (continuousOn_const.sub (gammaWeight_continuous ρ)).mul (gammaDifference_continuous b)
  have hiD := gammaDifference_integrable b (Real.log_pos (by norm_num))
  have hiW := gammaWeight_mul_integrable hρ.le
  have hdiff : IntegrableOn (fun t => (W c - W t) * D t) (Ioi 0) := by
    simp only [sub_mul]
    exact (hiD.const_mul (W c)).sub hiW
  have hmono := gammaWeight_strictAnti hρ
  have hh : 0 < ∫ t in Ioi 0, (W c - W t) * D t := by
    apply gamma_positive_integral hcont hdiff _ (show 0 < c + 1 by linarith) ?_
    · intro t ht
      rcases lt_trichotomy t c with h | rfl | h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono ht hc h).le) (hsignL _ ht h).le
      · simp
      · exact mul_nonneg (sub_nonneg.mpr (hmono hc ht h).le) (hsignR _ h).le
    · have h : c < c + 1 := by linarith
      exact mul_pos (sub_pos.mpr (hmono hc (hc.trans h) h)) (hsignR _ h)
  simp only [sub_mul] at hh
  rw [integral_sub (hiD.const_mul (W c)) hiW, integral_const_mul,
    gammaDifference_integral_zero, mul_zero, zero_sub] at hh
  exact neg_pos.mp hh

end Diffuse
