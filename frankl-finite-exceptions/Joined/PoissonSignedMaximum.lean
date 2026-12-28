module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Joined.PoissonGaussianPart
public import Joined.PoissonMaximumVariation
public import Joined.PoissonSignedPerturbation

@[expose] public section

/-! A single variational inequality for simultaneous signed changes of
the jump intensity and the threshold. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

private theorem cdf_average_continuous (P Q : ProbabilityMeasure ℝ)
    (h : Continuous (cdf (P : Measure ℝ))) :
    Continuous (fun x : ℝ => ∫ w, cdf (P : Measure ℝ) (x-w) ∂(Q : Measure ℝ)) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := fun _ => (1:ℝ))
  · exact Eventually.of_forall fun y =>
      (h.comp (show Continuous (fun w : ℝ => y-w) by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall fun y => ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  · exact integrable_const _
  · exact ae_of_all _ fun w => (h.comp (show Continuous (fun y : ℝ => y-w) by fun_prop)).continuousAt

set_option maxHeartbeats 850000 in
theorem poisson_maximum_signed_direction (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (d : ℝ) (hd : 0 < d) (hmax : poissonMaximizes κ P d)
    (Qp Qm : ProbabilityMeasure ℝ)
    (hQp : (Qp : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (hQm : (Qm : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (rp rm : ℝ≥0) (δ f : ℝ)
    (hAllowed : ∀ᶠ t in 𝓝[>] (0:ℝ), poissonAddedComponent (t*(rm:ℝ)).toNNReal Qm ≤ κ)
    (hDiff : δ = 0 ∨ (Continuous (cdf (P : Measure ℝ)) ∧
      HasDerivAt (cdf (P : Measure ℝ)) f (-d))) :
    let F := cdf (P : Measure ℝ)
    let m := poissonAddedMean rp Qp-poissonAddedMean rm Qm+δ
    (rp:ℝ)*((∫ w,F (-d-w) ∂(Qp : Measure ℝ))-F (-d))-
      (rm:ℝ)*((∫ w,F (-d-w) ∂(Qm : Measure ℝ))-F (-d))-δ*f ≤
      max (-poissonSlopeLo d*m) (-poissonSlopeHi d*m) := by
  intro F m
  let b := -d
  let m₀ := poissonAddedMean rp Qp-poissonAddedMean rm Qm
  let y (t : ℝ) := b-t*δ
  let A (x : ℝ) :=
    (rp:ℝ)*((∫ w,F (x-w) ∂(Qp : Measure ℝ))-F x) -
      (rm:ℝ)*((∫ w,F (x-w) ∂(Qm : Measure ℝ))-F x)
  let C := 3*(rp:ℝ)^2+11*(rm:ℝ)^2+24*(rp:ℝ)*(rm:ℝ)
  let D (t : ℝ) := (F (y t)-F b)/t
  have hA : Tendsto (A ∘ y) (𝓝[>] (0:ℝ)) (𝓝 (A b)) := by
    rcases hDiff with hz|⟨hc,_⟩
    · have he : A ∘ y = fun _ => A b := by funext t; simp [y,hz]
      rw [he]
      exact tendsto_const_nhds
    · have hAC : Continuous A := (((cdf_average_continuous P Qp hc).sub hc).const_mul _).sub
        (((cdf_average_continuous P Qm hc).sub hc).const_mul _)
      have hy : Continuous y := by unfold y; fun_prop
      have h := (hAC.comp hy).continuousAt (x := (0:ℝ))
      simpa only [Function.comp_apply,y,zero_mul,sub_zero] using
        h.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 (-δ*f)) := by
    rcases hDiff with hz|⟨_,hdF⟩
    · simpa only [D,y,hz,mul_zero,sub_zero,sub_self,zero_div,neg_zero,zero_mul] using
        (tendsto_const_nhds (x := (0:ℝ)) (f := 𝓝[>] (0:ℝ)))
    · have hy : HasDerivAt y (-δ) 0 := by
        have hh : HasDerivAt (fun t : ℝ => t*δ) δ 0 := by
          simpa only [id_eq,one_mul] using (hasDerivAt_id (0:ℝ)).mul_const δ
        exact hh.const_sub b
      have hd' : HasDerivAt F f (y 0) := by simpa only [y,zero_mul,sub_zero,b] using hdF
      have ht := hasDerivWithinAt_iff_tendsto_slope.mp ((hd'.comp 0 hy).hasDerivWithinAt (s := Ioi 0))
      rw [sdiff_singleton_eq_self (by simp)] at ht
      have hEq (t : ℝ) : slope (F ∘ y) 0 t = D t := by
        rw [slope_def_field,sub_zero]
        change (F (y t)-F (y 0))/t = _
        rw [show y 0 = b by simp [y]]
      rw [funext hEq] at ht
      simpa only [mul_comm,neg_mul] using ht
  have hCt : Tendsto (fun t : ℝ => C*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul C
  have hL := (hA.add hD).sub hCt
  rw [sub_zero] at hL
  have hR := hasDerivWithinAt_iff_tendsto_slope.mp (poissonThresholdEnvelope_deriv_right d m)
  have hset : Ici (0:ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne,ne_comm]
  rw [hset] at hR
  change A b-δ*f ≤ _
  rw [sub_eq_add_neg,← neg_mul]
  apply le_of_tendsto_of_tendsto hL hR
  have hM : Tendsto (fun t : ℝ => d+t*m) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have hc : Continuous (fun t : ℝ => d+t*m) := by fun_prop
    simpa only [zero_mul,add_zero] using
      (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hRate (r : ℝ≥0) : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t*(r:ℝ) < 1 := by
    have ht : Tendsto (fun t : ℝ => t*(r:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [id_eq,zero_mul] using
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (r:ℝ)
    exact ht.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hAllowed,hM.eventually (lt_mem_nhds hd),hRate rp,hRate rm,self_mem_nhdsWithin]
    with t hAllowedt hdt hp hm ht
  change 0 < t at ht
  let ap : ℝ≥0 := (t*(rp:ℝ)).toNNReal
  let am : ℝ≥0 := (t*(rm:ℝ)).toNNReal
  have hpe : (ap:ℝ) = t*(rp:ℝ) := Real.coe_toNNReal _ (by positivity)
  have hme : (am:ℝ) = t*(rm:ℝ) := Real.coe_toNNReal _ (by positivity)
  obtain ⟨W,hW,hErr⟩ := poisson_signed_tail_first_variation κ hκ P hP ap am
    (hpe.trans_le hp.le) (hme.trans_le hm.le) Qp Qm hQp hQm hAllowedt
  let ηp := poissonAddedComponent ap Qp
  let ηm := poissonAddedComponent am Qm
  let κm := κ-ηm
  letI : IsFiniteMeasure κm := ⟨(Measure.sub_le (μ := κ) (ν := ηm) _).trans_lt (measure_lt_top _ _)⟩
  letI : IsFiniteMeasure ηp := poisson_added_component_finite ap Qp hQp
  have hκm : κm (Icc (-1:ℝ) 1)ᶜ = 0 :=
    le_antisymm ((Measure.sub_le (μ := κ) (ν := ηm) _).trans_eq hκ) bot_le
  have hηp : ηp (Icc (-1:ℝ) 1)ᶜ = 0 := by
    change ((0:ℝ≥0∞) • Measure.dirac (0:ℝ) +
      (((ap:ℝ≥0∞) • (Qp : Measure ℝ)).withDensity (fun w => ((w^2).toNNReal : ℝ≥0∞)))) _ = 0
    rw [zero_smul,zero_add]
    exact withDensity_absolutelyContinuous _ _ (by rw [Measure.smul_apply,hQp,smul_zero])
  have hb := hmax (κm+ηp) (by rw [Measure.add_apply,hκm,hηp,add_zero]) W hW (d+t*m) hdt
  have hCut : y t-(poissonAddedMean ap Qp-poissonAddedMean am Qm) = -(d+t*m) := by
    unfold y b m poissonAddedMean
    rw [hpe,hme]
    ring
  have hh := hErr (y t)
  rw [hCut,hpe,hme] at hh
  have hB := (abs_le.mp hh).1
  have h := hb
  change (W : Measure ℝ).real (Iic (-(d+t*m)))-poissonThresholdEnvelope (d+t*m) ≤
    (P : Measure ℝ).real (Iic b)-poissonThresholdEnvelope d at h
  simp_rw [← cdf_eq_real] at h
  rw [slope_def_field,sub_zero,zero_mul,add_zero]
  change A (y t)+(F (y t)-F b)/t-C*t ≤ _
  have he : A (y t)+(F (y t)-F b)/t-C*t =
      (t*A (y t)+(F (y t)-F b)-C*t^2)/t := by field_simp
  rw [he,div_le_div_iff_of_pos_right ht]
  simp_rw [← cdf_eq_real] at hB
  unfold A C F
  nlinarith only [h,hB]

end Diffuse
