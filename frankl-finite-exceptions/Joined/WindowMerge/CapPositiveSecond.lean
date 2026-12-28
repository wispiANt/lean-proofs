module

public import Joined.WindowMerge.MeasuredTailExcess

@[expose] public section

open MeasureTheory Set Filter
namespace WindowMerge
private theorem upper_square_truncate (x R p : ℝ) (hR : 1 ≤ R) (hp : 2 ≤ p) :
    (max x 0)^2 ≤ R^2+(if R < x then x^p else 0) := by
  split_ifs with hx
  · have h : 0 ≤ x := zero_le_one.trans (hR.trans hx.le)
    rw [max_eq_left h]
    have he := Real.rpow_le_rpow_of_exponent_le (hR.trans hx.le) hp
    rw [Real.rpow_two] at he
    exact he.trans (le_add_of_nonneg_left (sq_nonneg R))
  rw [add_zero]
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le (le_of_not_gt hx) (zero_le_one.trans hR)) _
theorem score_cap_positive_second {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (J V : Ω → ℝ) (hJ : Measurable J) (hV : Measurable V)
    (R U p : ℝ) (hR : 1 ≤ R) (hRU : R ≤ U) (hp : 2 ≤ p)
    (hJu : ∀ᵐ x ∂μ, |J x| ≤ U)
    (hVp : Integrable (fun x => |V x|^p) μ)
    (err : ℝ → ℝ) (hi : IntervalIntegrable (fun z => p*z^(p-1)*err z) volume (R/2) U)
    (he : ∀ t ∈ Icc (R/2) U, μ.real {x | t < J x} ≤ err t) :
    Integrable (fun x => (max (J x-V x) 0)^2) μ ∧
    (∫ x, (max (J x-V x) 0)^2 ∂μ) ≤
      4*R^2+4*(∫ t in R/2..U, p*t^(p-1)*err t)+
      2*(∫ x, if R < |V x| then |V x|^p else 0 ∂μ) := by
  have hR₀ := zero_le_one.trans hR
  have hp₁ : 1 ≤ p := by linarith
  have hupper := hJu.mono fun x hx => (le_abs_self _).trans hx
  let A := fun x => if R < J x then (J x)^p else 0
  let B := fun x => if R < |V x| then |V x|^p else 0
  have hA : Integrable A μ := clipped_tail_power_integrable μ J hJ U p hp₁ R hR₀ hRU hupper
  have hB : Integrable B μ :=
    hVp.indicator (show MeasurableSet {x | R < |V x|} by measurability)
  have ha : ∀ᵐ t ∂volume, μ {x | J x = t} = 0 := by
    have h : volume {t | 0 < μ {x | J x = t}} = 0 :=
      (Measure.countable_meas_level_set_pos hJ).measure_zero _
    filter_upwards [ae_iff.mpr (show volume {t | ¬ ¬ 0 < μ {x | J x = t}} = 0 by
      simpa only [not_not] using h)] with t ht
    exact nonpos_iff_eq_zero.mp (le_of_not_gt ht)
  have htail : (∫ x, A x ∂μ) ≤ 2*(∫ t in R/2..U, p*t^(p-1)*err t) := by
    have hc : ∀ᵐ t ∂volume.restrict (Icc (R/2) U),
        measuredCutoffTail μ J t ≤ measuredCutoffTail μ (fun _ => 0) t+err t := by
      filter_upwards [ae_restrict_of_ae ha,ae_restrict_mem (μ := volume) measurableSet_Icc]
        with t ht hz
      have hsub : {x | t ≤ J x} ⊆ {x | J x = t} ∪ {x | t < J x} :=
        fun x hx => (le_iff_eq_or_lt.mp hx).imp_left Eq.symm
      have h := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
      rw [show μ.real {x | J x = t} = 0 by rw [measureReal_def,ht,ENNReal.toReal_zero],zero_add] at h
      exact (h.trans (he t hz)).trans (le_add_of_nonneg_left measureReal_nonneg)
    have h := measured_tail_power_transfer_ae μ μ J (fun _ => 0) hJ measurable_const R U p hR₀ hRU hp₁
      hupper (Eventually.of_forall fun _ => hR₀.trans hRU) err hi hc
    simpa only [A,ite_eq_right (not_lt.mpr (show 0 ≤ R/2 by positivity)),integral_zero,zero_add] using h
  have hpt (x) : (max (J x-V x) 0)^2 ≤ 4*R^2+2*A x+2*B x := by
    have hl : max (J x-V x) 0 ≤ max (J x) 0+|V x| := by
      exact max_le (by linarith [le_max_left (J x) 0,neg_le_abs (V x)]) (by positivity)
    have hv := upper_square_truncate |V x| R p hR hp
    rw [max_eq_left (abs_nonneg _)] at hv
    unfold A B
    nlinarith only [hv,upper_square_truncate (J x) R p hR hp,
      pow_le_pow_left₀ (le_max_right _ _) hl 2,sq_nonneg (max (J x) 0-|V x|)]
  have hj := ((integrable_const (μ := μ) (4*R^2)).add (hA.const_mul 2)).add (hB.const_mul 2)
  have hX : Integrable (fun x => (max (J x-V x) 0)^2) μ :=
    hj.mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hpt x)
  refine ⟨hX,?_⟩
  have h := integral_mono hX hj hpt
  simp only [Pi.add_apply] at h
  erw [integral_add ((integrable_const (4*R^2)).add (hA.const_mul 2)) (hB.const_mul 2),
    integral_add (integrable_const _) (hA.const_mul 2)] at h
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul] at h
  change _ ≤ _+2*(∫ x, B x ∂μ)
  linarith
end WindowMerge
