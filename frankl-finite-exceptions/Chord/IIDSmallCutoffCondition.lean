module

public import Chord.IndependentMeanTail
public import Chord.PoissonIntensityFinite

@[expose] public section

/-! Condition an iid product on all its coordinates being at most the
positive cutoff, then rescale to cutoff one. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Chord

theorem iid_cutoff_condition {d : ℕ} (hd : 0 < d) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1) {b : ℝ} (hb : 0 < b) :
    let a := ρ.real (Iic b)
    (a = 0 → iidLowerTail d ρ b = 0) ∧
    (0 < a → ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν),
      (∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1) ∧
      (∫ y, y ∂ρ) ≤ (1-a)+a*b*(∫ y, y ∂ν) ∧
      iidLowerTail d ρ b = a^d*iidLowerTail d ν 1) := by
  intro a
  let R := ρ.restrict (Iic b)
  let S := Measure.pi (fun _ : Fin d => ρ)
  let A := {y : Fin d → ℝ | ∑ i, y i ≤ b}
  let B := univ.pi (fun _ : Fin d => Iic b)
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum d) measurable_const
  have hB : MeasurableSet B := MeasurableSet.univ_pi (fun _ => measurableSet_Iic)
  have hAB : A =ᵐ[S] A ∩ B := by
    have hyp : ∀ᵐ y ∂S, ∀ i, 0 ≤ y i := by
      apply ae_all_iff.mpr
      intro i
      exact (measurePreserving_eval (fun _ : Fin d => ρ) i).quasiMeasurePreserving.ae
        (hρ.mono fun _ h => h.1)
    filter_upwards [hyp] with y hy
    change (∑ i, y i) ≤ b ↔ y ∈ A ∩ B
    constructor
    · intro h
      refine ⟨h,?_⟩
      apply mem_univ_pi.mpr
      intro i
      exact (Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)).trans h
    · exact fun h => h.1
  have hS : iidLowerTail d ρ b = (Measure.pi (fun _ : Fin d => R)).real A := by
    rw [iidLowerTail_eq, ← Measure.restrict_pi_pi, measureReal_restrict_apply hA]
    change S.real A = _
    exact congrArg ENNReal.toReal (measure_congr hAB)
  have hRmass : R univ = ρ (Iic b) := Measure.restrict_apply_univ (Iic b)
  constructor
  · intro ha
    have hm : ρ (Iic b) = 0 := by
      by_contra h
      exact (ENNReal.toReal_pos h (measure_ne_top _ _)).ne' ha
    have hzero : (Measure.pi (fun _ : Fin d => R)) univ = 0 := by
      rw [Measure.pi_univ]
      simp [hRmass,hm,zero_pow hd.ne']
    rw [hS, measureReal_def]
    have hzero' : (Measure.pi (fun _ : Fin d => R)) A = 0 := le_antisymm
      ((measure_mono (subset_univ A)).trans_eq hzero) bot_le
    rw [hzero',ENNReal.toReal_zero]
  · intro ha
    have hR₀ : R ≠ 0 := by
      intro he
      have hh : R.real univ = a := by rw [measureReal_def,hRmass]; rfl
      rw [he] at hh
      exact ha.ne' (by simpa [measureReal_def] using hh.symm)
    let Q := normalizedMarks R
    let := normalizedMarks_isProbability R hR₀
    have hRa : (ENNReal.ofReal a) • Q = R := by
      dsimp only [Q,normalizedMarks]
      rw [smul_smul,show ENNReal.ofReal a = R univ by
        rw [hRmass]; exact ENNReal.ofReal_toReal (measure_ne_top _ _),
        ENNReal.mul_inv_cancel (Measure.measure_univ_ne_zero.mpr hR₀) (measure_ne_top _ _),one_smul]
    have hQ : ∀ᵐ y ∂Q, y ∈ Icc (0 : ℝ) b := by
      apply Measure.ae_smul_measure _ _
      filter_upwards [ae_restrict_of_ae (s := Iic b) hρ,ae_restrict_mem (μ := ρ) measurableSet_Iic] with y hy1 hy2
      exact ⟨hy1.1,hy2⟩
    let ν := Q.map (fun y : ℝ => y/b)
    have hdiv : Measurable (fun y : ℝ => y/b) := by fun_prop
    let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hdiv.aemeasurable).mpr inferInstance
    have hν : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1 := by
      apply (ae_map_iff hdiv.aemeasurable measurableSet_Icc).mpr
      exact hQ.mono fun y hy => ⟨div_nonneg hy.1 hb.le,(div_le_one hb).mpr hy.2⟩
    have hPi : Measure.pi (fun _ : Fin d => R) =
        (ENNReal.ofReal a)^d • Measure.pi (fun _ : Fin d => Q) := by
      apply Measure.pi_eq
      intro s hs
      rw [smul_apply,Measure.pi_pi]
      simp only [smul_eq_mul,← hRa,smul_apply]
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hProb : (Measure.pi (fun _ : Fin d => Q)).real A = iidLowerTail d ν 1 := by
      let F (y : Fin d → ℝ) (i : Fin d) := y i/b
      have hF : Measurable F := Measurable.of_eval fun i => hdiv.comp (measurable_pi_apply i)
      let T := {y : Fin d → ℝ | ∑ i, y i ≤ 1}
      have hT : MeasurableSet T := measurableSet_le (measurable_iidSum d) measurable_const
      have hmap : (Measure.pi (fun _ : Fin d => Q)).map F = Measure.pi (fun _ : Fin d => ν) :=
        Measure.pi_map_pi (fun _ => hdiv.aemeasurable)
      have hpre : F ⁻¹' T = A := by
        ext y
        change (∑ i, y i/b) ≤ 1 ↔ (∑ i, y i) ≤ b
        rw [← Finset.sum_div, div_le_one hb]
      rw [iidLowerTail_eq]
      change _ = (Measure.pi (fun _ : Fin d => ν)).real T
      rw [← hmap,map_measureReal_apply hF hT,hpre]
    have hMean : (∫ y in Iic b, y ∂ρ) = a*b*(∫ y, y ∂ν) := by
      change (∫ y, y ∂R) = _
      rw [← hRa,integral_smul_measure,ENNReal.toReal_ofReal ha.le,smul_eq_mul]
      rw [show (∫ y, y ∂ν) = ∫ y, y/b ∂Q by
        change (∫ y, id y ∂Q.map (fun y : ℝ => y/b)) = _
        exact integral_map hdiv.aemeasurable aestronglyMeasurable_id]
      rw [integral_div]
      field_simp [hb.ne']
    have hρI : Integrable (fun y : ℝ => y) ρ :=
      (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
        (hρ.mono fun _ h => h.1) (hρ.mono fun _ h => h.2)
    have hOutside : (∫ y in (Iic b)ᶜ, y ∂ρ) ≤ 1-a := by
      have hmass : ∫ _ : ℝ in (Iic b)ᶜ, (1 : ℝ) ∂ρ = 1-a := by
        rw [setIntegral_const,smul_eq_mul,mul_one,probReal_compl_eq_one_sub measurableSet_Iic]
      rw [← hmass]
      exact integral_mono_ae hρI.integrableOn (integrable_const _)
        (ae_restrict_of_ae (hρ.mono fun _ h => h.2))
    refine ⟨ν,inferInstance,hν,?_ ,?_⟩
    · have h := integral_add_compl (measurableSet_Iic (a := b)) hρI
      rw [hMean] at h
      linarith only [h,hOutside]
    · rw [hS,hPi,measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
        ENNReal.toReal_pow,ENNReal.toReal_ofReal ha.le]
      exact congrArg (fun r => a^d*r) hProb

end Chord
