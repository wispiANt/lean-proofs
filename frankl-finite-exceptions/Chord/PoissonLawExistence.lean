module

public import Chord.PoissonApproximation
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-! Obtain a nonnegative law from the rare-jump Laplace limits.
Compactness is used after mapping into the unit interval by exp(-x).
Continuity at Laplace argument zero excludes mass at the added endpoint. -/

open MeasureTheory Filter Set
open scoped unitInterval Topology

namespace Chord

theorem exists_laplace_limit_law (Ps : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (Ps n)]
    (hnon : ∀ n, ∀ᵐ x ∂Ps n, 0 ≤ x) (L : ℝ → ℝ)
    (hL : ∀ t > 0, Tendsto (fun n => laplace (Ps n) t) atTop (𝓝 (L t)))
    (h₀ : Tendsto L (𝓝[>] 0) (𝓝 1)) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, 0 ≤ x) ∧
      ∀ t > 0, laplace P t = L t := by
  let c := Set.projIcc (0 : ℝ) 1 zero_le_one
  let E (x : ℝ) := c (Real.exp (-x))
  have hE : Measurable E := continuous_projIcc.measurable.comp (by fun_prop)
  let Pn (n : ℕ) : ProbabilityMeasure I :=
    ⟨(Ps n).map E, (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).mpr inferInstance⟩
  obtain ⟨Q, hQ⟩ := exists_clusterPt_of_compactSpace (Filter.map Pn atTop)
  let F : Filter (ProbabilityMeasure I) := 𝓝 Q ⊓ Filter.map Pn atTop
  have : NeBot F := hQ
  have htransform (t : ℝ) (ht : 0 < t) :
      (∫ y : I, (y : ℝ)^t ∂(Q : Measure I)) = L t := by
    let g : C(I, ℝ) := ⟨fun y => (y : ℝ)^t, (Real.continuous_rpow_const ht.le).comp continuous_subtype_val⟩
    have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact g)
    have hQlim : Tendsto (fun R : ProbabilityMeasure I => ∫ y : I, (y : ℝ)^t ∂(R : Measure I))
        F (𝓝 (∫ y : I, (y : ℝ)^t ∂(Q : Measure I))) :=
      hc.continuousAt.mono_left inf_le_left
    have hEq (n : ℕ) : (∫ y : I, (y : ℝ)^t ∂(Pn n : Measure I)) = laplace (Ps n) t := by
      change (∫ y : I, g y ∂(Ps n).map E) = _
      rw [integral_map hE.aemeasurable g.continuous.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hnon n] with x hx
      change ((c (Real.exp (-x))) : ℝ)^t = Real.exp (-t*x)
      have he : Real.exp (-x) ∈ Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩
      rw [show (c (Real.exp (-x)) : ℝ) = Real.exp (-x) from congrArg Subtype.val
        (Set.projIcc_of_mem zero_le_one he), ← Real.exp_mul]
      congr 1
      ring
    have hLlim : Tendsto (fun R : ProbabilityMeasure I => ∫ y : I, (y : ℝ)^t ∂(R : Measure I))
        (Filter.map Pn atTop) (𝓝 (L t)) := by
      rw [tendsto_map'_iff, Function.comp_def]
      simpa only [hEq] using hL t ht
    exact tendsto_nhds_unique hQlim (hLlim.mono_left inf_le_right)
  let Z : Set I := {y | 0 < (y : ℝ)}
  have hZ : MeasurableSet Z := measurableSet_lt measurable_const measurable_subtype_coe
  have hmeasure (t : ℝ) (ht : 0 < t) : L t ≤ (Q : Measure I).real Z := by
    rw [← htransform t ht, ← integral_indicator_one hZ]
    have hcont : Continuous (fun y : I => (y : ℝ)^t) :=
      (Real.continuous_rpow_const ht.le).comp continuous_subtype_val
    have hi : Integrable (fun y : I => (y : ℝ)^t) (Q : Measure I) :=
      by simpa using (hcont.continuousOn.integrableOn_compact isCompact_univ :
        IntegrableOn (fun y : I => (y : ℝ)^t) Set.univ (Q : Measure I))
    apply integral_mono hi (integrable_const (1 : ℝ) |>.indicator hZ)
    intro y
    by_cases hy : y ∈ Z
    · rw [Set.indicator_of_mem hy]
      exact Real.rpow_le_one y.2.1 y.2.2 ht.le
    · have he : (y : ℝ) = 0 := le_antisymm (le_of_not_gt hy) y.2.1
      change (y : ℝ)^t ≤ Z.indicator (fun _ => (1 : ℝ)) y
      rw [he, Real.zero_rpow ht.ne', Set.indicator_of_notMem hy]
  have hfull : 1 ≤ (Q : Measure I).real Z := by
    apply le_of_tendsto h₀
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact hmeasure t ht
  have hnull : (Q : Measure I) Zᶜ = 0 := by
    have hreal : (Q : Measure I).real Zᶜ = 0 := by
      rw [probReal_compl_eq_one_sub hZ]
      exact sub_eq_zero.mpr (le_antisymm hfull measureReal_le_one)
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right (measure_ne_top _ _)
  have hqpos : ∀ᵐ y : I ∂(Q : Measure I), 0 < (y : ℝ) := by
    have h := measure_eq_zero_iff_ae_notMem.mp hnull
    exact h.mono fun y hy => (not_not.mp hy : y ∈ Z)
  let S (y : I) := -Real.log (y : ℝ)
  have hS : Measurable S := (Real.measurable_log.comp measurable_subtype_coe).neg
  let P := (Q : Measure I).map S
  refine ⟨P, (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · exact (ae_map_iff hS.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
      (hqpos.mono fun y hy => neg_nonneg.mpr (Real.log_nonpos hy.le y.2.2))
  · intro t ht
    rw [← htransform t ht]
    change (∫ y, Real.exp (-t*y) ∂(Q : Measure I).map S) = _
    rw [integral_map hS.aemeasurable (f := fun y : ℝ => Real.exp (-t*y)) (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hqpos] with y hy
    rw [Real.rpow_def_of_pos hy]
    dsimp [S]
    congr 1
    ring

open PoissonApproximation IntensityApproximation in
theorem exists_PoissonSum_law {c : ℝ} (hc : 0 ≤ c) {ν : Measure ℝ}
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) :
    ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ PoissonSum P c ν id := by
  let Ps := approx c ν
  let (n : ℕ) : IsProbabilityMeasure (trialLaw c ν n) := trialLaw_prob hc hν n
  let (n : ℕ) : IsProbabilityMeasure (Ps n) := iidSumLaw_isProbability _ _
  have hnon (n : ℕ) : ∀ᵐ x ∂Ps n, 0 ≤ x := by
    exact iidSumLaw_nonneg _ ((trialLaw_support c hs n).mono fun _ h => h.1)
  let L (t : ℝ) := Real.exp (c*∫ w, Real.exp (-t*w)-1 ∂ν)
  have hI : Tendsto (fun t => ∫ w, Real.exp (-t*w)-1 ∂ν) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices h : Tendsto (fun t => ∫ w, Real.exp (-t*w)-1 ∂ν)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _w : ℝ, (0 : ℝ) ∂ν)) by simpa using h
    apply tendsto_integral_filter_of_dominated_convergence id
    · exact Eventually.of_forall fun t => (by fun_prop :
        Measurable (fun w : ℝ => Real.exp (-t*w)-1)).aestronglyMeasurable
    · have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with t ht ht'
      filter_upwards [hs] with w hw
      have ht₀ : 0 < t := ht
      have he : -t*w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht₀.le) hw.1.le
      have htangent := Real.add_one_le_exp (-t*w)
      have htw : t*w ≤ w := mul_le_of_le_one_left hw.1.le ht'.le
      rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr he))]
      change -(Real.exp (-t*w)-1) ≤ w
      linarith only [htangent, htw]
    · exact hν
    · apply ae_of_all
      intro w
      have hm : Continuous (fun t : ℝ => Real.exp (-t*w)-1) := by fun_prop
      have h : Tendsto (fun t : ℝ => Real.exp (-t*w)-1) (𝓝[>] (0 : ℝ))
          (𝓝 (Real.exp (-(0 : ℝ)*w)-1)) := hm.continuousAt.continuousWithinAt
      simpa using h
  have hL : Tendsto L (𝓝[>] 0) (𝓝 1) := by
    simpa only [L, mul_zero, Real.exp_zero] using (hI.const_mul c).rexp
  obtain ⟨P, hP, hPn, hPa⟩ := exists_laplace_limit_law Ps hnon L
    (fun t ht => laplace_approx_tendsto hc hν hs ht.le) hL
  have : IsProbabilityMeasure P := hP
  refine ⟨P,hP,measurable_id,hPn,fun t ht => ?_⟩
  rcases ht.eq_or_lt with ht | ht
  · simp [← ht]
  · exact hPa t ht

end Chord
