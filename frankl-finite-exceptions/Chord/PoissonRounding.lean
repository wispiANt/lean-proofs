module

public import Chord.PoissonFractionalRigidity
public import Chord.PoissonMarkedIntensity
public import Chord.PoissonMarkedMoments
public import Chord.PoissonCountMoments

@[expose] public section

/-! Obtain the two Poisson rounding inequalities from the joint law
of the rounded count and the unrounded sum. -/

open MeasureTheory Set
open ProbabilityTheory (poissonMeasure)
open scoped MeasureTheory NNReal ENNReal

namespace Chord

open IntensityApproximation

set_option maxHeartbeats 430000 in
theorem poisson_rounding_comparisons : PoissonRoundingComparisons := by
  intro P ν hPp hν hs hP k b L hbelow hcontact x V p
  let : IsProbabilityMeasure P := hPp
  by_cases hx : 0 < x
  · obtain ⟨Q,μ,hQp,hμp,hQ,hμ,hsμ,hQmean,hμmean,hJsum,hJcount,hJweight⟩ :=
      exists_poissonMarkJoint_of_intensity hν hs hP hx
    let := hQp
    let := hμp
    let r := x.toNNReal
    let J := poissonMarkJoint Q μ r
    let S : ℕ × ℝ → ℝ := Prod.snd
    let R (z : ℕ × ℝ) : ℝ := z.1
    let A : Set (ℕ × ℝ) := {z | S z ≤ b}
    let C : Set (ℕ × ℝ) := {z | R z ≤ k}
    have hA : MeasurableSet A := measurableSet_le measurable_snd measurable_const
    have hRm : Measurable R := Measurable.of_discrete.comp measurable_fst
    have hC : MeasurableSet C := measurableSet_le hRm measurable_const
    have hr : (r : ℝ) = x := Real.coe_toNNReal _ hx.le
    have hJp : IsProbabilityMeasure J :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mp
        (show IsProbabilityMeasure (J.map Prod.snd) from hJsum.symm ▸ hPp)
    let := hJp
    have hSi : Integrable S J := by
      have hIP : Integrable (fun y : ℝ => y) P := by
        apply ((poissonSum_exponential zero_le_one hν hs hP 1).1).mono_nonneg
          measurable_id.aestronglyMeasurable hP.2.1
        exact ae_of_all _ fun y => by
          change y ≤ Real.exp (1*y)
          rw [one_mul]
          linarith only [Real.add_one_le_exp y]
      have hmap := (integrable_map_measure (f := Prod.snd) aestronglyMeasurable_id
        measurable_snd.aemeasurable (μ := J)).mp
      exact hmap (hJsum.symm ▸ hIP)
    have hRi : Integrable R J := by
      have hmap := (integrable_map_measure (f := Prod.fst) (g := fun n : ℕ => (n : ℝ))
        Measurable.of_discrete.aestronglyMeasurable measurable_fst.aemeasurable (μ := J)).mp
      exact hmap (hJcount.symm ▸ poissonMeasure_integrable_count r)
    have hPA : J.real A = p := by
      change J.real (Prod.snd ⁻¹' Iic b) = p
      rw [← map_measureReal_apply measurable_snd measurableSet_Iic,hJsum]
    have hPC : J.real C = poisCDF k x := by
      rw [← hr]
      change J.real ((fun z : ℕ × ℝ => (z.1 : ℝ)) ⁻¹' Iic (k : ℝ)) = _
      rw [← map_measureReal_apply hRm measurableSet_Iic]
      have hmR : J.map R = (poissonMeasure r).map (Nat.cast : ℕ → ℝ) := by
        change J.map ((Nat.cast : ℕ → ℝ) ∘ Prod.fst) = _
        rw [← Measure.map_map Measurable.of_discrete measurable_fst,hJcount]
      rw [hmR,poissonMeasure_quota (Nat.cast_nonneg k),Nat.floor_natCast]
    have hSA : (∫ z in A, x-S z ∂J) = L*V := by
      have h := (poisson_contact_moment zero_le_one hν hs hP hcontact).1
      let g := (Iic b).indicator id
      have hg : Measurable g := measurable_id.indicator measurableSet_Iic
      have hmap := integral_map (μ := J) (f := g) measurable_snd.aemeasurable hg.aestronglyMeasurable
      rw [hJsum] at hmap
      have he : (∫ z in A, S z ∂J) = ∫ y in Iic b, y ∂P := by
        rw [← integral_indicator hA,← integral_indicator measurableSet_Iic]
        exact hmap.symm
      have hh : (∫ y in Iic b, y ∂P) = x*p-L*V := by simpa only [one_mul,x,p,V,moment] using h
      rw [integral_sub (integrable_const _) hSi.integrableOn,setIntegral_const,smul_eq_mul,hPA,he,hh]
      ring
    have hRA : (∫ z in A, x-R z ∂J) = L*V := by
      let g := (Iic b).indicator (1 : ℝ → ℝ)
      let W := J.withDensity (fun z => (z.1 : ℝ≥0∞))
      have hg : Measurable g := measurable_const.indicator measurableSet_Iic
      have hmap := integral_map (μ := W) (f := g) measurable_snd.aemeasurable hg.aestronglyMeasurable
      have hRW : (∫ z in A, R z ∂J) = ∫ z, g z.2 ∂W := by
        rw [← integral_indicator hA]
        unfold W
        rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
          (ae_of_all _ fun _ => (ENNReal.natCast_ne_top _).lt_top)]
        apply integral_congr_ae
        refine ae_of_all _ fun z => ?_
        by_cases h : z ∈ A
        · have h' : z.2 ∈ Iic b := h
          simp [g,R,h,h',smul_eq_mul]
        · have h' : z.2 ∉ Iic b := h
          simp [g,R,h,h',smul_eq_mul]
      have hS' : (∫ y, g y ∂sizeWeighted P) = ∫ y in Iic b, y ∂P := by
        rw [sizeWeighted_integral P hP.2.1,← integral_indicator measurableSet_Iic]
        apply integral_congr_ae
        refine ae_of_all _ fun y => ?_
        by_cases h : y ∈ Iic b <;> simp [g,h]
      have hEq : (∫ z in A, R z ∂J) = ∫ z in A, S z ∂J := by
        have hmap' : (∫ y, (Iic b).indicator id y ∂J.map S) = ∫ z in A, S z ∂J := by
          rw [← integral_indicator hA]
          exact integral_map measurable_snd.aemeasurable (measurable_id.indicator measurableSet_Iic).aestronglyMeasurable
        rw [hJsum,integral_indicator measurableSet_Iic] at hmap'
        rw [hRW,← hmap,hJweight,hS']
        exact hmap'
      rw [integral_sub (integrable_const _) hRi.integrableOn,hEq,← integral_sub (integrable_const _) hSi.integrableOn]
      exact hSA
    have hSC : (∫ z in C, x-S z ∂J) = poissonSlope k x*V := by
      have hI : Integrable (fun z => x-S z) J := (integrable_const x).sub hSi
      have hsum := poissonMarkJoint_apply_count_cutoff_integral Q μ r k hI
      have hCE : C = {z : ℕ × ℝ | z.1 ≤ k} := by ext z; change ((z.1 : ℝ) ≤ k) ↔ z.1 ≤ k; exact Nat.cast_le
      rw [hCE,hsum]
      have hMean (n : ℕ) : (∫ y, x-y ∂(Q ∗ iidSumLaw n μ)) = (V/x)*(x-n) := by
        obtain ⟨hi,hmean⟩ := iidSumLaw_integrable_moment n μ hμ
        obtain ⟨hi',hmean'⟩ := conv_integrable_additive_moment Q (iidSumLaw n μ) hQ hi
        rw [integral_sub (integrable_const _) hi',integral_const,probReal_univ,smul_eq_mul,one_mul]
        change x-moment (Q ∗ iidSumLaw n μ) = _
        rw [hmean',hQmean,hmean,hμmean]
        change x-(x-V+(n : ℝ)*(V/x)) = _
        field_simp [hx.ne']
        ring
      change (∑ n ∈ Finset.range (k+1), (poissonMeasure r).real {n}*
        ∫ y : ℝ, x-y ∂(Q ∗ iidSumLaw n μ)) = _
      simp_rw [hMean,show ∀ A B : ℝ, A*((V/x)*B)=(V/x)*(A*B) by intros; ring]
      rw [← Finset.mul_sum]
      have hTelescope : (∑ n ∈ Finset.range (k+1), (poissonMeasure r).real {n}*(x-n)) =
          x*poissonSlope k x := by simpa only [hr] using poisson_count_centered_sum_eq r k
      rw [hTelescope]
      field_simp [hx.ne']
    have hRC : (∫ z in C, x-R z ∂J) = poissonSlope k x*x := by
      have hI : Integrable (fun z => x-R z) J := (integrable_const x).sub hRi
      have hsum := poissonMarkJoint_apply_count_cutoff_integral Q μ r k hI
      have hCE : C = {z : ℕ × ℝ | z.1 ≤ k} := by ext z; change ((z.1 : ℝ) ≤ k) ↔ z.1 ≤ k; exact Nat.cast_le
      rw [hCE,hsum]
      change (∑ n ∈ Finset.range (k+1), (poissonMeasure r).real {n}*
        ∫ _ : ℝ, x-(n : ℝ) ∂(Q ∗ iidSumLaw n μ)) = _
      simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
      rw [← hr,poisson_count_centered_sum_eq,mul_comm]
    have hh := rounding_comparisons J S R measurable_snd hRm hSi hRi k
      (j := (k : ℝ)+1) rfl (ae_of_all _ fun z => ⟨z.1,rfl⟩) hSA hSC hRA hRC
    change (x-b)*(J.real A-J.real C) ≤ (L-poissonSlope k x)*V ∧
      L*V ≤ poissonSlope k x*x+(x-((k : ℝ)+1))*(J.real A-J.real C) at hh
    rw [hPA,hPC] at hh
    simpa only [poissonRoundingUpper,mul_comm (poissonSlope k x) x] using hh
  · have hx₀ : x = 0 := le_antisymm (le_of_not_gt hx)
      (integral_nonneg_of_ae (hs.mono fun _ h => h.1.le))
    have hν₀ : ν = 0 := by
      have hh := (integral_eq_zero_iff_of_nonneg_ae (hs.mono fun _ h => h.1.le) hν).mp hx₀
      have hFalse : ∀ᵐ w ∂ν, False := (hs.and hh).mono fun w hw => hw.1.1.ne' hw.2
      simpa using (ae_iff.mp hFalse)
    have hV : V = 0 := by simp [V,hν₀]
    have hb : b < 0 := hx₀ ▸ hbelow
    have hp : p = 0 := by
      change P.real (Iic b) = 0
      have hzero : P (Iic b) = 0 := by
        apply measure_mono_null (Iic_subset_Iio.mpr hb)
        change P {y | y < 0} = 0
        simpa only [not_le,id_eq] using ae_iff.mp hP.2.1
      simp [measureReal_def,hzero]
    have hc : poisCDF k 0 = 1 := by
      unfold poisCDF
      rw [neg_zero,Real.exp_zero,one_mul,Finset.sum_eq_single 0]
      · norm_num
      · intro j hj hne
        rw [zero_pow hne,zero_div]
      · simp
    rw [hx₀,hV,hp,poissonRoundingUpper,hc]
    constructor <;> linarith

end Chord
