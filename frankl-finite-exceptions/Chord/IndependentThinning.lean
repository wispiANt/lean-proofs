module

public import Chord.IndependentReduceMaximizer
public import Chord.IndependentLossDimension
public import Chord.IndependentMeanTail
public import Chord.MixtureDerivative

@[expose] public section

/-! Independent thinning is strictly beneficial at any nonnegative quota
where rejection is possible. A maximizing law therefore exhausts its
minimum-deficit constraint. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Chord

noncomputable def UnitLaw.thin {m : ℝ} (μ : UnitLaw m) (t : ℝ≥0) (ht : t ≤ 1) :
    UnitLaw ((1-(t : ℝ))*m) := by
  let Q := t • Measure.dirac (0 : ℝ)+(1-t) • μ.measure
  have hQ : IsProbabilityMeasure Q := by
    constructor
    change (t • Measure.dirac (0 : ℝ)+(1-t) • μ.measure) univ = 1
    simp only [add_apply,smul_apply,measure_univ,ENNReal.smul_one]
    rw [ENNReal.coe_sub,ENNReal.coe_one,add_comm,tsub_add_cancel_of_le (show (t : ℝ≥0∞) ≤ 1 by exact_mod_cast ht)]
  refine ⟨Q,hQ,ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure (by simp) _,
    Measure.ae_smul_measure μ.support _⟩,?_⟩
  change (∫ w, w ∂(t • Measure.dirac (0 : ℝ)+(1-t) • μ.measure)) = _
  have h₀ : Integrable (fun y : ℝ => y) (t • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have h₁ : Integrable (fun y : ℝ => y) ((1-t) • μ.measure) :=
    μ.integrable_id.smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure h₀ h₁,integral_smul_nnreal_measure,integral_smul_nnreal_measure,
    integral_dirac,μ.mean]
  simp [NNReal.coe_sub ht,NNReal.smul_def]

private theorem independentLowerTail_dirac_zero {d : ℕ} {b : ℝ} (hb : 0 ≤ b) :
    (Measure.pi (fun _ : Fin d => Measure.dirac (0 : ℝ))).real
      {y : Fin d → ℝ | ∑ i, y i ≤ b} = 1 := by
  let D (_ : Fin d) := Measure.dirac (0 : ℝ)
  let R := Measure.pi D
  have hzero (i : Fin d) : ∀ᵐ y ∂R, y i = 0 := by
    have hD : ∀ᵐ y ∂D i, y = 0 := by simp [D]
    exact (measurePreserving_eval D i).quasiMeasurePreserving.ae hD
  have hacc :
      {y : Fin d → ℝ | ∑ i, y i ≤ b} =ᵐ[R] (univ : Set (Fin d → ℝ)) := by
    filter_upwards [ae_all_iff.mpr hzero] with y hy
    change (∑ i, y i) ≤ b ↔ y ∈ (univ : Set (Fin d → ℝ))
    simp [hy,hb]
  change R.real _ = 1
  rw [measureReal_def,measure_congr hacc,measure_univ,ENNReal.toReal_one]

set_option maxHeartbeats 350000 in
theorem independentLowerTail_thin_strict {d : ℕ} {m : Fin d → ℝ} (μ : ∀ i, UnitLaw (m i))
    {t : ℝ≥0} (ht₀ : 0 < t) (ht₁ : t ≤ 1) {b : ℝ} (hb : 0 ≤ b)
    (hp : independentLowerTail μ b < 1) :
    independentLowerTail μ b < independentLowerTail (fun i => (μ i).thin t ht₁) b := by
  classical
  let A := {y : Fin d → ℝ | ∑ i, y i ≤ b}
  let P (i : Fin d) := (μ i).measure
  let D (_ : Fin d) := Measure.dirac (0 : ℝ)
  let a (T : Finset (Fin d)) := (Measure.pi fun i => if i ∈ T then D i else P i).real A
  let p := independentLowerTail μ b
  have hA : MeasurableSet A := measurableSet_le (measurable_iidSum d) measurable_const
  have hp' : (Measure.pi P).real A = p := rfl
  have hcomp (T : Finset (Fin d)) : p ≤ a T := by
    let f (i : Fin d) (y : ℝ) := if i ∈ T then 0 else y
    let F (y : Fin d → ℝ) (i : Fin d) := f i (y i)
    have hf (i : Fin d) : Measurable (f i) := by
      by_cases hi : i ∈ T
      · simpa only [f,hi,ite_true] using (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ)))
      · rw [show f i = id from funext fun y => by simp [f,hi]]
        exact measurable_id
    have hmap (i : Fin d) : (P i).map (f i) = if i ∈ T then D i else P i := by
      by_cases hi : i ∈ T <;> simp [f,hi,D,Measure.map_const]
    let (i : Fin d) : IsProbabilityMeasure ((P i).map (f i)) :=
      (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
    have hF : Measurable F := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
    have he : (Measure.pi P).map F = Measure.pi (fun i => if i ∈ T then D i else P i) := by
      rw [show (Measure.pi P).map F = Measure.pi (fun i => (P i).map (f i)) from
        Measure.pi_map_pi (fun i => (hf i).aemeasurable)]
      simp_rw [hmap]
    change (Measure.pi P).real A ≤ (Measure.pi (fun i => if i ∈ T then D i else P i)).real A
    rw [← he,map_measureReal_apply hF hA]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    have hpos (i : Fin d) : ∀ᵐ y ∂Measure.pi P, 0 ≤ y i :=
      (measurePreserving_eval P i).quasiMeasurePreserving.ae
        ((μ i).support.mono fun _ h => h.1)
    filter_upwards [ae_all_iff.mpr hpos] with y hy
    intro ha
    change (∑ i, f i (y i)) ≤ b
    exact (Finset.sum_le_sum (fun i _ => by by_cases hi : i ∈ T <;> simp [f,hi,hy i])).trans ha
  have huniv : a Finset.univ = 1 := by
    simp only [a,Finset.mem_univ,ite_true]
    exact independentLowerTail_dirac_zero hb
  have hval : independentLowerTail (fun i => (μ i).thin t ht₁) b = mixturePolynomial a t :=
    pi_mixture_probability P D A t ht₁
  have hconst : p = mixturePolynomial (fun (_ : Finset (Fin d)) => p) t := by
    have h := pi_mixture_probability P P A t ht₁
    have he (i : Fin d) : t • P i+(1-t) • P i = P i := by
      rw [← add_smul,add_comm,tsub_add_cancel_of_le ht₁,one_smul]
    simpa only [he,ite_self,hp'] using h
  rw [hval]
  change p < mixturePolynomial a t
  rw [hconst,mixturePolynomial,mixturePolynomial]
  apply Finset.sum_lt_sum
  · intro s _
    exact mul_le_mul_of_nonneg_left (hcomp s) (by
      have ht : (t : ℝ) ≤ 1 := ht₁
      positivity)
  · refine ⟨Finset.univ,Finset.mem_powerset.mpr (Finset.Subset.refl _),?_⟩
    rw [huniv,Finset.card_univ,Nat.sub_self,pow_zero,mul_one]
    exact mul_lt_mul_of_pos_left hp (pow_pos (show 0 < (t : ℝ) from ht₀) _)

theorem independent_optimum_deficit_eq {d : ℕ} {m : Fin d → ℝ}
    (μ : ∀ i, UnitLaw (m i)) {c x b : ℝ} (hc : 1 ≤ c) (hx : 0 < x)
    (hb : 0 ≤ b) (hdef : x ≤ (∑ i, m i)-c*b)
    (hmax : ∀ (m' : Fin d → ℝ) (ν : ∀ i, UnitLaw (m' i)),
      x ≤ (∑ i, m' i)-c*b → independentLowerTail ν b ≤ independentLowerTail μ b) :
    (∑ i, m i)-c*b = x := by
  apply le_antisymm _ hdef
  by_contra! hs
  let M := ∑ i, m i
  have hcb := mul_nonneg (sub_nonneg.mpr hc) hb
  have hM : 0 < M := by change 0 < ∑ i, m i; nlinarith only [hx,hdef,hcb,hb]
  let t₀ := min (1/2) ((M-c*b-x)/(2*M))
  have ht₀ : 0 < t₀ := lt_min (by norm_num)
    (div_pos (by dsimp [M]; linarith only [hs]) (mul_pos (by norm_num) hM))
  have ht₁ : t₀ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let t : ℝ≥0 := ⟨t₀,ht₀.le⟩
  have ht : t ≤ 1 := ht₁
  have hMt : M*t₀ ≤ (M-c*b-x)/2 := by
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/2 : ℝ) ((M-c*b-x)/(2*M))) hM.le
    have he : M*((M-c*b-x)/(2*M)) = (M-c*b-x)/2 := by field_simp [hM.ne']
    rw [he] at h
    exact h
  let m' (i : Fin d) := (1-t₀)*m i
  have hs' : x ≤ (∑ i, m' i)-c*b := by
    change x ≤ (∑ i, (1-t₀)*m i)-c*b
    rw [← Finset.mul_sum]
    change x ≤ (1-t₀)*M-c*b
    change x < M-c*b at hs
    nlinarith only [hMt,hs]
  have hp : independentLowerTail μ b < 1 :=
    independentLowerTail_lt_one_of_mean_gt μ (by nlinarith only [hx,hdef,hcb])
  exact (independentLowerTail_thin_strict μ (show 0 < t from ht₀) ht hb hp).not_ge
    (hmax m' (fun i => (μ i).thin t ht) hs')

end Chord
