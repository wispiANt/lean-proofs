module

public import Chord.TiltIID
public import Chord.TiltSecant

@[expose] public section

/-! Pointwise integration of the secant bound across the crossing interval.
The supporting line fixes the mass of the interval before weighting. -/

open MeasureTheory

namespace Chord

theorem cutoff_interval_mass_of_contact {n : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] {b m p L u v : ℝ} (huv : v ≤ u)
    (hu : iidLowerTail n μ (b-u) = p-L*(u-m))
    (hv : iidLowerTail n μ (b-v) = p-L*(v-m)) :
    (iidSumLaw n μ).real (Set.Ioc (b-u) (b-v)) = L*(u-v) := by
  have hsub : Set.Iic (b-u) ⊆ Set.Iic (b-v) :=
    Set.Iic_subset_Iic.mpr (sub_le_sub_left huv b)
  rw [← Set.Iic_sdiff_Iic, measureReal_sdiff hsub measurableSet_Iic]
  change iidLowerTail n μ (b-v) - iidLowerTail n μ (b-u) = _
  rw [hv, hu]
  ring

theorem integral_lt_of_ae_le_of_positive_gap {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hle : f ≤ᵐ[P] g) (hpos : 0 < P {q | f q < g q}) :
    (∫ q, f q ∂P) < ∫ q, g q ∂P := by
  apply lt_of_le_of_ne (integral_mono_ae hf hg hle)
  intro he
  have hae := (integral_eq_iff_of_ae_le hf hg hle).mp he
  apply hpos.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact hae.mono fun q hq => not_lt_of_ge hq.ge

theorem tilt_crossing_interval_comparisons {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    {s b m u v L : ℝ} (hvu : v < u) (hΔ : u-v ≤ 1)
    (hmass : ρ.real (Set.Ioc (b-u) (b-v)) = L*(u-v)) :
    let U := (1-Real.exp (-s)) *
      (∫ t in Set.Ioc (b-u) (b-v), Real.exp (s*(t+u+v-b-m)) ∂ρ)
    let W := L*(Real.exp (s*(u-m)) - Real.exp (s*(v-m)))
    U ≤ W ∧ (s ≠ 0 → u-v < 1 → 0 < L → U < W) := by
  let I := Set.Ioc (b-u) (b-v)
  let c := (Real.exp (s*(u-m)) - Real.exp (s*(v-m)))/(u-v)
  have hΔ₀ : 0 < u-v := sub_pos.mpr hvu
  have hbound : ∀ t ∈ I, (1-Real.exp (-s))*Real.exp (s*(t+u+v-b-m)) ≤ c := by
    intro t ht
    have h := tilted_secant_bound (s := s) (U := t+u+v-b-m)
      (M := u-m) (N := v-m) (by linarith) (by linarith)
      (by linarith only [ht.2])
    simpa only [show u-m-(v-m) = u-v by ring] using h
  have hi : IntegrableOn (fun t => Real.exp (s*(t+u+v-b-m))) I ρ := by
    apply integrable_exp_of_ae_bounded (by fun_prop : Measurable
      (fun t : ℝ => t+u+v-b-m)).aemeasurable (B := |u-m|+|v-m|)
    filter_upwards [ae_restrict_mem (μ := ρ) (s := I) measurableSet_Ioc] with t ht
    have h₀ : v-m ≤ t+u+v-b-m := by linarith only [ht.1]
    have h₁ : t+u+v-b-m ≤ u-m := by linarith only [ht.2]
    apply abs_le.mpr
    constructor <;> linarith only [neg_abs_le (v-m), le_abs_self (u-m),
      abs_nonneg (u-m), abs_nonneg (v-m), h₀, h₁]
  let f (t : ℝ) := (1-Real.exp (-s))*Real.exp (s*(t+u+v-b-m))
  have hf : IntegrableOn f I ρ := hi.const_mul _
  have heL : (∫ t in I, f t ∂ρ) =
      (1-Real.exp (-s))*(∫ t in I, Real.exp (s*(t+u+v-b-m)) ∂ρ) :=
    integral_const_mul ..
  have heR : (∫ _t in I, c ∂ρ) = L*(Real.exp (s*(u-m)) - Real.exp (s*(v-m))) := by
    rw [setIntegral_const, smul_eq_mul, hmass]
    dsimp [c]
    field_simp
  rw [← heL, ← heR]
  refine ⟨setIntegral_mono_on hf (integrable_const _) measurableSet_Ioc hbound, ?_⟩
  intro hs hΔ' hL
  have hgap (t : ℝ) (ht : t ∈ I) : f t < c := by
    have h := tilted_secant_bound_strict (s := s) (U := t+u+v-b-m)
      (M := u-m) (N := v-m) hs (by linarith) (by linarith)
      (by linarith only [ht.2])
    simpa only [f, c, show u-m-(v-m) = u-v by ring] using h
  have hp : 0 < (ρ.restrict I) I := by
    rw [Measure.restrict_apply_self]
    have hr : 0 < ρ.real I := by rw [hmass]; exact mul_pos hL hΔ₀
    exact pos_iff_ne_zero.mpr fun hz => hr.ne' (by simp [measureReal_def, hz])
  exact integral_lt_of_ae_le_of_positive_gap hf (integrable_const c)
    ((ae_restrict_mem (μ := ρ) (s := I) measurableSet_Ioc).mono hbound)
    (hp.trans_le (measure_mono fun t ht => hgap t ht))

end Chord
