module

public import Chord.PoissonIntegerRigidity
public import Chord.PoissonRounding
public import Chord.PoissonSmallQuota
public import Chord.PoissonZero

@[expose] public section

/-! Transfer the checked Poisson rigidity cases from the rescaled
intensity to the challenge variables. -/

open MeasureTheory Set
open scoped ENNReal

namespace Chord

open IntensityApproximation

theorem poisson_bound_of_chordKernelCondition (hK : ChordKernelCondition)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {c l : ℝ} (hc : 1 < c) (hl : 0 < l) (ν : Measure ℝ)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hν : Integrable (fun w : ℝ => w) ν)
    (S : Ω → ℝ) (hS : PoissonSum P c ν S) (hb : 0 ≤ (∫ w, w ∂ν)-l) :
    let b := (∫ w, w ∂ν)-l
    let p := P.real {ω | S ω ≤ b}
    p ≤ Vinf c l ∧ (p = Vinf c l → ∀ᵐ w ∂ν, w = 1) := by
  let b := moment ν-l
  let p := P.real {ω | S ω ≤ b}
  change p ≤ Vinf c l ∧ (p = Vinf c l → _)
  have hweak := poisson_weak_bound_of_chordKernelCondition hK P hc.le hl ν hs hν S hS
  refine ⟨hweak,fun he => ?_⟩
  by_cases hb₀ : b = 0
  · apply (poisson_bound_zero P hc hl ν hs hν S hS hb₀).2
    change P.real {ω | S ω ≤ b} = Vinf c l at he
    simpa only [hb₀] using he
  have hbp : 0 < b := hb.lt_of_ne (Ne.symm hb₀)
  let Q := P.map S
  let := (Measure.isProbabilityMeasure_map_iff hS.1.aemeasurable).mpr (show IsProbabilityMeasure P from inferInstance)
  have hQ : PoissonSum Q c ν id := by
    refine ⟨measurable_id,?_,fun t ht => ?_⟩
    · exact (ae_map_iff hS.1.aemeasurable measurableSet_Ici).mpr hS.2.1
    · rw [integral_map hS.1.aemeasurable (by fun_prop)]
      exact hS.2.2 t ht
  have hcut : Q.real (Iic b) = p := map_measureReal_apply hS.1 measurableSet_Iic
  let η := ENNReal.ofReal c • ν
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hη : Integrable (fun w : ℝ => w) η := hν.smul_measure ENNReal.ofReal_ne_top
  have hsη : ∀ᵐ w ∂η, w ∈ Ioc (0 : ℝ) 1 := Measure.ae_smul_measure hs _
  have hQη : PoissonSum Q 1 η id := poissonSum_scale_intensity hc₀.le (by simpa only [mul_one] using hQ)
  have hx : moment η = c*(b+l) := by
    unfold moment η
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc₀.le,smul_eq_mul]
    change c*moment ν = c*(moment ν-l+l)
    ring
  have hfinite := finiteChordEnvelope_of_kernel hK
  by_cases hsml : b < 1
  · have hh := poisson_scaled_bound_small_quota hc hl ⟨hbp,hsml⟩ hη hsη hQη hx
    rw [hcut,he] at hh
    exact (lt_irrefl _ hh).elim
  by_cases hInt : ∃ k : ℕ, b = k
  · obtain ⟨k,hk⟩ := hInt
    have hX : moment η = c*((k : ℝ)+l) := hk ▸ hx
    have hE : Q.real (Iic (k : ℝ)) = Vinf c l := hk ▸ hcut.trans he
    have hh := poisson_integer_rigidity hη hsη hQη hc hl hX hE
    exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc₀).ne').mp hh
  · let k := ⌊b⌋₊
    let f := b-k
    have hkb : (k : ℝ) ≤ b := Nat.floor_le hbp.le
    have hk₀ : 0 < k := by
      have h₁ : (1 : ℝ) ≤ b := le_of_not_gt hsml
      exact (Nat.le_floor_iff hbp.le).mpr (by simpa only [Nat.cast_one] using h₁)
    have hf : f ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨sub_pos.mpr (hkb.lt_of_ne (fun hh => hInt ⟨k,hh.symm⟩)),?_⟩
      have hh : b < (k : ℝ)+1 := Nat.lt_floor_add_one b
      exact (sub_lt_iff_lt_add).mpr (by simpa only [add_comm] using hh)
    have hbf : b = (k : ℝ)+f := by dsimp only [f]; ring
    have hh := poisson_fractional_lt_of_envelope_and_rounding hfinite poisson_rounding_comparisons
      hη hsη hQη hc hl hk₀ hbf hf hx
    rw [hcut,he] at hh
    exact (lt_irrefl _ hh).elim

end Chord
