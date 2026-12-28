module

public import Chord.ExtremalCompactness
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory

namespace Chord

theorem iidLowerTail_scale_le {d : ℕ} {b t : ℝ} (ht : t ≤ 1)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ w ∂μ, 0 ≤ w) :
    iidLowerTail d μ b ≤ iidLowerTail d (μ.map (fun w => t*w)) b := by
  let Q := Measure.pi (fun _ : Fin d => μ)
  let f (w : ℝ) := t*w
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hprob : IsProbabilityMeasure (μ.map f) := ⟨by
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hπ : Q.map (fun (ω : Fin d → ℝ) i => f (ω i)) =
      Measure.pi (fun _ : Fin d => μ.map f) :=
    Measure.pi_map_pi (fun _ => hf.aemeasurable)
  rw [iidLowerTail_eq, iidLowerTail_eq, show (fun w : ℝ => t*w) = f from rfl, ← hπ,
    map_measureReal_apply (by fun_prop) (measurableSet_le (measurable_iidSum d) measurable_const)]
  apply (ENNReal.toReal_mono (measure_ne_top _ _))
  apply measure_mono_ae
  have he (i : Fin d) : ∀ᵐ ω ∂Q, 0 ≤ ω i :=
    (measurePreserving_eval (fun _ : Fin d => μ) i).quasiMeasurePreserving.ae hμ
  filter_upwards [ae_all_iff.mpr he] with ω hω h
  change (∑ i : Fin d, t * ω i) ≤ b
  have hh (i : Fin d) : t * ω i ≤ ω i := by
    simpa using (mul_le_mul_of_nonneg_right ht (hω i))
  exact (Finset.sum_le_sum (fun i _ => hh i)).trans h

theorem maximizingIID_antitone_mean {d : ℕ} {b m m' : ℝ} (hm₀ : 0 ≤ m)
    (hmm' : m ≤ m') (μ μ' : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ' : ∀ᵐ w ∂μ', w ∈ Set.Icc (0 : ℝ) 1) (hmean' : (∫ w, w ∂μ') = m')
    (hmax : IsMaximizingIID d b m μ) :
    iidLowerTail d μ' b ≤ iidLowerTail d μ b := by
  let t := m/m'
  let f (w : ℝ) := t*w
  let ρ := μ'.map f
  have ht₀ : 0 ≤ t := div_nonneg hm₀ (hm₀.trans hmm')
  have ht : t ≤ 1 := by
    rcases (hm₀.trans hmm').eq_or_lt with h | h
    · simp [t, ← h]
    · exact (div_le_one h).mpr hmm'
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hρ : IsProbabilityMeasure ρ := ⟨by
    change μ'.map f Set.univ = 1
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsupp : ∀ᵐ w ∂ρ, w ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_map_iff (p := fun w : ℝ => w ∈ Set.Icc (0 : ℝ) 1) hf.aemeasurable
      measurableSet_Icc).mpr (hμ'.mono fun w hw =>
        ⟨mul_nonneg ht₀ hw.1, (mul_le_mul_of_nonneg_left hw.2 ht₀).trans (by simpa using ht)⟩)
  have hm : (∫ w, w ∂ρ) = m := by
    change (∫ w, id w ∂(μ'.map f)) = m
    rw [integral_map hf.aemeasurable aestronglyMeasurable_id]
    change (∫ w, t*w ∂μ') = m
    rw [integral_const_mul, hmean']
    rcases eq_or_ne m' 0 with h | h
    · have hm' : m = 0 := by linarith
      simp [h, hm']
    · exact div_mul_cancel₀ m h
  exact (iidLowerTail_scale_le ht μ' (hμ'.mono fun _ h => h.1)).trans (hmax ρ hsupp hm)

end Chord
