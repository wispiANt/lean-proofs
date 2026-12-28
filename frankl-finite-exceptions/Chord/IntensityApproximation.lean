module

public import Chord.RareJump
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-! Finite intensities with the same first moment as the original intensity.
Truncate the small jumps and use an atom at one to replace the lost mean. -/

open Filter MeasureTheory
open scoped Topology

namespace Chord.IntensityApproximation

noncomputable def cutoff (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

noncomputable def trim (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  ν.restrict (Set.Ioi (cutoff n))

noncomputable def moment (ν : Measure ℝ) : ℝ := ∫ w, w ∂ν

noncomputable def complete (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  trim ν n + ENNReal.ofReal (moment ν - moment (trim ν n)) • Measure.dirac 1

noncomputable def trials (c : ℝ) (η : Measure ℝ) (n : ℕ) : ℕ :=
  n + 1 + ⌈c * η.real Set.univ⌉₊

theorem trials_pos (c : ℝ) (η : Measure ℝ) (n : ℕ) : 0 < trials c η n := by
  unfold trials
  omega

theorem tendsto_trials (c : ℝ) (η : ℕ → Measure ℝ) :
    Tendsto (fun n => trials c (η n) n) atTop atTop :=
  tendsto_atTop_mono (fun n => show n ≤ trials c (η n) n from by unfold trials; omega) tendsto_id

theorem trial_mass_le (c : ℝ) (η : Measure ℝ) (n : ℕ) :
    c / (trials c η n : ℝ) * η.real Set.univ ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_one (by exact_mod_cast trials_pos c η n)]
  exact (Nat.le_ceil _).trans (by exact_mod_cast
    (show ⌈c * η.real Set.univ⌉₊ ≤ trials c η n by unfold trials; omega))

variable {ν : Measure ℝ}

theorem trim_finite (hw : Integrable (fun w : ℝ => w) ν) (n : ℕ) :
    IsFiniteMeasure (trim ν n) := by
  refine ⟨?_⟩
  simp only [trim, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact hw.measure_gt_lt_top (show 0 < cutoff n by unfold cutoff; positivity)

theorem trim_moment_le (hs : ∀ᵐ w ∂ν, 0 ≤ w)
    (hw : Integrable (fun w : ℝ => w) ν) (n : ℕ) : moment (trim ν n) ≤ moment ν :=
  integral_mono_measure Measure.restrict_le_self hs hw

theorem complete_finite (hw : Integrable (fun w : ℝ => w) ν) (n : ℕ) :
    IsFiniteMeasure (complete ν n) := by
  have := trim_finite hw n
  have : IsFiniteMeasure
      (ENNReal.ofReal (moment ν - moment (trim ν n)) • Measure.dirac (1 : ℝ)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold complete
  infer_instance

theorem complete_support (hs : ∀ᵐ w ∂ν, w ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    ∀ᵐ w ∂complete ν n, w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [complete, ae_add_measure_iff]
  refine ⟨ae_restrict_of_ae (hs.mono fun _ h => ⟨h.1.le, h.2⟩),
    Measure.ae_smul_measure ?_ _⟩
  simp [ae_dirac_eq]

theorem tendsto_cutoff : Tendsto cutoff atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hform : cutoff = (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
    funext n
    simp [cutoff, one_div]
  rw [hform]
  exact tendsto_inv_atTop_zero.comp ht

theorem tendsto_integral_trim {f : ℝ → ℝ} (hs : ∀ᵐ w ∂ν, 0 < w) (hf : Integrable f ν) :
    Tendsto (fun n => ∫ w, f w ∂trim ν n) atTop (𝓝 (∫ w, f w ∂ν)) := by
  simp only [trim, ← integral_indicator measurableSet_Ioi]
  apply tendsto_integral_of_dominated_convergence (fun w => ‖f w‖)
  · exact fun n => hf.aestronglyMeasurable.indicator measurableSet_Ioi
  · exact hf.norm
  · intro n
    exact ae_of_all _ fun w => by
      by_cases hw : w ∈ Set.Ioi (cutoff n)
      · simp [Set.indicator_of_mem hw]
      · simp [Set.indicator_of_notMem hw]
  · filter_upwards [hs] with w hw
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_cutoff.eventually (Iio_mem_nhds hw)] with n hn
    exact (Set.indicator_of_mem (show w ∈ Set.Ioi (cutoff n) from hn) _).symm

theorem integral_complete {f : ℝ → ℝ} (hs : ∀ᵐ w ∂ν, 0 ≤ w)
    (hw : Integrable (fun w : ℝ => w) ν) (hf : Integrable f ν) (n : ℕ) :
    (∫ w, f w ∂complete ν n) =
      (∫ w, f w ∂trim ν n) + (moment ν - moment (trim ν n)) * f 1 := by
  have htrim : Integrable f (trim ν n) := hf.mono_measure Measure.restrict_le_self
  rw [complete, integral_add_measure htrim
    ((integrable_dirac (by simp) : Integrable f (Measure.dirac (1 : ℝ))).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sub_nonneg.mpr (trim_moment_le hs hw n))]
  rfl

theorem complete_moment (hs : ∀ᵐ w ∂ν, 0 ≤ w) (hw : Integrable (fun w : ℝ => w) ν) (n : ℕ) :
    moment (complete ν n) = moment ν := by
  change (∫ w, w ∂complete ν n) = moment ν
  rw [integral_complete hs hw hw]
  change moment (trim ν n) + (moment ν - moment (trim ν n)) * (1 : ℝ) = moment ν
  simp only [mul_one]
  ring

theorem tendsto_integral_complete {f : ℝ → ℝ} (hs : ∀ᵐ w ∂ν, 0 < w)
    (hw : Integrable (fun w : ℝ => w) ν) (hf : Integrable f ν) :
    Tendsto (fun n => ∫ w, f w ∂complete ν n) atTop (𝓝 (∫ w, f w ∂ν)) := by
  have ht := tendsto_integral_trim hs hf
  have hm : Tendsto (fun n => moment ν - moment (trim ν n)) atTop (𝓝 0) := by
    simpa [moment] using (tendsto_const_nhds (x := moment ν)).sub (tendsto_integral_trim hs hw)
  simpa only [integral_complete (hs.mono fun _ h => h.le) hw hf, zero_mul, add_zero] using
    ht.add (hm.mul_const (f 1))

end Chord.IntensityApproximation
