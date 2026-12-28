module

public import Joined.Components
public import Joined.SparseSplitMass
public import Joined.SplitQuantileLaw

@[expose] public section

/-! Agreement between the finite split-CDF interface and the measurable
natural-valued quantile used in the coupling construction. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

def splitCDF (l h s : ℕ) (y : ℤ) : ℝ :=
  ((slice l h).filter fun X => (countPrefix X s : ℤ) ≤ y).card / (l.choose h : ℝ)

def Phi (z : ℝ) : ℝ := (gaussianReal 0 1 (Set.Iic z)).toReal

def splitQuantile (l h s y : ℕ) (z : ℝ) : Prop :=
  splitCDF l h s ((y : ℤ) - 1) < Phi z ∧ Phi z ≤ splitCDF l h s y

def splitCountLaw (l h s : ℕ) : Measure ℕ :=
  (Measure.uniformOfFinset (slice l h)).map (fun X => countPrefix X s)

theorem split_count_law_prob {l h : ℕ} (hh : h ≤ l) (s : ℕ) :
    IsProbabilityMeasure (splitCountLaw l h s) := by
  have hne : (slice l h).Nonempty := by
    apply powersetCard_nonempty.mpr
    simpa using hh
  constructor
  rw [splitCountLaw, Measure.map_apply Measurable.of_discrete MeasurableSet.univ,
    Set.preimage_univ, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast (Finset.card_pos.mpr hne).ne') (ENNReal.natCast_ne_top _)

private theorem split_CDF_eval (l h s y : ℕ) :
    splitCDF l h s y = (splitCountLaw l h s).real (Set.Iic y) := by
  rw [splitCountLaw, measureReal_def, Measure.map_apply Measurable.of_discrete measurableSet_Iic,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, splitCDF]
  have hcard : (slice l h).card = l.choose h := by
    simp [slice]
  rw [hcard]
  simp only [Set.mem_preimage, Set.mem_Iic, Int.ofNat_le]

private theorem phi_pos (z : ℝ) : 0 < Phi z := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have h₀ : gaussianReal 0 1 (Set.Ioc (z-1) z) = 0 :=
    measure_mono_null (fun _ hx => hx.2) h
  have hz := gaussianReal_absolutelyContinuous' 0 one_ne_zero h₀
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hz
  linarith

/-- The paper's strict lower and weak upper CDF inequalities determine
the same count as the measurable Gaussian quantile, including at atoms. -/
theorem splitQuantile_eq_gaussianNatQuantile {l h s y : ℕ} (hh : h ≤ l) (z : ℝ) :
    splitQuantile l h s y z ↔ y = gaussianNatQuantile (splitCountLaw l h s) z := by
  have := split_count_law_prob hh s
  have he : ∀ k : ℕ, Phi z ≤ splitCDF l h s k ↔
      gaussianNatQuantile (splitCountLaw l h s) z ≤ k := by
    intro k
    rw [split_CDF_eval, gaussianNatQuantile_le, cdf_eq_real, Phi]
    rfl
  unfold splitQuantile
  rw [he]
  cases y with
  | zero =>
      have hzero : splitCDF l h s (-1) = 0 := by
        unfold splitCDF
        rw [Finset.filter_false_of_mem (fun X _ => by exact_mod_cast
          (show ¬ ((countPrefix X s : ℕ) : ℤ) ≤ -1 by omega))]
        simp
      norm_num [hzero, phi_pos, eq_comm]
  | succ y =>
      have hsub : ((y+1 : ℕ) : ℤ) - 1 = y := by omega
      rw [hsub, ← not_le, he]
      omega

theorem splitQuantile_le_count {l h s y : ℕ} (hh : h ≤ l) (z : ℝ)
    (hy : splitQuantile l h s y z) : y ≤ h := by
  have := split_count_law_prob hh s
  rw [(splitQuantile_eq_gaussianNatQuantile hh z).mp hy, gaussianNatQuantile_le, cdf_eq_real,
    ← split_CDF_eval]
  have hone : splitCDF l h s h = 1 := by
    unfold splitCDF
    have hfilter (X : Finset (Fin l)) (hX : X ∈ slice l h) :
        (countPrefix X s : ℤ) ≤ h := by
      apply Nat.cast_le.mpr
      rw [← (mem_powersetCard.mp hX).2]
      exact card_le_card (filter_subset _ _)
    rw [Finset.filter_true_of_mem hfilter]
    have hden : (l.choose h : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hh).ne'
    simp [slice, hden]
  rw [hone]
  rw [← cdf_eq_real]
  exact cdf_le_one _ _

end Diffuse
