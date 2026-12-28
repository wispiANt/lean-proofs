module

public import BoundProof.Bounded45.WeightedLimit
public import Joined.LastStretch.Avg
public import Chord.LaplaceLimit
public import Mathlib.Probability.Distributions.Uniform

@[expose] public section

/-! Finite weighted intensities and finite sample laws for the diverging
deficit, with their exact integral formulas. -/

namespace Bounded45

open Filter Finset MeasureTheory LastStretch
open scoped Topology ENNReal BigOperators

abbrev WeightUnit := Set.Icc (0 : ℝ) 1

noncomputable def weightedEmpirical (n r : ℕ) (w : ℕ → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) : FiniteMeasure WeightUnit :=
  ⟨∑ x ∈ range n, ENNReal.ofReal (w x / r) • Measure.dirac ⟨w x, hw x⟩, by
    constructor
    simp⟩

theorem weightedEmpirical_integral (n r : ℕ) (w : ℕ → ℝ)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (f : WeightUnit → ℝ) :
    (∫ x, f x ∂(weightedEmpirical n r w hw : Measure WeightUnit)) =
      ∑ x ∈ range n, (w x / r) * f ⟨w x, hw x⟩ := by
  change (∫ x, f x ∂(∑ j ∈ range n, ENNReal.ofReal (w j / r) •
    Measure.dirac (⟨w j, hw j⟩ : WeightUnit))) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, smul_eq_mul]
    apply sum_congr rfl
    intro x _
    rw [ENNReal.toReal_ofReal (div_nonneg (hw x).1 (Nat.cast_nonneg _))]
  · intro x _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem weightedEmpirical_mass (n r : ℕ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    ((weightedEmpirical n r w hw).mass : ℝ) = (∑ x ∈ range n, w x) / r := by
  have h := weightedEmpirical_integral n r w hw (fun _ => 1)
  simp only [mul_one, ← sum_div] at h
  rw [integral_const, smul_eq_mul, mul_one] at h
  exact h

theorem weightedEmpirical_kernel (n r : ℕ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (a : ℝ) :
    (∫ x, laplaceKernel a (x : ℝ) ∂(weightedEmpirical n r w hw : Measure WeightUnit)) =
      (∑ x ∈ range n, (1 - Real.exp (-a * w x))) / r := by
  rw [weightedEmpirical_integral, sum_div]
  apply sum_congr rfl
  intro x _
  change w x / r * laplaceKernel a (w x) = _
  by_cases hx : w x = 0
  · simp [hx]
  · rw [laplaceKernel, ite_eq_right hx]
    simp only [div_eq_mul_inv]
    calc
      _ = (w x * (w x)⁻¹) * ((1 - Real.exp (-a * w x)) * (r : ℝ)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hx, one_mul]

noncomputable def weightedSampleLaw (n d : ℕ) (w : ℕ → ℝ) : Measure ℝ :=
  (Measure.uniformOfFinset ((range n).powersetCard d)).map (fun X => ∑ x ∈ X, w x)

theorem weightedSampleLaw_prob {n d : ℕ} (hd : d ≤ n) (w : ℕ → ℝ) :
    IsProbabilityMeasure (weightedSampleLaw n d w) := by
  constructor
  unfold weightedSampleLaw
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
    Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, filter_true, card_powersetCard, card_range]
  exact ENNReal.div_self (by exact_mod_cast (Nat.choose_pos hd).ne') (ENNReal.natCast_ne_top _)

theorem weightedSampleLaw_tail (n d : ℕ) (w : ℕ → ℝ) (a : ℝ) :
    (weightedSampleLaw n d w).real (Set.Iic a) =
      ((((range n).powersetCard d).filter fun X => ∑ x ∈ X, w x ≤ a).card : ℝ) / n.choose d := by
  simp only [weightedSampleLaw, Measure.real, Measure.map_apply Measurable.of_discrete measurableSet_Iic,
    Measure.uniformOfFinset_apply, Set.mem_preimage, Set.mem_Iic, ENNReal.toReal_div,
    ENNReal.toReal_natCast, card_powersetCard, card_range]

theorem weightedSampleLaw_nonneg (n d : ℕ) (w : ℕ → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∀ᵐ x ∂weightedSampleLaw n d w, 0 ≤ x :=
  (ae_map_iff Measurable.of_discrete.aemeasurable (measurableSet_le measurable_const measurable_id)).2
    (ae_of_all _ fun _X => sum_nonneg fun x _ => hw x)

theorem weightedSampleLaw_laplace (n d : ℕ) (w : ℕ → ℝ) (a : ℝ) :
    Chord.laplace (weightedSampleLaw n d w) a =
      avg (range n) d (fun X => Real.exp (-a * ∑ x ∈ X, w x)) := by
  rw [Chord.laplace, weightedSampleLaw, integral_map Measurable.of_discrete.aemeasurable (by fun_prop)]
  unfold Measure.uniformOfFinset avg
  rw [integral_finsetSum_measure]
  · simp only [card_powersetCard, card_range, integral_smul_measure, integral_dirac,
      smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_sum, div_eq_mul_inv]
    rw [mul_comm]
  · intro X hX
    exact (integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr
      (by exact_mod_cast (card_pos.mpr ⟨X, hX⟩).ne'))

end Bounded45
