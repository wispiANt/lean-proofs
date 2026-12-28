module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.Interval.Finset.Fin
public import Joined.WindowMerge.MarkGridLaw

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace WindowMerge

noncomputable section

/-- The continuous one-mark distribution on a positive clip. The atom
above the clip represents an exchange that is never observed. -/
def scaleContinuousMarks {α : Type*} [MeasurableSpace α] (κ : ℝ) (μ : Measure α) : Measure α :=
  ENNReal.ofReal κ • μ

def continuousMarkLaw (κ u : ℝ) : Measure ℝ :=
  scaleContinuousMarks κ (volume.restrict (Set.Ioc 0 u)) +
    scaleContinuousMarks (1-κ*u) (Measure.dirac (u+1))

theorem continuous_mark_probability (κ u : ℝ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (h : κ*u ≤ 1) :
    IsProbabilityMeasure (continuousMarkLaw κ u) := by
  refine ⟨?_⟩
  simp only [continuousMarkLaw,scaleContinuousMarks,add_apply,smul_apply,Measure.restrict_apply_univ,
    Real.volume_Ioc,sub_zero,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_mul hκ,← ENNReal.ofReal_add (mul_nonneg hκ hu) (sub_nonneg.mpr h),
    add_sub_cancel,ENNReal.ofReal_one]

theorem continuous_mark_cdf (κ u s : ℝ) (hκ : 0 ≤ κ) (hs₀ : 0 ≤ s) (hs : s ≤ u) :
    continuousMarkLaw κ u (Set.Iio s) = ENNReal.ofReal (κ*s) := by
  have hmem : u+1 ∉ Set.Iio s := by simp only [Set.mem_Iio,not_lt]; linarith
  have hi : Set.Iio s ∩ Set.Ioc 0 u = Set.Ioo 0 s := by
    ext x
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.le.trans hs⟩
  simp only [continuousMarkLaw,scaleContinuousMarks,add_apply,smul_apply,
    Measure.restrict_apply measurableSet_Iio,hi,Real.volume_Ioo,
    Measure.dirac_apply' _ measurableSet_Iio,Set.indicator_of_notMem hmem,smul_eq_mul,sub_zero,mul_zero,add_zero]
  rw [ENNReal.ofReal_mul hκ]

/-- The first observation strictly after the mark, with a final bin
for a mark unseen on the grid. -/
def continuousMarkBin {n : ℕ} (t : Fin (n+1) → ℝ) (x : ℝ) : Fin (n+2) :=
  ⟨(Finset.univ.filter fun i => t i ≤ x).card,
    lt_of_le_of_lt (Finset.card_filter_le _ _) (by simp)⟩

theorem continuous_mark_bin_iff {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t)
    (x : ℝ) (j : Fin (n+1)) : (continuousMarkBin t x).val ≤ j.val ↔ x < t j := by
  let U := Finset.univ.filter fun i => t i ≤ x
  change U.card ≤ j.val ↔ x < t j
  constructor
  · intro hc
    by_contra! hx
    have hsub : Finset.Iic j ⊆ U := fun i hi =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (ht (Finset.mem_Iic.1 hi)).trans hx⟩
    have h := Finset.card_le_card hsub
    rw [Fin.card_Iic] at h
    omega
  · intro hx
    have hsub : U ⊆ Finset.Iio j := by
      intro i hi
      rw [Finset.mem_Iio]
      by_contra! hj
      exact (not_le_of_gt hx) ((ht hj).trans (Finset.mem_filter.1 hi).2)
    have h := Finset.card_le_card hsub
    rwa [Fin.card_Iio] at h

theorem continuous_mark_grid_cdf {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t)
    (κ u : ℝ) (hκ : 0 ≤ κ) (h₀ : ∀ j, 0 ≤ t j) (hu : ∀ j, t j ≤ u) (j : Fin (n+1)) :
    continuousMarkLaw κ u {x | (continuousMarkBin t x).val ≤ j.val} = ENNReal.ofReal (κ*t j) := by
  have h : {x | (continuousMarkBin t x).val ≤ j.val} = Set.Iio (t j) :=
    Set.ext fun x => continuous_mark_bin_iff t ht x j
  rw [h,continuous_mark_cdf κ u (t j) hκ (h₀ j) (hu j)]

private theorem measurableSet_mark_bin_lt {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t) (k : ℕ) :
    MeasurableSet {x | (continuousMarkBin t x).val < k} := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hk : k < n+1
    · have he : {x | (continuousMarkBin t x).val < k+1} = Set.Iio (t ⟨k,hk⟩) :=
        Set.ext fun x => (Nat.lt_succ_iff).trans (continuous_mark_bin_iff t ht x ⟨k,hk⟩)
      rw [he]
      exact measurableSet_Iio
    · have he : {x | (continuousMarkBin t x).val < k+1} = Set.univ := by
        ext x
        have h := (continuousMarkBin t x).isLt
        simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]
        omega
      rw [he]
      exact MeasurableSet.univ

private theorem continuous_mark_grid_prefix {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t)
    (κ u : ℝ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hclip : κ*u ≤ 1)
    (h₀ : ∀ j, 0 ≤ t j) (h₁ : ∀ j, t j ≤ u) (k : ℕ) :
    (continuousMarkLaw κ u).real {x | (continuousMarkBin t x).val < k} = gridMarkCDF t κ k := by
  cases k with
  | zero => simp [gridMarkCDF]
  | succ k =>
    rw [gridMarkCDF]
    split
    · rename_i hk
      have h := continuous_mark_grid_cdf t ht κ u hκ h₀ h₁ ⟨k,hk⟩
      have he : {x | (continuousMarkBin t x).val < k+1} = {x | (continuousMarkBin t x).val ≤ k} :=
        Set.ext fun _ => Nat.lt_succ_iff
      rw [he,measureReal_def,h,ENNReal.toReal_ofReal (mul_nonneg hκ (h₀ _))]
    · rename_i hk
      have he : {x | (continuousMarkBin t x).val < k+1} = Set.univ := by
        ext x
        have h := (continuousMarkBin t x).isLt
        simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true]
        omega
      rw [he,measureReal_def,(continuous_mark_probability κ u hκ hu hclip).measure_univ,ENNReal.toReal_one]

private theorem continuous_mark_fiber {n : ℕ} (t : Fin (n+1) → ℝ) (b : Fin (n+2)) :
    {x | continuousMarkBin t x = b} =
      {x | (continuousMarkBin t x).val < b.val+1} \ {x | (continuousMarkBin t x).val < b.val} := by
  ext x
  simp only [Set.mem_setOf_eq,Set.mem_sdiff,Fin.ext_iff]
  omega

theorem continuous_mark_grid_mass {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t)
    (κ u : ℝ) (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hclip : κ*u ≤ 1)
    (h₀ : ∀ j, 0 ≤ t j) (h₁ : ∀ j, t j ≤ u) (b : Fin (n+2)) :
    (continuousMarkLaw κ u).real {x | continuousMarkBin t x = b} = gridMarkMass t κ b := by
  letI := continuous_mark_probability κ u hκ hu hclip
  have hsub : {x | (continuousMarkBin t x).val < b.val} ⊆
      {x | (continuousMarkBin t x).val < b.val+1} := fun _ hx => Nat.lt_succ_of_lt hx
  rw [continuous_mark_fiber,measureReal_sdiff hsub (measurableSet_mark_bin_lt t ht _),
    continuous_mark_grid_prefix t ht κ u hκ hu hclip h₀ h₁,
    continuous_mark_grid_prefix t ht κ u hκ hu hclip h₀ h₁,gridMarkMass]

theorem continuous_mark_product_grid_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t)
    (κ : ι → ℝ) (u : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hu : 0 ≤ u) (hclip : ∀ i, κ i*u ≤ 1)
    (h₀ : ∀ j, 0 ≤ t j) (h₁ : ∀ j, t j ≤ u) (b : ι → Fin (n+2)) :
    (Measure.pi fun i => continuousMarkLaw (κ i) u).real
      {x : ι → ℝ | ∀ i, continuousMarkBin t (x i) = b i} = ∏ i, gridMarkMass t (κ i) (b i) := by
  classical
  letI (i : ι) := continuous_mark_probability (κ i) u (hκ i) hu (hclip i)
  have he : {x : ι → ℝ | ∀ i, continuousMarkBin t (x i) = b i} =
      Set.univ.pi (fun i => {x | continuousMarkBin t x = b i}) := by
    ext x
    simp
  rw [he,measureReal_def,Measure.pi_pi,ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ =>
    continuous_mark_grid_mass t ht (κ i) u (hκ i) hu (hclip i) h₀ h₁ (b i)

theorem continuous_mark_bin_measurable {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t) :
    Measurable (continuousMarkBin t) := by
  intro S _
  have he : continuousMarkBin t ⁻¹' S =
      ⋃ b : S, {x | continuousMarkBin t x = b.val} := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_setOf_eq,Subtype.exists]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨b,h,hb⟩ => hb ▸ h⟩
  rw [he]
  refine MeasurableSet.iUnion fun b => ?_
  rw [continuous_mark_fiber]
  exact (measurableSet_mark_bin_lt t ht _).diff (measurableSet_mark_bin_lt t ht _)

theorem continuous_mark_product_grid_lintegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (t : Fin (n+1) → ℝ) (ht : Monotone t)
    (κ : ι → ℝ) (u : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hu : 0 ≤ u) (hclip : ∀ i, κ i*u ≤ 1)
    (h₀ : ∀ j, 0 ≤ t j) (h₁ : ∀ j, t j ≤ u) (f : (ι → Fin (n+2)) → ℝ≥0∞) :
    (∫⁻ x, f (fun i => continuousMarkBin t (x i)) ∂(Measure.pi fun i => continuousMarkLaw (κ i) u)) =
      ∑ b, f b*ENNReal.ofReal (∏ i, gridMarkMass t (κ i) (b i)) := by
  classical
  letI (i : ι) := continuous_mark_probability (κ i) u (hκ i) hu (hclip i)
  let μ := Measure.pi fun i => continuousMarkLaw (κ i) u
  let g (x : ι → ℝ) (i : ι) := continuousMarkBin t (x i)
  have hg : Measurable g := .of_eval fun i => (continuous_mark_bin_measurable t ht).comp (measurable_pi_apply i)
  have hf : Measurable f := measurable_of_finite f
  change (∫⁻ x, f (g x) ∂μ) = _
  rw [← lintegral_map hf hg, lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => congrArg (fun m => f b*m) ?_
  have he : g ⁻¹' {b} = {x | ∀ i, continuousMarkBin t (x i) = b i} := by
    ext x
    simp [g,funext_iff]
  rw [Measure.map_apply hg (measurableSet_singleton _),he]
  have hreal := continuous_mark_product_grid_mass t ht κ u hκ hu hclip h₀ h₁ b
  rw [← hreal,measureReal_def,ENNReal.ofReal_toReal]
  exact measure_ne_top μ _

end
end WindowMerge
