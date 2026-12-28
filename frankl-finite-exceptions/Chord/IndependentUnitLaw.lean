module

public import Chord.TwoPointReduction

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Chord

structure UnitLaw (m : ℝ) where
  measure : Measure ℝ
  probability : IsProbabilityMeasure measure
  support : ∀ᵐ w ∂measure, w ∈ Icc (0 : ℝ) 1
  mean : (∫ w, w ∂measure) = m

instance {m : ℝ} (μ : UnitLaw m) : IsProbabilityMeasure μ.measure := μ.probability

def UnitLaw.TwoPoint {m : ℝ} (μ : UnitLaw m) : Prop :=
  ∃ l u : ℝ, ∀ᵐ y ∂μ.measure, y = l ∨ y = u

def UnitLaw.Bernoulli {m : ℝ} (μ : UnitLaw m) : Prop :=
  ∀ᵐ y ∂μ.measure, y ∈ ({0,1} : Set ℝ)

theorem UnitLaw.integrable_id {m : ℝ} (μ : UnitLaw m) : Integrable (fun w : ℝ => w) μ.measure :=
  (integrable_const (1 : ℝ)).mono_nonneg measurable_id.aestronglyMeasurable
    (μ.support.mono fun _ h => h.1) (μ.support.mono fun _ h => h.2)

theorem UnitLaw.mean_mem {m : ℝ} (μ : UnitLaw m) : m ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← μ.mean]
    exact integral_nonneg_of_ae (μ.support.mono fun _ h => h.1)
  · rw [← μ.mean]
    have h := integral_mono_ae μ.integrable_id (integrable_const (1 : ℝ))
      (μ.support.mono fun _ h => h.2)
    simpa using h

theorem UnitLaw.mean_interior_of_not_twoPoint {m : ℝ} (μ : UnitLaw m) (hμ : ¬ μ.TwoPoint) :
    m ∈ Ioo 0 1 := by
  have hm := μ.mean_mem
  constructor
  · exact hm.1.lt_of_ne fun he => by
      have hm' : m = 0 := he.symm
      have hf := (μ.support.mono fun _ h => h.1)
      have hz : (∫ w, w ∂μ.measure) = 0 := μ.mean.trans hm'
      have hae := (integral_eq_zero_iff_of_nonneg_ae hf μ.integrable_id).mp hz
      apply hμ
      exact ⟨0,0,hae.mono fun _ h => Or.inl h⟩
  · exact hm.2.lt_of_ne fun he => by
      have hf : (fun w : ℝ => w) ≤ᵐ[μ.measure] fun _ => (1 : ℝ) :=
        μ.support.mono fun _ h => h.2
      have hz : (∫ w, w ∂μ.measure) = ∫ _w, (1 : ℝ) ∂μ.measure := by simp [μ.mean,he]
      have hae := (integral_eq_iff_of_ae_le μ.integrable_id (integrable_const 1) hf).mp hz
      apply hμ
      exact ⟨1,1,hae.mono fun _ h => Or.inl h⟩

noncomputable def UnitLaw.point {m : ℝ} (hm : m ∈ Icc 0 1) : UnitLaw m :=
  ⟨Measure.dirac m, inferInstance, by simpa [ae_dirac_eq] using hm, by simp⟩

theorem UnitLaw.point_twoPoint {m : ℝ} (hm : m ∈ Icc 0 1) : (UnitLaw.point hm).TwoPoint :=
  ⟨m,m,by simp [UnitLaw.point,ae_dirac_eq]⟩

theorem UnitLaw.point_not_Bernoulli {m : ℝ} (hm : m ∈ Ioo 0 1) :
    ¬ (UnitLaw.point (Ioo_subset_Icc_self hm)).Bernoulli := by
  simp [UnitLaw.Bernoulli, UnitLaw.point, ae_dirac_eq, hm.1.ne', hm.2.ne]

theorem exists_twoPoint_UnitLaw {m l u : ℝ} (h₀ : 0 ≤ l) (hl : l < m)
    (hu : m < u) (h₁ : u ≤ 1) :
    ∃ μ : UnitLaw m, μ.TwoPoint ∧
      ((l ≠ 0 ∨ u ≠ 1) → ¬ μ.Bernoulli) ∧
      ∀ f : ℝ → ℝ, (∫ y, f y ∂μ.measure) = ((u-m)*f l+(m-l)*f u)/(u-l) := by
  have hd : 0 < u-l := sub_pos.mpr (hl.trans hu)
  let a : ℝ≥0 := ⟨(u-m)/(u-l), div_nonneg (sub_nonneg.mpr hu.le) hd.le⟩
  let b : ℝ≥0 := ⟨(m-l)/(u-l), div_nonneg (sub_nonneg.mpr hl.le) hd.le⟩
  let ν := a • Measure.dirac l + b • Measure.dirac u
  have hsum : a+b = 1 := by
    apply NNReal.eq
    change (u-m)/(u-l)+(m-l)/(u-l) = 1
    field_simp
    ring
  have hprob : IsProbabilityMeasure ν := by
    constructor
    change (a • Measure.dirac l + b • Measure.dirac u) univ = 1
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ]
    change (↑a : ℝ≥0∞)*1+(↑b : ℝ≥0∞)*1 = 1
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) hsum
  have hsupp : ∀ᵐ y ∂ν, y ∈ Icc (0 : ℝ) 1 := by
    apply ae_add_measure_iff.mpr
    exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq,h₀,(hl.trans hu).le.trans h₁]) _,
      Measure.ae_smul_measure (by simp [ae_dirac_eq,h₀.trans (hl.trans hu).le,h₁]) _⟩
  have hi (f : ℝ → ℝ) :
      (∫ y, f y ∂ν) = ((u-m)*f l+(m-l)*f u)/(u-l) := by
    have ha : Integrable f (a • Measure.dirac l) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    have hb : Integrable f (b • Measure.dirac u) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    change (∫ y, f y ∂(a • Measure.dirac l + b • Measure.dirac u)) = _
    rw [integral_add_measure ha hb, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
      integral_dirac, integral_dirac]
    change (u-m)/(u-l)*f l+(m-l)/(u-l)*f u = _
    ring
  have hmean : (∫ y, y ∂ν) = m := by
    rw [hi _]
    field_simp
    ring
  let μ : UnitLaw m := ⟨ν,hprob,hsupp,hmean⟩
  refine ⟨μ, ⟨l,u,?_⟩, ?_, hi⟩
  · apply ae_add_measure_iff.mpr
    exact ⟨Measure.ae_smul_measure (by simp [ae_dirac_eq]) _,
      Measure.ae_smul_measure (by simp [ae_dirac_eq]) _⟩
  · rintro h hBern
    obtain ⟨hleft,hright⟩ := ae_add_measure_iff.mp hBern
    have ha : a ≠ 0 := (NNReal.coe_pos.mp (show (0 : ℝ) < a from div_pos (sub_pos.mpr hu) hd)).ne'
    have hb : b ≠ 0 := (NNReal.coe_pos.mp (show (0 : ℝ) < b from div_pos (sub_pos.mpr hl) hd)).ne'
    have hale : l ∈ ({0,1} : Set ℝ) := by
      rw [Measure.ae_smul_measure_eq ha, ae_dirac_eq] at hleft
      exact hleft
    have hule : u ∈ ({0,1} : Set ℝ) := by
      rw [Measure.ae_smul_measure_eq hb, ae_dirac_eq] at hright
      exact hright
    have hl₀ : l = 0 := (mem_insert_iff.mp hale).resolve_right (by
      have hlt : l < 1 := (hl.trans hu).trans_le h₁
      simpa only [mem_singleton_iff] using hlt.ne)
    have hu₁ : u = 1 := (mem_insert_iff.mp hule).resolve_left (h₀.trans_lt (hl.trans hu)).ne'
    exact h.elim (fun hh => hh hl₀) (fun hh => hh hu₁)

end Chord
