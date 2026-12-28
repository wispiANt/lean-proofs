module

public import Chord.IndependentUnitLaw
public import Mathlib.Topology.Order.ProjIcc

@[expose] public section

/-! A probability supported on two points of the unit interval has the
weighted Dirac representation used in range compression. -/

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Chord

noncomputable def twoPointLaw (l u : ℝ) (p : ℝ≥0) : Measure ℝ :=
  (1-p) • Measure.dirac l + p • Measure.dirac u

theorem twoPointLaw_integral (l u : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (f : ℝ → ℝ) :
    (∫ y, f y ∂twoPointLaw l u p) = (1-(p : ℝ))*f l+(p : ℝ)*f u := by
  have hl : Integrable f ((1-p) • Measure.dirac l) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hu : Integrable f (p • Measure.dirac u) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [twoPointLaw,integral_add_measure hl hu,integral_smul_nnreal_measure,
    integral_smul_nnreal_measure,integral_dirac,integral_dirac,NNReal.smul_def,
    NNReal.smul_def,NNReal.coe_sub hp,NNReal.coe_one,smul_eq_mul]
  rfl

theorem UnitLaw.exists_twoPointForm {m : ℝ} (μ : UnitLaw m) (hμ : μ.TwoPoint) :
    ∃ l u : ℝ, ∃ p : ℝ≥0, l ∈ Icc 0 1 ∧ u ∈ Icc 0 1 ∧ l ≤ u ∧ p ≤ 1 ∧
      μ.measure = twoPointLaw l u p ∧ m = (1-(p : ℝ))*l+(p : ℝ)*u := by
  obtain ⟨a,b,hab⟩ := hμ
  let clamp (y : ℝ) : ℝ := (Set.projIcc 0 1 zero_le_one y : Icc (0 : ℝ) 1)
  let l := min (clamp a) (clamp b)
  let u := max (clamp a) (clamp b)
  have hc (t : ℝ) : clamp t ∈ Icc 0 1 := (Set.projIcc 0 1 zero_le_one t).property
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨le_min (hc a).1 (hc b).1,(min_le_left _ _).trans (hc a).2⟩
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨(hc a).1.trans (le_max_left _ _),max_le (hc a).2 (hc b).2⟩
  have hle : l ≤ u := (min_le_left _ _).trans (le_max_left _ _)
  have hs : ∀ᵐ y ∂μ.measure, y ∈ ({l,u} : Set ℝ) := by
    filter_upwards [μ.support,hab] with y hy h
    have hy' : clamp y = y := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hy)
    rcases le_total (clamp a) (clamp b) with hh | hh
    · simp only [l,u,min_eq_left hh,max_eq_right hh,mem_insert_iff,mem_singleton_iff]
      rcases h with rfl | rfl
      · exact Or.inl hy'.symm
      · exact Or.inr hy'.symm
    · simp only [l,u,min_eq_right hh,max_eq_left hh,mem_insert_iff,mem_singleton_iff]
      rcases h with rfl | rfl
      · exact Or.inr hy'.symm
      · exact Or.inl hy'.symm
  obtain ⟨p,hp,he⟩ : ∃ p : ℝ≥0, p ≤ 1 ∧ μ.measure = twoPointLaw l u p := by
    rcases hle.eq_or_lt with h | h
    · have hsingle : ∀ᵐ y ∂μ.measure, y ∈ ({l} : Set ℝ) := by simpa [← h] using hs
      have hrest := Measure.restrict_eq_self_of_ae_mem hsingle
      have hm₀ : μ.measure {l} = 1 := by
        have h := congrArg (fun P : Measure ℝ => P univ) hrest
        simpa only [Measure.restrict_apply_univ,measure_univ] using h
      refine ⟨0,zero_le_one,?_⟩
      simpa [twoPointLaw,hm₀,Measure.restrict_singleton] using hrest.symm
    · have hrest : μ.measure = μ.measure {l} • Measure.dirac l + μ.measure {u} • Measure.dirac u := by
        rw [← Measure.restrict_singleton,← Measure.restrict_singleton,
          ← Measure.restrict_union (disjoint_singleton.mpr h.ne) (measurableSet_singleton u),
          show ({l} : Set ℝ) ∪ {u} = {l,u} by simp only [singleton_union]]
        exact (Measure.restrict_eq_self_of_ae_mem hs).symm
      have hsum : μ.measure {l}+μ.measure {u} = 1 := by
        have h := congrArg (fun P : Measure ℝ => P univ) hrest
        simpa only [add_apply,smul_apply,measure_univ,smul_eq_mul,mul_one] using h.symm
      let p := (μ.measure {u}).toNNReal
      have hpu : (p : ℝ≥0∞) = μ.measure {u} := ENNReal.coe_toNNReal (measure_ne_top _ _)
      have hp : p ≤ 1 := ENNReal.coe_le_coe.mp (hpu.symm ▸ prob_le_one)
      refine ⟨p,hp,?_⟩
      have ha : μ.measure {l} = ((1-p : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.coe_sub,ENNReal.coe_one,hpu,← hsum,ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
      rw [hrest,ha,← hpu,twoPointLaw]
      rfl
  refine ⟨l,u,p,hl,hu,hle,hp,he,?_⟩
  rw [← μ.mean,he,twoPointLaw_integral l u p hp (fun y => y)]

end Chord
