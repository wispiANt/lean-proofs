module

public import Joined.WindowMerge.ContinuousMarkLaw

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace WindowMerge

noncomputable section

def restrictContinuousMark (u s : ℝ) : ℝ := if s ≤ u then s else u+1

theorem restrict_continuous_mark_measurable (u : ℝ) : Measurable (restrictContinuousMark u) :=
  measurable_id.ite measurableSet_Iic measurable_const

/-- The shorter continuous mark experiment is the exact restriction of
the longer one, with marks after the shorter clip put at its unobserved
atom. -/
theorem continuous_mark_restrict (κ u U : ℝ) (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (huU : u ≤ U) (hcap : κ*U ≤ 1) :
    (continuousMarkLaw κ U).map (restrictContinuousMark u) = continuousMarkLaw κ u := by
  let f := restrictContinuousMark u
  have hf : Measurable f := restrict_continuous_mark_measurable u
  have he : Ioc (0:ℝ) U = Ioc 0 u ∪ Ioc u U := by
    ext x
    constructor
    · intro hx
      by_cases h : x ≤ u
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,hx.2⟩
    · rintro (hx | hx)
      · exact ⟨hx.1,hx.2.trans huU⟩
      · exact ⟨hu.trans_lt hx.1,hx.2⟩
  have hd : Disjoint (Ioc (0:ℝ) u) (Ioc u U) :=
    Set.disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2) hy.1
  have hfirst : ((volume : Measure ℝ).restrict (Ioc 0 u)).map f = volume.restrict (Ioc 0 u) := by
    calc
      _ = ((volume : Measure ℝ).restrict (Ioc 0 u)).map id := by
        apply Measure.map_congr
        filter_upwards [ae_restrict_mem (s := Ioc (0:ℝ) u) measurableSet_Ioc] with x hx
        exact if_pos hx.2
      _ = _ := Measure.map_id
  have hlast : ((volume : Measure ℝ).restrict (Ioc u U)).map f =
      ENNReal.ofReal (U-u) • Measure.dirac (u+1) := by
    have heq : f =ᵐ[volume.restrict (Ioc u U)] (fun _ => u+1) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx => ite_eq_right (not_le_of_gt hx.1)
    rw [Measure.map_congr heq,Measure.map_const,Measure.restrict_apply_univ,Real.volume_Ioc]
  have hatom : f (U+1) = u+1 := ite_eq_right (by linarith)
  have hres : 0 ≤ 1-κ*U := sub_nonneg.mpr hcap
  change (continuousMarkLaw κ U).map f = _
  simp only [continuousMarkLaw,scaleContinuousMarks,Measure.map_add _ _ hf,Measure.map_smul _ hf.aemeasurable]
  rw [he,Measure.restrict_union hd measurableSet_Ioc,Measure.map_add _ _ hf,hfirst,hlast,
    Measure.map_dirac' hf,hatom,smul_add,add_assoc,smul_smul,← add_smul,
    ← ENNReal.ofReal_mul hκ,← ENNReal.ofReal_add (mul_nonneg hκ (sub_nonneg.mpr huU)) hres]
  congr 3
  ring

theorem continuous_mark_product_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : ι → ℝ) (u U : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hu : 0 ≤ u)
    (huU : u ≤ U) (hcap : ∀ i, κ i*U ≤ 1) :
    (Measure.pi fun i => continuousMarkLaw (κ i) U).map (fun x i => restrictContinuousMark u (x i)) =
      Measure.pi (fun i => continuousMarkLaw (κ i) u) := by
  haveI (i : ι) : SigmaFinite ((continuousMarkLaw (κ i) U).map (restrictContinuousMark u)) := by
    rw [continuous_mark_restrict _ _ _ (hκ i) hu huU (hcap i)]
    have hp := continuous_mark_probability (κ i) u (hκ i) hu
      ((mul_le_mul_of_nonneg_left huU (hκ i)).trans (hcap i))
    infer_instance
  rw [Measure.pi_map_pi (f := fun _ => restrictContinuousMark u)
    (fun _ => (restrict_continuous_mark_measurable u).aemeasurable)]
  congr 1
  funext i
  exact continuous_mark_restrict _ _ _ (hκ i) hu huU (hcap i)

theorem restricted_mark_strict_read (u x t : ℝ) (htu : t ≤ u) :
    restrictContinuousMark u x < t ↔ x < t := by
  by_cases hx : x ≤ u
  · simp [restrictContinuousMark,hx]
  · simp only [restrictContinuousMark,hx,ite_false]
    constructor <;> intro h <;> linarith only [h,htu,lt_of_not_ge hx]

end
end WindowMerge
