module

public import Joined.WindowMerge.ContinuousMarkLaw

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WindowMerge

noncomputable section

/-- An exclusive continuous mark on either edge, with an unobserved-time
atom on both coordinates when neither edge fires. -/
def continuousTwoEdgeLaw (κ kRight u v : ℝ) : Measure (ℝ × ℝ) :=
  scaleContinuousMarks κ ((volume.restrict (Set.Ioc 0 u)).map (fun x => (x,v+1))) +
    scaleContinuousMarks kRight ((volume.restrict (Set.Ioc 0 v)).map (fun y => (u+1,y))) +
    scaleContinuousMarks (1-κ*u-kRight*v) (Measure.dirac (u+1,v+1))

theorem continuous_two_edge_left (κ kRight u v : ℝ) (hκ : 0 ≤ κ) (hRight : 0 ≤ kRight)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hclip : κ*u+kRight*v ≤ 1) :
    (continuousTwoEdgeLaw κ kRight u v).map Prod.fst = continuousMarkLaw κ u := by
  have hmapL : Measurable (fun x : ℝ => (x,v+1)) := measurable_id.prodMk measurable_const
  have hmapR : Measurable (fun y : ℝ => (u+1,y)) := measurable_const.prodMk measurable_id
  simp only [continuousTwoEdgeLaw,continuousMarkLaw,scaleContinuousMarks,Measure.map_add _ _ measurable_fst,
    Measure.map_smul _ measurable_fst.aemeasurable,Measure.map_map measurable_fst hmapL,
    Measure.map_map measurable_fst hmapR,Function.comp_def,Measure.map_id',Measure.map_const,
    Measure.map_dirac' measurable_fst,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  rw [add_assoc,smul_smul,← add_smul,← ENNReal.ofReal_mul hRight,
    ← ENNReal.ofReal_add (mul_nonneg hRight hv) (by linarith : 0 ≤ 1-κ*u-kRight*v)]
  congr 3
  ring

theorem continuous_two_edge_right (κ kRight u v : ℝ) (hκ : 0 ≤ κ) (hRight : 0 ≤ kRight)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hclip : κ*u+kRight*v ≤ 1) :
    (continuousTwoEdgeLaw κ kRight u v).map Prod.snd = continuousMarkLaw kRight v := by
  have hmapL : Measurable (fun x : ℝ => (x,v+1)) := measurable_id.prodMk measurable_const
  have hmapR : Measurable (fun y : ℝ => (u+1,y)) := measurable_const.prodMk measurable_id
  simp only [continuousTwoEdgeLaw,continuousMarkLaw,scaleContinuousMarks,Measure.map_add _ _ measurable_snd,
    Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_map measurable_snd hmapL,
    Measure.map_map measurable_snd hmapR,Function.comp_def,Measure.map_id',Measure.map_const,
    Measure.map_dirac' measurable_snd,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  rw [add_comm (ENNReal.ofReal κ • _),add_assoc,smul_smul,← add_smul,← ENNReal.ofReal_mul hκ,
    ← ENNReal.ofReal_add (mul_nonneg hκ hu) (by linarith : 0 ≤ 1-κ*u-kRight*v)]
  congr 3
  ring

theorem continuous_two_edge_probability (κ kRight u v : ℝ) (hκ : 0 ≤ κ) (hRight : 0 ≤ kRight)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hclip : κ*u+kRight*v ≤ 1) :
    IsProbabilityMeasure (continuousTwoEdgeLaw κ kRight u v) := by
  apply (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1
  rw [continuous_two_edge_left κ kRight u v hκ hRight hu hv hclip]
  exact continuous_mark_probability κ u hκ hu (by linarith only [hclip,mul_nonneg hRight hv])

/-- For an independent collection of exclusive two-edge marks the
observations on either individual edge are an independent collection
of continuous one-mark laws. This gives the exact coupling needed
when the times at which the two edges are read are dependent. -/
theorem continuous_two_edge_product_marginals {ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ kRight : ι → ℝ) (u v : ℝ) (hκ : ∀ i, 0 ≤ κ i) (hRight : ∀ i, 0 ≤ kRight i)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hclip : ∀ i, κ i*u+kRight i*v ≤ 1) :
    let μ := Measure.pi fun i => continuousTwoEdgeLaw (κ i) (kRight i) u v
    μ.map (fun x i => (x i).1) = Measure.pi (fun i => continuousMarkLaw (κ i) u) ∧
      μ.map (fun x i => (x i).2) = Measure.pi (fun i => continuousMarkLaw (kRight i) v) := by
  letI (i : ι) := continuous_two_edge_probability (κ i) (kRight i) u v (hκ i) (hRight i) hu hv (hclip i)
  constructor
  · haveI (i : ι) : SigmaFinite ((continuousTwoEdgeLaw (κ i) (kRight i) u v).map Prod.fst) := by
      rw [continuous_two_edge_left _ _ _ _ (hκ i) (hRight i) hu hv (hclip i)]
      haveI := continuous_mark_probability (κ i) u (hκ i) hu
        (by linarith only [hclip i,mul_nonneg (hRight i) hv])
      infer_instance
    rw [Measure.pi_map_pi (f := fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)]
    congr 1
    funext i
    exact continuous_two_edge_left _ _ _ _ (hκ i) (hRight i) hu hv (hclip i)
  · haveI (i : ι) : SigmaFinite ((continuousTwoEdgeLaw (κ i) (kRight i) u v).map Prod.snd) := by
      rw [continuous_two_edge_right _ _ _ _ (hκ i) (hRight i) hu hv (hclip i)]
      haveI := continuous_mark_probability (kRight i) v (hRight i) hv
        (by linarith only [hclip i,mul_nonneg (hκ i) hu])
      infer_instance
    rw [Measure.pi_map_pi (f := fun _ => Prod.snd) (fun _ => measurable_snd.aemeasurable)]
    congr 1
    funext i
    exact continuous_two_edge_right _ _ _ _ (hκ i) (hRight i) hu hv (hclip i)

end
end WindowMerge
