module

public import Joined.WindowMerge.ContinuousTwoEdge

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace WindowMerge

noncomputable section

def signedEdgeFire (p q u : ℝ) : Measure (ℝ × ℝ) :=
  scaleContinuousMarks p ((volume.restrict (Set.Ioc 0 u)).map (fun x => (x,u+1))) +
    scaleContinuousMarks q ((volume.restrict (Set.Ioc 0 u)).map (fun x => (u+1,x)))

private theorem signed_edge_fire_mass (p q u : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hu : 0 ≤ u) :
    signedEdgeFire p q u Set.univ = ENNReal.ofReal (p*u+q*u) := by
  have hp' : Measurable (fun x : ℝ => (x,u+1)) := measurable_id.prodMk measurable_const
  have hq' : Measurable (fun x : ℝ => (u+1,x)) := measurable_const.prodMk measurable_id
  simp only [signedEdgeFire,scaleContinuousMarks,Measure.add_apply,Measure.smul_apply,
    smul_eq_mul,Measure.map_apply hp' MeasurableSet.univ,Measure.map_apply hq' MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  rw [← ENNReal.ofReal_mul hp,← ENNReal.ofReal_mul hq,
    ENNReal.ofReal_add (mul_nonneg hp hu) (mul_nonneg hq hu)]

/-- The four signed branch marks are mutually exclusive at a triple. -/
def continuousSignedEdgesLaw (p q r s u : ℝ) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  let e := (u+1,u+1)
  (signedEdgeFire p q u).map (fun x => (x,e)) +
    (signedEdgeFire r s u).map (fun x => (e,x)) +
    scaleContinuousMarks (1-p*u-q*u-r*u-s*u) (Measure.dirac (e,e))

theorem continuous_signed_edges_marginals (p q r s u : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (ht : p*u+q*u+r*u+s*u ≤ 1) :
    (continuousSignedEdgesLaw p q r s u).map Prod.fst = continuousTwoEdgeLaw p q u u ∧
      (continuousSignedEdgesLaw p q r s u).map Prod.snd = continuousTwoEdgeLaw r s u u := by
  let e := (u+1,u+1)
  have hL : Measurable (fun x : ℝ × ℝ => (x,e)) := measurable_id.prodMk measurable_const
  have hR : Measurable (fun x : ℝ × ℝ => (e,x)) := measurable_const.prodMk measurable_id
  have ha : 0 ≤ 1-p*u-q*u-r*u-s*u := by linarith
  have h₁ : r*u+s*u+(1-p*u-q*u-r*u-s*u) = 1-p*u-q*u := by ring
  have h₂ : p*u+q*u+(1-p*u-q*u-r*u-s*u) = 1-r*u-s*u := by ring
  constructor
  · change (((signedEdgeFire p q u).map (fun x => (x,e)) +
        (signedEdgeFire r s u).map (fun x => (e,x))) +
          scaleContinuousMarks (1-p*u-q*u-r*u-s*u) (Measure.dirac (e,e))).map Prod.fst = _
    rw [Measure.map_add _ _ measurable_fst,Measure.map_add _ _ measurable_fst,
      Measure.map_map measurable_fst hL,Measure.map_map measurable_fst hR]
    simp only [scaleContinuousMarks,Measure.map_smul _ measurable_fst.aemeasurable,Function.comp_def,
      Measure.map_id',Measure.map_const,Measure.map_dirac' measurable_fst,signed_edge_fire_mass r s u hr hs hu]
    rw [add_assoc,← add_smul,← ENNReal.ofReal_add (add_nonneg (mul_nonneg hr hu) (mul_nonneg hs hu)) ha,h₁]
    rfl
  · change (((signedEdgeFire p q u).map (fun x => (x,e)) +
        (signedEdgeFire r s u).map (fun x => (e,x))) +
          scaleContinuousMarks (1-p*u-q*u-r*u-s*u) (Measure.dirac (e,e))).map Prod.snd = _
    rw [Measure.map_add _ _ measurable_snd,Measure.map_add _ _ measurable_snd,
      Measure.map_map measurable_snd hL,Measure.map_map measurable_snd hR]
    simp only [scaleContinuousMarks,Measure.map_smul _ measurable_snd.aemeasurable,Function.comp_def,
      Measure.map_id',Measure.map_const,Measure.map_dirac' measurable_snd,signed_edge_fire_mass p q u hp hq hu]
    rw [add_comm (ENNReal.ofReal _ • _),add_assoc,← add_smul,
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hp hu) (mul_nonneg hq hu)) ha,h₂]
    rfl

theorem continuous_signed_edges_product_marginals {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q r s : ι → ℝ) (u : ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) (hu : 0 ≤ u)
    (ht : ∀ i, p i*u+q i*u+r i*u+s i*u ≤ 1) :
    let μ := Measure.pi fun i => continuousSignedEdgesLaw (p i) (q i) (r i) (s i) u
    μ.map (fun x i => (x i).1) = Measure.pi (fun i => continuousTwoEdgeLaw (p i) (q i) u u) ∧
      μ.map (fun x i => (x i).2) = Measure.pi (fun i => continuousTwoEdgeLaw (r i) (s i) u u) := by
  have hproj (i : ι) := continuous_signed_edges_marginals (p i) (q i) (r i) (s i) u
    (hp i) (hq i) (hr i) (hs i) hu (ht i)
  have hL (i : ι) : IsProbabilityMeasure (continuousTwoEdgeLaw (p i) (q i) u u) :=
    continuous_two_edge_probability _ _ _ _ (hp i) (hq i) hu hu
      (by linarith only [ht i,mul_nonneg (hr i) hu,mul_nonneg (hs i) hu])
  have hR (i : ι) : IsProbabilityMeasure (continuousTwoEdgeLaw (r i) (s i) u u) :=
    continuous_two_edge_probability _ _ _ _ (hr i) (hs i) hu hu
      (by linarith only [ht i,mul_nonneg (hp i) hu,mul_nonneg (hq i) hu])
  constructor
  · haveI (i : ι) : SigmaFinite ((continuousSignedEdgesLaw (p i) (q i) (r i) (s i) u).map Prod.fst) := by
      rw [(hproj i).1]
      letI := hL i
      infer_instance
    rw [Measure.pi_map_pi (f := fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)]
    congr 1
    funext i
    exact (hproj i).1
  · haveI (i : ι) : SigmaFinite ((continuousSignedEdgesLaw (p i) (q i) (r i) (s i) u).map Prod.snd) := by
      rw [(hproj i).2]
      letI := hR i
      infer_instance
    rw [Measure.pi_map_pi (f := fun _ => Prod.snd) (fun _ => measurable_snd.aemeasurable)]
    congr 1
    funext i
    exact (hproj i).2

end
end WindowMerge
