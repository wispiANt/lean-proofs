module

public import Joined.PoissonAddedJump

@[expose] public section

/-! Reordering independent summands and deterministic translations. -/

open MeasureTheory
noncomputable section

namespace Diffuse

theorem poissonLawSum_comm (P Q : ProbabilityMeasure ℝ) :
    poissonLawSum P Q = poissonLawSum Q P := by
  apply ProbabilityMeasure.toMeasure_injective
  let f (z : ℝ × ℝ) := z.1+z.2
  have hm : Measurable f := by fun_prop
  change ((P : Measure ℝ).prod (Q : Measure ℝ)).map f =
    ((Q : Measure ℝ).prod (P : Measure ℝ)).map f
  rw [← Measure.prod_swap (μ := (P : Measure ℝ)) (ν := (Q : Measure ℝ)),
    Measure.map_map hm measurable_swap]
  congr 1
  funext z
  exact add_comm _ _

theorem poissonLawSum_translate_right (P Q : ProbabilityMeasure ℝ) (c : ℝ) :
    poissonLawSum P (poissonLawTranslate Q c) = poissonLawTranslate (poissonLawSum P Q) c := by
  apply ProbabilityMeasure.toMeasure_injective
  let f (z : ℝ × ℝ) := z.1+z.2
  let g (x : ℝ) := x+c
  have hf : Measurable f := by fun_prop
  have hg : Measurable g := by fun_prop
  let p := (P : Measure ℝ)
  let q := (Q : Measure ℝ)
  change (p.prod (q.map g)).map f = ((p.prod q).map f).map g
  rw [show p.prod (q.map g) = (p.prod q).map (Prod.map id g) from by
    rw [← Measure.map_prod_map p q measurable_id hg,Measure.map_id],
    Measure.map_map hf (measurable_id.prodMap hg),Measure.map_map hg hf]
  congr 1
  funext z
  exact (add_assoc _ _ _).symm

theorem poissonLawSum_assoc (P Q R : ProbabilityMeasure ℝ) :
    poissonLawSum (poissonLawSum P Q) R = poissonLawSum P (poissonLawSum Q R) := by
  apply ProbabilityMeasure.toMeasure_injective
  let p := (P : Measure ℝ)
  let q := (Q : Measure ℝ)
  let r := (R : Measure ℝ)
  let a (z : ℝ × ℝ) := z.1+z.2
  have ha : Measurable a := by fun_prop
  have hl : ((p.prod q).map a).prod r = ((p.prod q).prod r).map (Prod.map a id) := by
    rw [← Measure.map_prod_map (p.prod q) r ha measurable_id,Measure.map_id]
  have hr : p.prod ((q.prod r).map a) = (p.prod (q.prod r)).map (Prod.map id a) := by
    rw [← Measure.map_prod_map p (q.prod r) measurable_id ha,Measure.map_id]
  let F := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have hF : ((p.prod q).prod r).map F = p.prod (q.prod r) :=
    (measurePreserving_prodAssoc p q r).map_eq
  change (((p.prod q).map a).prod r).map a = (p.prod ((q.prod r).map a)).map a
  rw [hl,hr,Measure.map_map ha (ha.prodMap measurable_id),Measure.map_map ha (measurable_id.prodMap ha),
    ← hF,Measure.map_map (ha.comp (measurable_id.prodMap ha)) F.measurable]
  congr 1
  funext z
  exact add_assoc _ _ _

end Diffuse
