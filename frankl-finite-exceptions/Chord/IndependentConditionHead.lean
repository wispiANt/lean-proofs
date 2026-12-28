module

public import Chord.IndependentWeightedBernoulli
public import Chord.PoissonCutoffShift
public import Chord.BernoulliEqualization

@[expose] public section

/-! Condition independently on the first coordinate, and on the first
two coordinates of equal range. The pair contribution depends on the
two Bernoulli parameters only through their sum and product. -/

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped MeasureTheory

namespace Chord

theorem independentLowerTail_condition_head {n : ℕ} {m : Fin (n+1) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b : ℝ) :
    independentLowerTail μ b =
      ∫ y, independentLowerTail (fun i : Fin n => μ i.succ) (b-y) ∂(μ 0).measure := by
  let P := Measure.pi (fun i => (μ i).measure)
  let R := Measure.pi (fun i : Fin n => (μ i.succ).measure)
  let Q := R.map (fun y : Fin n → ℝ => ∑ i, y i)
  have hms := measurable_iidSum n
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hms.aemeasurable).mpr inferInstance
  let F (y : Fin (n+1) → ℝ) := (y 0,fun i : Fin n => y i.succ)
  have hF : MeasurePreserving F P ((μ 0).measure.prod R) := by
    convert measurePreserving_piFinSuccAbove (fun i => (μ i).measure) 0 using 1
    · funext y
      apply Prod.ext rfl
      funext i
      rfl
    · simp only [R,Fin.zero_succAbove]
  let G (y : ℝ × (Fin n → ℝ)) := (y.1,∑ i, y.2 i)
  have hG : MeasurePreserving G ((μ 0).measure.prod R) ((μ 0).measure.prod Q) := by
    refine ⟨measurable_fst.prodMk (hms.comp measurable_snd),?_⟩
    change (((μ 0).measure.prod R).map (Prod.map id (fun y : Fin n → ℝ => ∑ i, y i))) = _
    rw [← Measure.map_prod_map _ _ measurable_id hms,Measure.map_id]
  let C := {z : ℝ × ℝ | z.1+z.2 ≤ b}
  have hC : MeasurableSet C := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hp : (G ∘ F) ⁻¹' C = {y : Fin (n+1) → ℝ | ∑ i, y i ≤ b} := by
    ext y
    change y 0+(∑ i : Fin n, y i.succ) ≤ b ↔ (∑ i, y i) ≤ b
    rw [Fin.sum_univ_succ]
  have hMap := (hG.comp hF).map_eq
  have hprob : independentLowerTail μ b = ((μ 0).measure ∗ Q).real (Iic b) := by
    change P.real _ = (((μ 0).measure.prod Q).map (fun z : ℝ × ℝ => z.1+z.2)).real (Iic b)
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    change P.real _ = ((μ 0).measure.prod Q).real C
    rw [← hp,← map_measureReal_apply (hG.comp hF).measurable hC,hMap]
  rw [hprob,Measure.conv_comm,conv_cutoff_eq_integral_shift]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  rw [shiftedCutoff,map_measureReal_apply hms measurableSet_Iic]
  rfl

theorem independentLowerTail_weighted_head {n : ℕ} {m : Fin (n+1) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b l u : ℝ) (p : I)
    (hμ : (μ 0).measure = Ber(u,l,p)) :
    independentLowerTail μ b =
      (1-(p : ℝ))*independentLowerTail (fun i : Fin n => μ i.succ) (b-l) +
        (p : ℝ)*independentLowerTail (fun i : Fin n => μ i.succ) (b-u) := by
  rw [independentLowerTail_condition_head,hμ,← twoPointLaw_eq_bernoulli,twoPointLaw_integral]
  · rfl
  · exact p.2.2

theorem independentLowerTail_equal_range_pair {n : ℕ} {m : Fin (n+2) → ℝ}
    (μ : ∀ i, UnitLaw (m i)) (b w : ℝ) (p q : I)
    (hp : (μ 0).measure = Ber(w,0,p)) (hq : (μ 1).measure = Ber(w,0,q)) :
    independentLowerTail μ b =
      bernoulliPairAverage
        (independentLowerTail (fun i : Fin n => μ i.succ.succ) b)
        (independentLowerTail (fun i : Fin n => μ i.succ.succ) (b-w))
        (independentLowerTail (fun i : Fin n => μ i.succ.succ) (b-w-w)) p q := by
  have h₀ := independentLowerTail_weighted_head μ b 0 w p hp
  have hq' : (μ (0 : Fin (n+1)).succ).measure = Ber(w,0,q) := hq
  rw [h₀,independentLowerTail_weighted_head _ (b-0) 0 w q hq',
    independentLowerTail_weighted_head _ (b-w) 0 w q hq']
  simp only [sub_zero,bernoulliPairAverage]
  ring

end Chord
