module

public import Mathlib.Probability.Moments.Variance
public import Joined.WindowMerge.EdgeReading

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
namespace WindowMerge
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton

theorem pi_sum_second_shift {I Ω : Type*} [Fintype I] [MeasurableSpace Ω]
    (μ : I → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)]
    (X : I → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 (μ i)) (s : ℝ) :
    (∫ x, ((∑ i, X i (x i))+s)^2 ∂Measure.pi μ) ≤
      (∑ i, ∫ t, (X i t)^2 ∂μ i)+((∑ i, ∫ t, X i t ∂μ i)+s)^2 := by
  let Y (x : I → Ω) := ∑ i, X i (x i)
  have h (i) : MemLp (fun x : I → Ω => X i (x i)) 2 (Measure.pi μ) :=
    (hX i).comp_measurePreserving (measurePreserving_eval μ i)
  have hy : MemLp Y 2 (Measure.pi μ) :=
    memLp_finsetSum Finset.univ (f := fun i (x : I → Ω) => X i (x i)) (fun i _ => h i)
  have hv : variance Y (Measure.pi μ) = ∑ i, variance (X i) (μ i) := by
    rw [show Y = ∑ i, fun x : I → Ω => X i (x i) by funext x; rw [Finset.sum_apply]]
    exact variance_sum_pi hX
  have hm : (∫ x, Y x ∂Measure.pi μ) = ∑ i, ∫ t, X i t ∂μ i := by
    unfold Y
    rw [integral_finsetSum _ (fun i _ => (h i).integrable one_le_two)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := integral_map (μ := Measure.pi μ) (measurable_pi_apply i).aemeasurable
      (f := X i) (by rw [(measurePreserving_eval μ i).map_eq]; exact (hX i).aestronglyMeasurable)
    rw [(measurePreserving_eval μ i).map_eq] at he
    exact he.symm
  have hz : MemLp (fun x => Y x+s) 2 (Measure.pi μ) := hy.add (memLp_const s)
  have he := variance_eq_sub hz
  rw [variance_add_const hy.aestronglyMeasurable,hv,integral_add (hy.integrable one_le_two)
    (integrable_const s),hm,integral_const,probReal_univ,one_smul] at he
  have hle : (∑ i, variance (X i) (μ i)) ≤ ∑ i, ∫ t, (X i t)^2 ∂μ i :=
    Finset.sum_le_sum fun i _ => variance_le_expectation_sq (hX i).aestronglyMeasurable
  exact sub_le_iff_le_add.mp (he.symm.le.trans hle)

theorem triple_drift_energy (v : Fin 3 → ℝ) :
    tripleDrift v ≤ 2*∑ j, (v j)^2 := by
  have h (i) : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  unfold tripleDrift
  rw [← Fintype.expect_const (ι := StartLetters) (2*∑ j, (v j)^2)]
  refine Finset.expect_le_expect fun e _ => ?_
  change (v (e 0)-v (e 2))^2/2 ≤ _
  nlinarith [h (e 0),h (e 2),sq_nonneg (v (e 0)+v (e 2))]

theorem edge_product_translation {n : ℕ} (v : Fin n → Fin 3 → ℝ) (κ L R τ s : ℝ) (both : Bool)
    (h₀ : L ≤ 0) (h₁ : 0 ≤ R) (hs : s ∈ Icc L R)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hv : ∀ i j, |v i j| ≤ τ)
    (hu : ∀ i, ∀ e : StartLetters, 0 ≤ startUnmarkedMass (v i) κ L R (e 0) (e 1) (e 2)) :
    let μ := fun i => startOneTripleMeasure (v i) κ L R
    let Y (x : Fin n → StartOneTriple) (t : ℝ) := ∑ i, edgeReading (v i) both t (x i)
    (∫ x, (Y x s-Y x 0+s)^2 ∂Measure.pi μ) ≤
      8*τ*κ*|s| *(∑ i, ∑ j, (v i j)^2)+((κ*(∑ i, tripleDrift (v i))-1)^2)*s^2 := by
  intro μ Y
  haveI (i : Fin n) : IsProbabilityMeasure (μ i) :=
    start_one_triple_probability _ _ _ _ (h₀.trans h₁) hκ (hu i)
  let X (i : Fin n) (x : StartOneTriple) := edgeReading (v i) both s x-edgeReading (v i) both 0 x
  have hX (i) : MemLp (X i) 2 (μ i) := by
    have hb : ClipBound univ (X i) :=
      (edge_reading_bound (v i) both s).sub (edge_reading_bound (v i) both 0)
    rw [memLp_two_iff_integrable_sq hb.1.aestronglyMeasurable]
    simpa only [sq] using (hb.mul hb).all_integrable (μ i)
  have he (i) := chronological_edge_increment (v i) κ L R τ s both h₀ h₁ hs hκ hτ (hv i) (hu i)
  have hm : (∑ i, ∫ t, X i t ∂μ i) = -κ*s*(∑ i, tripleDrift (v i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (he i).1
  have hv' : (∑ i, ∫ t, (X i t)^2 ∂μ i) ≤ 8*τ*κ*|s| *(∑ i, ∑ j, (v i j)^2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (he i).2.trans ?_
    exact (mul_le_mul_of_nonneg_left (triple_drift_energy (v i))
      (by positivity : 0 ≤ 4*τ*κ*|s|)).trans_eq (by ring)
  unfold Y
  simp_rw [← Finset.sum_sub_distrib]
  refine (pi_sum_second_shift μ X hX s).trans (add_le_add hv' ?_)
  rw [hm]
  exact le_of_eq (by ring)
end
end WindowMerge
