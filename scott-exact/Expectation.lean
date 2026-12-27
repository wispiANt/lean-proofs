module

public import Measurable
public import Joint

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace TwoColours
open Greedy
variable {V : Type} [DecidableEq V] {r : ℕ}

lemma finite_outcome (μ : Measure (V → ℝ)) [IsProbabilityMeasure μ]
    (π : Finset V → ℝ) (A : Finset V) (g : Finset V → ℝ) :
    ∫ t, g (outcome π A.toList t) ∂μ =
      ∑ Q ∈ A.powerset, μ.real {t | outcome π A.toList t = Q} * g Q := by
  let E := fun Q => {t | outcome π A.toList t = Q}
  have hm (Q : Finset V) : MeasurableSet (E Q) :=
    measurableSet_setOfPred.mpr (outcome_meas π A.toList (fun S => S = Q))
  have he : (fun t => g (outcome π A.toList t)) =
      fun t => ∑ Q ∈ A.powerset, (E Q).indicator (fun _ => g Q) t := by
    funext t
    have h := mem_powerset.mpr (contained π A.toList t A (fun _ hi => mem_toList.mp hi))
    simp only [Set.indicator,E,Set.mem_ofPred_eq,sum_ite_eq,h,↓reduceIte]
  rw [he,integral_finsetSum _ (fun Q _ => (integrable_const (g Q)).indicator (hm Q))]
  exact sum_congr rfl fun Q _ => integral_indicator_const _ (hm Q)

def unitCost (C : Clock r) (R : ℝ → ℝ) (T : Family V) (w : Finset V → ℝ)
    (π : Finset V → ℝ) (U Q : Finset V) :=
  let p := π Q
  term r (fun _ => 1) (blue (provisional Q p (C.h p))) (1-p) U *
    (1+R p*overlap r T w Q p (C.h p) (C.τ p) U)

variable [Fintype V]

/-- The unresolved per-trace estimate, before summing the blue weights. -/
def SingleBound (C : Clock r) (R : ℝ → ℝ) (T : Family V) (w : Finset V → ℝ)
    (π : Finset V → ℝ) :=
  ∀ U ∈ T, (∫ t, unitCost C R T w π U (outcome π (T.biUnion id).toList t)
      ∂(iid C.distribution.measure)) ≤
    ∑ S ∈ T, w S * (1 - (if Disjoint S U then 0 else 1) / 128)

theorem mean_of_single {C : Clock r} {R : ℝ → ℝ} {T : Family V}
    {w z : Finset V → ℝ} {π : Finset V → ℝ} (hz : ∀ U ∈ T, 0 ≤ z U)
    (h : SingleBound C R T w π) : MeanBound C R T w z π := by
  let A := T.biUnion id
  let μ : Measure (V → ℝ) := iid C.distribution.measure
  have : IsProbabilityMeasure μ := by unfold μ iid; infer_instance
  let m := fun Q => μ.real {t | outcome π A.toList t = Q}
  have he (g : Finset V → ℝ) := finite_outcome μ π A g
  refine ⟨m,fun Q => measureReal_nonneg,?_,?_⟩
  · simpa [m] using (he (fun _ => 1)).symm
  · have hcost (Q : Finset V) :
        charge r T w z Q (π Q) (C.h (π Q)) (C.τ (π Q)) (R (π Q)) =
          ∑ U ∈ T, z U * unitCost C R T w π U Q := by
      refine sum_congr rfl fun U _ => ?_
      unfold unitCost term
      ring
    simp_rw [hcost,mul_sum]
    rw [sum_comm,discount,sum_comm (s := T) (t := T)]
    refine sum_le_sum fun U hU => ?_
    have hu := h U hU
    rw [he] at hu
    refine le_trans (b := z U * ∑ Q ∈ A.powerset, m Q * unitCost C R T w π U Q) ?_
      ((mul_le_mul_of_nonneg_left hu (hz U hU)).trans ?_)
    · rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun _ _ => by ring)
    · rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun _ _ => by ring)

end TwoColours
